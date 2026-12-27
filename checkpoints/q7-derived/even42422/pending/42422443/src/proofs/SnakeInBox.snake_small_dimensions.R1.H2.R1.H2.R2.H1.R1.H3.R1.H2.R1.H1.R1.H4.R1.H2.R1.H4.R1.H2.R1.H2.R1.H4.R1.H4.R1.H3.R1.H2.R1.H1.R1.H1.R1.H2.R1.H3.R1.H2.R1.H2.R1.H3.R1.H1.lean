import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s31064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 1098968476816900132) (lf 57349)) (node (lf 57727649128485) (lf 927833887449874456) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107553867) (lf 8855446063959214129210) (lf 6107553867) (lf 6107553867)) (node (lf 16040960235) (lf 120959097602096) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3260777) (lf 1062942977796210730) (lf 13624500363)) (node (lf 7583703081) (lf 1080987063388209176) (lf 7583703081) (lf 7583703081)) (node (lf 120410953375891) (lf 9298239994716249522262) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 122608163815484) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 954876381639639118) (lf 7231970454783723536440) (lf 12282159251)) (node (lf 66524279136309) (lf 8043645199630836695080) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967193) (lf 860288693830090772) (lf 8120967193) (lf 8120967193)) (node (lf 8389615731) (lf 14966128720) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269911) (lf 1116988373152940048) (lf 1269911) (lf 1269911)) (node (lf 139101174472891) (lf 8855446057362144362542) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321697) (lf 1004396186532397094) (lf 6510321697) (lf 6510321697)) (node (lf 8658034785) (lf 6789140490831622602772) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 8707709969688055742500) (lf 2483101701)) (node (lf 101166412513416) (lf 1080959575597105176) (lf 101166412513416) (lf 101166412513416)) (node (lf 6241787979) (lf 8265105220901695832128) (lf 6241787979) (lf 6241787979)) (node (lf 8389533805) (lf 882810542271004722) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892968591) (lf 3187075) (lf 101162049536048) (lf 13892968591)) (node (lf 1089973376418857106) (lf 864776894657495068) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 46734814781461) (lf 1004384089891045384) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305913909) (lf 990899676537126980) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959660571) (lf 1117024659922944112) (lf 882808888037507132) (lf 3959660571)) (node (lf 66524279021593) (lf 9298122875837170237480) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 990896931314827284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558109) (lf 120953259155548) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6509830169) (lf 1116994970222805008) (lf 6509830169) (lf 6509830169)) (node (lf 1564847) (lf 1116994970222805044) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 945860936248999974) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 990873288056373268) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 882796790993518630) (lf 2617319431)) (node (lf 7315218469) (lf 1116992771199516696) (lf 7315218469) (lf 7315218469)) (node (lf 113813078204559) (lf 9150548944137946316878) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 1099000916571226162) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 107213658325008) (lf 107759119401008) (lf 14161191059)) (node (lf 64325255864357) (lf 9150512887853136592924) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 882810539452432392) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982863572) (lf 945864779774967878) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 85837127663781805736280084) (lf 138546786795536) (lf 134148204068944) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 1080959575597154350) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 122606552743972) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 1099008066416705644) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3557105701) (lf 1135020364117164048) (lf 3557105701) (lf 3557105701)) (node (lf 614467) (lf 1008922871206674484) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 882810541734133802) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 9002893894868871446548) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740061023700435124228) (lf 3539291) (lf 8707664936990316838954) (lf 9740061023700435124228)) (node (lf 131403384938639) (lf 1117005965339246616) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965201) (lf 9298122900026426048596) (lf 7583965201) (lf 7583965201)) (node (lf 62129454063665) (lf 1062954527768805432) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980840614172431630340) (lf 95660598911000) (lf 120953259130928) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 864783491727261736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 1062954524547579912) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 945866978798223434) (lf 16577781943) (lf 16577781943))) (node (node (lf 270363) (lf 954855485616750608) (lf 270363) (lf 270363)) (node (lf 33539064504349) (lf 9150449847353957941294) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008927827197329564) (lf 122606553006116) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056439) (lf 846751500763267080) (lf 2056439) (lf 2056439))) (node (node (lf 8486322024707362447522) (lf 1117015860944044048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736550504384708614) (lf 8265006136212335362102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 105015977410608) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 7305676355290286866468) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 9002812838871671652388) (lf 1106053)) (node (lf 31339370061833) (lf 1008898681950502936) (lf 31339370061833) (lf 31339370061833)) (node (lf 50033081278475) (lf 9298276008120105762874) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 6980100144) (lf 16040943819) (lf 16040943819))) (node (node (lf 1278090) (lf 3375473) (lf 846774590507466800) (lf 1278090)) (node (lf 62126769446929) (lf 1135039055815114776) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929188018558074372242) (lf 9298239996915272777818) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 1098983325056270396) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 1008919579315667022) (lf 846777891995222072) (lf 14429905047)) (node (lf 31339772715033) (lf 9298023796645367906344) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549304248956256280) (lf 882810540257738772) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8255135803) (lf 990907373118521426) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 113254932578320) (lf 1237135) (lf 1237135)) (node (lf 138551351550138) (lf 9298239972726016966702) (lf 138551351550138) (lf 138551351550138)) (node (lf 123709958095008) (lf 1004400584578973734) (lf 123709958095008) (lf 123709958095008)) (node (lf 8657838145) (lf 9002749779680795328532) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 9002893903664964468772) (lf 4630814725)) (node (lf 32438747488267) (lf 105557411659800) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315628107) (lf 9150666030031676768320) (lf 7315628107) (lf 7315628107)) (node (lf 139104396091621) (lf 891810589130145842) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035244966473436872712) (lf 3416479) (lf 891816085010481200) (lf 10035244966473436872712)) (node (lf 31339638579221) (lf 1080949679992504348) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241820693) (lf 860278797419986952) (lf 6241820693) (lf 6241820693)) (node (lf 112434528969722038816768052) (lf 122608700686404) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537361547) (lf 95660598820880) (lf 103361072988220) (lf 10537361547)) (node (lf 136901614297257) (lf 9298140890235679752232) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956382669815962) (lf 81370840555540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1062972122370768988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953329821) (lf 963875879145439248) (lf 12953329821) (lf 12953329821)) (node (lf 96718788228421268288241712) (lf 1008911876090232884) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 105014501376038) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 6936777493816350752788) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 1098969576328527910) (lf 9597689991)) (node (lf 7315365937) (lf 1116994970222805016) (lf 7315365937) (lf 7315365937)) (node (lf 999912930287337614) (lf 9150566958536455831630) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194287) (lf 1004410481391730744) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 107215269134352) (lf 1062958370958917680) (lf 14161240211)) (node (lf 64325524299797) (lf 8265105201110486532124) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206549) (lf 909832137216704520) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 1004423676470984774) (lf 2023543) (lf 2023543))) (node (node (lf 10537361557) (lf 864776894657298448) (lf 10537361557) (lf 10537361557)) (node (lf 138001394393267) (lf 8264961095818015064110) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 1004403882979688484) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703804) (lf 738665108900970504) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1026913085091496068) (lf 1080980466318344208) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663171) (lf 1008926169741606964) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1004411579963850794) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 9003074038853966594068) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11342520455) (lf 3440993) (lf 8117396148228301717546) (lf 11342520455)) (node (lf 1071961176664227982) (lf 1008922871206674456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 8855446078252865290324) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279994892218925104) (lf 882810542942093372) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117108525670533) (lf 131954482479128) (lf 134148204068912) (lf 117108525670533)) (node (lf 101717107859607) (lf 7084369471799921393704) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1099000913752653832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131113) (lf 111063493050442) (lf 8121131113) (lf 8121131113))) (node (node (lf 221207) (lf 1080956277062172688) (lf 221207) (lf 221207)) (node (lf 68723570860061) (lf 8265069182209072152622) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 990896932388569124) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 1062924286098276360) (lf 2023663) (lf 2023663))) (node (node (lf 1384489) (lf 1135043453861691408) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 9150512902146787754038) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720617126) (lf 122608700391472) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440943) (lf 765702103586127908) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 8707691955289546227748) (lf 1138823)) (node (lf 101716168335525) (lf 95661001654296) (lf 101716168335525) (lf 101716168335525)) (node (lf 129206509461643) (lf 8265069192104676802624) (lf 129206509461643) (lf 129206509461643)) (node (lf 15772246187) (lf 129757338239024) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 3178869) (lf 1062947375842476080) (lf 5301739535)) (node (lf 63225878454323) (lf 9150341751067296202780) (lf 63225878454323) (lf 63225878454323)) (node (lf 6241820755) (lf 9298276029010826690656) (lf 6241820755) (lf 6241820755)) (node (lf 16309182643) (lf 1004411581708681284) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677893641) (lf 963886879429279828) (lf 101162049732664) (lf 1677893641)) (node (lf 35737953542169) (lf 7896161319033439420456) (lf 35737953542169) (lf 35737953542169)) (node (lf 67626206978075) (lf 891794096455729172) (lf 67626206978075) (lf 67626206978075)) (node (lf 16980598971) (lf 122609640210514) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826959) (lf 136347495333904) (lf 1826959) (lf 1826959)) (node (lf 138551351550108) (lf 1008906378532012084) (lf 138551351550108) (lf 138551351550108)) (node (lf 942183) (lf 1004406082137194534) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 6936741465019331723284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 1062939679261327396) (lf 13221568645)) (node (lf 1053944579064422562) (lf 123151745187864) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315628101) (lf 8043735292514105196622) (lf 7315628101) (lf 7315628101)) (node (lf 138554573168874) (lf 945860937054306354) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10035389090458612408328) (lf 3359103) (lf 990895278289027120) (lf 10035389090458612408328)) (node (lf 64325524299827) (lf 9297996768450533867548) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 105012487651336) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320661) (lf 1098986074036666436) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14698111123) (lf 105557411430416) (lf 1062952873401057340) (lf 14698111123)) (node (lf 136352328261814) (lf 9150666016837537234984) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555816989) (lf 1062972117538930708) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 129755190755432) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 319523) (lf 1116998268757737488) (lf 319523) (lf 319523)) (node (lf 106115557171361) (lf 954876376337989684) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315726437) (lf 1062972118746890278) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 6936804515414115024916) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 846770192460939306) (lf 11208351879)) (node (lf 1351139265865973796) (lf 1008911876090232856) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 6510223439) (lf 9298167932724164952142) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 105015709139000) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 123158389325840) (lf 115454224498736) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 6862972514117985091624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 945830694914506760) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986667575) (lf 1062958376529264710) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805813397) (lf 1116978477548142608) (lf 10805813397) (lf 10805813397)) (node (lf 9224227824150619963546) (lf 8855274920576303972398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766869) (lf 882795693293994020) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 738665112659066888) (lf 1056891) (lf 1056891))) (node (node (lf 88859811120685952419553314) (lf 1008923970718318608) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940565910645915652) (lf 1080987063388209204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008066820014244) (lf 1004423674591936554) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195173) (lf 747687703466000420) (lf 3195173) (lf 3195173)))) (node (node (node (lf 5033517067) (lf 3539297) (lf 7305757423382114566186) (lf 5033517067)) (node (lf 3288719377) (lf 981902372551442456) (lf 3288719377) (lf 3288719377)) (node (lf 102158438002440724053245970) (lf 8265123247394833252438) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974510) (lf 1004411581171810364) (lf 1974510) (lf 1974510))) (node (node (lf 116558232961156) (lf 1008898686447255592) (lf 8707691962986127622194) (lf 116558232961156)) (node (lf 135801968320663) (lf 9150404808059149271080) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120885333) (lf 860278798225293332) (lf 8120885333) (lf 8120885333)) (node (lf 113643749955258445950943288) (lf 1062960569982378058) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 778263) (lf 819750793317302288) (lf 778263) (lf 778263)) (node (lf 4362575901) (lf 8265096203806836424750) (lf 4362575901) (lf 4362575901)) (node (lf 778319) (lf 90166933577764) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 828737105206640648) (lf 1958079) (lf 1958079))) (node (node (lf 57727112241189) (lf 981870486713761816) (lf 57727112241189) (lf 57727112241189)) (node (lf 13356277897) (lf 9150593966940080570422) (lf 13356277897) (lf 13356277897)) (node (lf 13282160193960349040680) (lf 111057050353712) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375413) (lf 846766893926055972) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 7453331372673524531236) (lf 1335443)) (node (lf 828755251310133384) (lf 927837185984806936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1053955576127045770) (lf 8265096213702441074752) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194667) (lf 860288695843356722) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745222795) (lf 3342709) (lf 909828284765110320) (lf 11745222795)) (node (lf 133603213631667) (lf 8264925057125391384604) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 105015977697340) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306159669) (lf 122608700489796) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 84626873552489231146975240) (lf 1008923977362178134) (lf 1062950674377801784) (lf 84626873552489231146975240)) (node (lf 66524279119897) (lf 9298113868637915480104) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733439131) (lf 122605479264276) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 1098993770618060882) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346525) (lf 1116992771199516688) (lf 4362346525) (lf 4362346525)) (node (lf 516143) (lf 927843783054671924) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 891817740720455718) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 846758097833033748) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 9003074047650059616292) (lf 11074183301)) (node (lf 3288686629) (lf 864791188308672536) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929465414) (lf 9298113889528636407886) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211051) (lf 122607492726834) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570453523) (lf 3539327) (lf 891820483057057840) (lf 5570453523)) (node (lf 33538930286629) (lf 7896134290838605381660) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330785989) (lf 860288693024784392) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641205973) (lf 909835982755938374) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1286173) (lf 119852807421968) (lf 9002956971651933814852) (lf 1286173)) (node (lf 1531963) (lf 837765192095268910) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 860278799299035172) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 134148204068959) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1368227) (lf 981897974504865808) (lf 1368227) (lf 1368227)) (node (lf 106115624304800) (lf 1080977167783411764) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852630117) (lf 860285396771553322) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 8707709960891962720276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3293529) (lf 93465468076074) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 963883575726948376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412305) (lf 8043744303011894837332) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 990896933730746424) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004465157) (lf 131954482479120) (lf 134148203872304) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 8855220874082240544808) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1004423672310235144) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 1098987168514957382) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832345237) (lf 819747494782369808) (lf 14832345237) (lf 14832345237)) (node (lf 4362575931) (lf 7822284274044454305838) (lf 4362575931) (lf 4362575931)) (node (lf 123709890928797) (lf 909832139095752740) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007727) (lf 8707610875103090622472) (lf 1007727) (lf 1007727))) (node (node (lf 127005338443943) (lf 1080983764853276688) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276495052932) (lf 1135039055815114804) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 105015306240048) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 765702099828031524) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1663115) (lf 3342691) (lf 8707709972986590625834) (lf 1663115)) (node (lf 62126769446959) (lf 1008926169741606936) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211795902611) (lf 8855446079352376918102) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 990896933999181884) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 1008913530592428078) (lf 9002857882564526833714) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 9150422822457658785832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885273) (lf 105013292957716) (lf 8120885273) (lf 8120885273)) (node (lf 136905708437688) (lf 1099000918181838922) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1319063) (lf 954858784151683088) (lf 1319063) (lf 1319063)) (node (lf 8389107765) (lf 8265105211006091182126) (lf 8389107765) (lf 8389107765)) (node (lf 1827023) (lf 1062972118612672548) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 1062924286098735112) (lf 8658067569) (lf 8658067569))) (node (node (lf 57728185999399) (lf 92362466721816) (lf 57728185999399) (lf 57728185999399)) (node (lf 13289160840) (lf 8265069188806141919290) (lf 13289160840) (lf 13289160840)) (node (lf 1925227) (lf 6375997488) (lf 1925227) (lf 1925227)) (node (lf 3408183) (lf 945846087204601892) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 6789203550022498926628) (lf 155653)) (node (lf 31338833158153) (lf 954855485616750616) (lf 31338833158153) (lf 31338833158153)) (node (lf 7181295691) (lf 9298167921729048674362) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 120952655151152) (lf 16846266603) (lf 16846266603))) (node (node (lf 10470113412) (lf 3309929) (lf 1062942977796407338) (lf 10470113412)) (node (lf 4362477585) (lf 1117015860944044056) (lf 4362477585) (lf 4362477585)) (node (lf 133605092909203) (lf 8855446081551400173658) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 1062954528037240892) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642899) (lf 963883580894396494) (lf 7453331383668640809016) (lf 14429642899)) (node (lf 35737953558569) (lf 8265006128515753967656) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248956272724) (lf 828743701672427540) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389615723) (lf 129757338239056) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269903) (lf 1135002771930857488) (lf 1269903) (lf 1269903)) (node (lf 139100906021021) (lf 9150593962542034059310) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095471648) (lf 105014500917286) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034753) (lf 6936714443421567451156) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 9002857874867945439268) (lf 4630585349)) (node (lf 101166412497032) (lf 1116988373152940056) (lf 101166412497032) (lf 101166412497032)) (node (lf 7315529803) (lf 9150548936441364922432) (lf 7315529803) (lf 7315529803)) (node (lf 925805) (lf 882803389875388466) (lf 925805) (lf 925805))) (node (node (lf 927837190347636870) (lf 3219847) (lf 1062950674377408560) (lf 927837190347636870)) (node (lf 8929061901273685835922) (lf 927827290380206108) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 860277697908342792) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329300533) (lf 1004423676336767044) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6107144219) (lf 1117024662070427760) (lf 8707746011679214305340) (lf 6107144219)) (node (lf 94300641405253634983526424) (lf 8265123222106065813544) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8191345281055680184474) (lf 990873288258060308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 122610311299164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362346513) (lf 1135009369000722448) (lf 4362346513) (lf 4362346513)) (node (lf 1581121) (lf 1135009369000722484) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1004418176765280294) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 81370840170516) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 91264834207782) (lf 4764803079)) (node (lf 7315365931) (lf 954865381221548056) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717199) (lf 9298122896727891165262) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 860290895269298232) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 95668450738192) (lf 1062957271447273520) (lf 12013723795)) (node (lf 64325255864341) (lf 7896161312436369653788) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 1004410478170505224) (lf 134704470319253) (lf 134704470319253)) (node (lf 1117027414004498644) (lf 1004418178912763974) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10478164998020239958042) (lf 756690501989793808) (lf 9003002015344788996178) (lf 10478164998020239958042)) (node (lf 94905178124558541550600218) (lf 1116988373152989230) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369941) (lf 860285396368900132) (lf 8389369941) (lf 8389369941)) (node (lf 139104664395965) (lf 666607514862911496) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274414891845003001860) (lf 963886874261880848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 1080980466318344244) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 882798991828877354) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 1098959680724140052) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 6936804527508742930474) (lf 9740061028098481635332)) (node (lf 855780147877691534) (lf 1135020364117164056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192721) (lf 8265123246295321624660) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225344864161882050265136) (lf 1062972119954849848) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 83418980840616371454885892) (lf 95662008287256) (lf 1062970465587003440) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 963862685005807656) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1062924286098661384) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1004418179181199434) (lf 16577650871) (lf 16577650871))) (node (node (lf 270359) (lf 963862685005709328) (lf 270359) (lf 270359)) (node (lf 68723570860085) (lf 9298023799943902789678) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344028) (lf 945860936114782244) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056431) (lf 74772159791112) (lf 2056431) (lf 2056431))) (node (node (lf 8486285992611741450374) (lf 1135030259721961488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430101703) (lf 8855301946572114755638) (lf 14430101703) (lf 14430101703)) (node (lf 16577781959) (lf 122608163455024) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 7453250307880231714852) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 6936804524210208047140) (lf 1138821)) (node (lf 57728186064937) (lf 1080956277062172696) (lf 57728186064937) (lf 57728186064937)) (node (lf 99740291233317385788735498) (lf 7822347334334842257472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 14966128688) (lf 16040943787) (lf 16040943787))) (node (node (lf 10470113412) (lf 3457393) (lf 882803388063301680) (lf 10470113412)) (node (lf 1466419) (lf 1135043453861691416) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 9298276025712291807322) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 1099000917242314812) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870385950048390) (lf 1117005968225271886) (lf 8707709980683172020280) (lf 963870385950048390)) (node (lf 66524279136297) (lf 8265069178910537269288) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 882786897200971796) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 1004423677276291154) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564823) (lf 116553870114832) (lf 1564823) (lf 1564823)) (node (lf 1135012671898730652) (lf 9298276001523035996206) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15101313184) (lf 860288695038050342) (lf 15101313184) (lf 15101313184)) (node (lf 3162371) (lf 747678905225494548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122437) (lf 3342661) (lf 8707755005684329529380) (lf 1122437)) (node (lf 102816082649227) (lf 116553870114840) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241787973) (lf 9298239982621621616704) (lf 6241787973) (lf 6241787973)) (node (lf 1135039063399416036) (lf 1004411580500721714) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035389081661512728584) (lf 3441021) (lf 909830483788398640) (lf 10035389081661512728584)) (node (lf 64325255864371) (lf 1116978477548339228) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433477) (lf 1004393985495842824) (lf 7852433477) (lf 7852433477)) (node (lf 112434676543674628493180980) (lf 1062957277017636932) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550643867) (lf 3489857552) (lf 1062952873400860732) (lf 12550643867)) (node (lf 136902151184553) (lf 8855446054063609479208) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810525) (lf 122605479460884) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 1098999268176199772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15100813469) (lf 981890277923356688) (lf 15100813469) (lf 15100813469)) (node (lf 96718788228421268288241696) (lf 1080969471201902644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 91266445205542) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 801722102901522452) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 8707691956389057855526) (lf 10134560903)) (node (lf 7315365925) (lf 1135009369000722456) (lf 7315365925) (lf 7315365925)) (node (lf 1071978770998050958) (lf 9298140911126400680014) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 891817741928415288) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 116559171977232) (lf 111056043720752) (lf 14161436819)) (node (lf 64324987297813) (lf 9150666010240467468316) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1004413776705437704) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 108864469794886) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684861595) (lf 927827290380009488) (lf 12684861595) (lf 12684861595)) (node (lf 103916399583387) (lf 8855256906177794457646) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890978005) (lf 860290893927120932) (lf 123709890978005) (lf 123709890978005)) (node (lf 1139548161054572732) (lf 6789140484234552836104) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 125355399856260) (lf 1117009263874179088) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728707) (lf 1080983764853276724) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1004413778987139114) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 6272640672762163413028) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342520453) (lf 3473761) (lf 8707691958588081111082) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 1080980466318344216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 9150593983432754987092) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175186156) (lf 882808887433527356) (lf 16175186156) (lf 16175186156))) (node (node (lf 85771907383428) (lf 927831143905607708) (lf 1099008059235991600) (lf 85771907383428)) (node (lf 135802102669479) (lf 7896026211044618059816) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 860277698713649172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077753) (lf 111057654505546) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221199) (lf 1116985074618007568) (lf 221199) (lf 221199)) (node (lf 4362575925) (lf 9150512897748741242926) (lf 4362575925) (lf 4362575925)) (node (lf 794719) (lf 990882084351082532) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 1098953083654111240) (lf 2023647) (lf 2023647))) (node (node (lf 26940786663461) (lf 756690501989793816) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430036103) (lf 9150539923744552026166) (lf 14430036103) (lf 14430036103)) (node (lf 66527500754985) (lf 108864469516336) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457327) (lf 8707628904894762926116) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 9002839860469435924516) (lf 1204359)) (node (lf 92919941079177) (lf 819750793317302296) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768011) (lf 8855365002464456196160) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224444023324234301610) (lf 134153237332016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301723147) (lf 3195253) (lf 1098976173398310960) (lf 5301723147)) (node (lf 92487031301390908245950482) (lf 783712100559470620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704933445) (lf 9298276037806919712880) (lf 5704933445) (lf 5704933445)) (node (lf 9224480056519836713138) (lf 909834889686761540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410069) (lf 1008922875703066708) (lf 1098979471933440056) (lf 3825410069)) (node (lf 66524816023605) (lf 8265096200508301541416) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357961242) (lf 1004411578487455764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 1062964973599031378) (lf 16846315739) (lf 16846315739))) (node (node (lf 8191210140627507527822) (lf 954863182198259728) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 532543) (lf 1080963973643681844) (lf 532543) (lf 532543)) (node (lf 843843) (lf 882810541465698342) (lf 843843) (lf 843843)) (node (lf 3285391) (lf 8707628896098669903892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1220741) (lf 3293511) (lf 1098968476817162276) (lf 1220741)) (node (lf 1053937981793255562) (lf 131948911951896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1495254456089526340) (lf 8265096221399022469198) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 138554371817700) (lf 1004418177570586674) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1204243) (lf 3383707) (lf 103361072824368) (lf 1204243)) (node (lf 29140480991253) (lf 7896071240443822080028) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 122604673695752) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576213) (lf 1098986069003329604) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550627467) (lf 113254932348944) (lf 1098981670956892220) (lf 12550627467)) (node (lf 136351858475176) (lf 9298239969427482083368) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241869909) (lf 1098983322371915796) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792886373586534460) (lf 129749620686943) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 352291) (lf 1135012667535654928) (lf 352291) (lf 352291)) (node (lf 869299194305118368) (lf 963883575726948404) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852597349) (lf 1098983323579875366) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 828743700665794580) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 882798990016774186) (lf 13355835527)) (node (lf 1433647) (lf 1080969471201902616) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 9150666037728258162766) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 122607895183416) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004497941) (lf 131948911812624) (lf 120952453726256) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 7084333443002902364200) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098995421161226388) (lf 1004418174752014344) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130803) (lf 1062958370959122502) (lf 16712130803) (lf 16712130803))) (node (node (lf 12684894365) (lf 1134992876326060048) (lf 12684894365) (lf 12684894365)) (node (lf 9224227823600260169882) (lf 9150422825756193669166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 1004410480049553444) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056887) (lf 8707601867903835865096) (lf 1056887) (lf 1056887))) (node (node (lf 88859811084653856798556166) (lf 1117010363385823248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369674949) (lf 1117015860944044084) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 122606955855914) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 747687705076613156) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171595) (lf 3162467) (lf 7453331375972059414570) (lf 1171595)) (node (lf 7583703087) (lf 1008923970718318616) (lf 7583703087) (lf 7583703087)) (node (lf 102158438020455122562727954) (lf 8855419057754612645974) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974508) (lf 1004413780195098684) (lf 1974508) (lf 1974508))) (node (node (lf 954848892909928580) (lf 1008898681950724136) (lf 9002839868166017318962) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 9297978760649094119464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167513) (lf 1004393986301149204) (lf 5839167513) (lf 5839167513)) (node (lf 136905775554745) (lf 1062972121162809418) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 778255) (lf 837765192095219728) (lf 778255) (lf 778255)) (node (lf 8389140541) (lf 8855392014166615818286) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 122606553202724) (lf 1843423) (lf 1843423)) (node (lf 1827007) (lf 8707691939896383438856) (lf 1827007) (lf 1827007))) (node (node (lf 26940786663433) (lf 1008892084880637976) (lf 26940786663433) (lf 26940786663433)) (node (lf 1622212) (lf 9150666024534118629430) (lf 1622212) (lf 1622212)) (node (lf 13282196222757368004648) (lf 122609103093808) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391797) (lf 882795691481890852) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 846766895268331556) (lf 7158066364012550996100)) (node (lf 101166412513444) (lf 954858784151683096) (lf 101166412513444) (lf 101166412513444)) (node (lf 1053962173196812426) (lf 8855392024062220468288) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389501035) (lf 1004403883919212594) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892706443) (lf 3252619) (lf 101160438923312) (lf 13892706443)) (node (lf 837769598262853778) (lf 8855220867485170778140) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045651) (lf 122608834625599) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329415221) (lf 945863686705791044) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269787) (lf 1135024764781297750) (lf 9003074058645175894072) (lf 1269787)) (node (lf 35737953443865) (lf 8265105207707556298792) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003542139083) (lf 945860935041040404) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 1098993765584724050) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6509830173) (lf 954865381221548048) (lf 6509830173) (lf 6509830173)) (node (lf 1581247) (lf 954865381221548084) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1004411579695415334) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 882786895388868628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 6936741474914936373286) (lf 13221666949)) (node (lf 4094042155) (lf 954863182198259736) (lf 4094042155) (lf 4094042155)) (node (lf 100949364644900102929465358) (lf 8043744299713359953998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 1062954527366152242) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 10938941456) (lf 909834881834975280) (lf 10134659219)) (node (lf 33538930286613) (lf 8043708243428550230044) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206611) (lf 1004403881100640264) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461525) (lf 1004413780866187334) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51131384569877) (lf 123151744958480) (lf 1098986069003403332) (lf 51131384569877)) (node (lf 33539064487979) (lf 864786790262145070) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 1004393987374891044) (lf 6510321749) (lf 6510321749)) (node (lf 139105067180253) (lf 134155384815720) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1400995) (lf 1008919572671741968) (lf 1400995) (lf 1400995)) (node (lf 106115624272032) (lf 1117005965339246644) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315693637) (lf 860288695306485802) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 9002857866071852417044) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3342681) (lf 1062942977795948586) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 981897974504865816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434513) (lf 8265105231896812109908) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 1004423675531460664) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801187861) (lf 136350381572112) (lf 990907372917112880) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 9150368779262130241576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151175) (lf 105012488110088) (lf 5839151175) (lf 5839151175)) (node (lf 16577880279) (lf 1099000917913403462) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719730837) (lf 837761893560287248) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 8043645202929371578414) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 909817291058266148) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 6936741458422261956616) (lf 1007711) (lf 1007711))) (node (node (lf 100616656707719) (lf 1117012562409111568) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 1135043453861691444) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 122607492284464) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 6789167521225479897124) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476787339) (lf 3178857) (lf 8707746001783609655338) (lf 11476787339)) (node (lf 62125695688721) (lf 1080983764853276696) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361361107) (lf 9150593984532266614870) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332435) (lf 990895278490615868) (lf 8255332435) (lf 8255332435))) (node (node (lf 5838675991) (lf 927847087293972544) (lf 1098976173398556722) (lf 5838675991)) (node (lf 1515577) (lf 7600923341861002149928) (lf 1515577) (lf 1515577)) (node (lf 8120967253) (lf 122605479002132) (lf 8120967253) (lf 8120967253)) (node (lf 16712122552) (lf 122609640030288) (lf 16712122552) (lf 16712122552))) (node (node (lf 1319055) (lf 981880382318559248) (lf 1319055) (lf 1319055)) (node (lf 68723570810909) (lf 9150548926545760272430) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 1098983323445657636) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 6272631656766815633428) (lf 8658067553) (lf 8658067553))) (node (node (lf 57727112241161) (lf 819747494782369816) (lf 57727112241161) (lf 57727112241161)) (node (lf 1622152) (lf 8043735281518988918842) (lf 1622152) (lf 1622152)) (node (lf 7315742795) (lf 14965932080) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 990882084149395492) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 6936777502612443775012) (lf 155655)) (node (lf 57728185999397) (lf 963862685005709336) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181393995) (lf 9150666026733141884986) (lf 7181393995) (lf 7181393995)) (node (lf 15906726091) (lf 122610311200816) (lf 15906726091) (lf 15906726091))) (node (node (lf 10470113412) (lf 3342697) (lf 9003074050948594499626) (lf 10470113412)) (node (lf 7583834161) (lf 1135030259721961496) (lf 7583834161) (lf 7583834161)) (node (lf 8929206034056162730178) (lf 9150593986731289870426) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 1062952873400983612) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 981897979403911246) (lf 846777890384609336) (lf 12282159239)) (node (lf 35737953558553) (lf 8855301938875533361192) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054145634328) (lf 1004403881905946644) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389615707) (lf 134155384815696) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564827) (lf 100059182432272) (lf 1564827) (lf 1564827)) (node (lf 139101174472861) (lf 9298167915131978907694) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101313244) (lf 122606686961702) (lf 15101313244) (lf 15101313244)) (node (lf 8657969249) (lf 738671708118220820) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 882795693897973796) (lf 2483200005)) (node (lf 1400875) (lf 1135002771930857496) (lf 1400875) (lf 1400875)) (node (lf 6241738821) (lf 8855446067257749012544) (lf 6241738821) (lf 6241738821)) (node (lf 1024109) (lf 1004410480989077554) (lf 1024109) (lf 1024109))) (node (node (lf 26939175854089) (lf 3375485) (lf 1098979471933243440) (lf 26939175854089)) (node (lf 33538930286643) (lf 963856087936040988) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241820741) (lf 738665112055087112) (lf 6241820741) (lf 6241820741)) (node (lf 68727329169461) (lf 107764958167108) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107389979) (lf 85763786211344) (lf 8117477222917199183932) (lf 6107389979)) (node (lf 106115288719529) (lf 8855419032465845207080) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675162) (lf 1004423673115541524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 1062970471157170268) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509830161) (lf 927847081589604368) (lf 6509830161) (lf 6509830161)) (node (lf 35738222010417) (lf 954868679756480564) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 990896932522786854) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 1062930883168043028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 91266444820518) (lf 2617368583)) (node (lf 4094042149) (lf 963872580610506776) (lf 4094042149) (lf 4094042149)) (node (lf 131405532684431) (lf 8265123242996786741326) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 1004406083345154104) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 107214061027344) (lf 1098986069003108400) (lf 14161207443)) (node (lf 33538661720085) (lf 8855392004271011168284) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206597) (lf 891817738707189768) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980628) (lf 990900782491205702) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10478164998020038606868) (lf 783712100156669968) (lf 1099008059235991656) (lf 10478164998020038606868)) (node (lf 103916399648939) (lf 1135002771930906670) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820701) (lf 1004400584444756004) (lf 6241820701) (lf 6241820701)) (node (lf 139104127525053) (lf 6125057697579801018376) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125905424130181) (lf 981901273039798288) (lf 125905424130181) (lf 125905424130181)) (node (lf 1614019) (lf 981902372551442484) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1004410480452206634) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 8117513229723985657876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061028098951421958) (lf 3375457) (lf 7231952432688632627242) (lf 9740061028098951421958)) (node (lf 1071961176664260774) (lf 963886874261880856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078771728) (lf 8855419056655101018196) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991998988336) (lf 1098983324787834936) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 83418980840616371656237060) (lf 113260637044760) (lf 1098999263142838320) (lf 83418980840616371656237060)) (node (lf 101717107957911) (lf 1008898681950601256) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 1098983321566609416) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 990902975072010314) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270351) (lf 981877083783626768) (lf 270351) (lf 270351)) (node (lf 4094124061) (lf 7822347324439237607470) (lf 4094124061) (lf 4094124061)) (node (lf 1135030266232520860) (lf 945846088077295652) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 990866690986606600) (lf 2056415) (lf 2056415))) (node (node (lf 8486322021408760414342) (lf 1117024657037197328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 9150449851752004452406) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 107764957872176) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 765702101975515172) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 828752496758816804) (lf 1204357)) (node (lf 57727649128457) (lf 1116985074618007576) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314800843) (lf 7896134310629814681664) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 129755190755376) (lf 16846250187) (lf 16846250187))) (node (node (lf 1278084) (lf 3482023) (lf 891810587452260400) (lf 1278084)) (node (lf 32439284441139) (lf 8264898035527627112476) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 9150666047623862812768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 891820491177246788) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910037) (lf 1135020366734786638) (lf 9002857885863061717048) (lf 1677910037)) (node (lf 66524279136281) (lf 8855364989270316662824) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 1004410478975811604) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 115461539561554) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826967) (lf 123151745187856) (lf 1826967) (lf 1826967)) (node (lf 1135012671898730652) (lf 864791188308672564) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843877) (lf 1004403883113906214) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 765693303735009300) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 8707773020082839044132) (lf 10000343173)) (node (lf 129205167022219) (lf 117653515960344) (lf 129205167022219) (lf 129205167022219)) (node (lf 7315529797) (lf 9298276011418640646208) (lf 7315529797) (lf 7315529797)) (node (lf 1135039063399416036) (lf 1004413779524010034) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035389090457605750792) (lf 3506557) (lf 103359462211632) (lf 10035389090457605750792)) (node (lf 33538661834789) (lf 1134992876326256668) (lf 33538661834789) (lf 33538661834789)) (node (lf 5704818709) (lf 860280996443275272) (lf 5704818709) (lf 5704818709)) (node (lf 112434676557187076642734132) (lf 1062957271447494724) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14698127515) (lf 100059182202896) (lf 1098981670956695612) (lf 14698127515)) (node (lf 105565532897448) (lf 9150593959243499175976) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321755) (lf 1062954525352886292) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658288700) (lf 1098999263142862940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15101075617) (lf 1008911876090232848) (lf 15101075617) (lf 15101075617)) (node (lf 96718788228421268288176160) (lf 1116998268757737524) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8929278100447367282850) (lf 122606687420454) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 8707664924895688933396) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3293523) (lf 8707709970787567370278) (lf 11208302727)) (node (lf 11068532865974057386020) (lf 954868679756480536) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1071978770998018190) (lf 8855446074954330406990) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 1004411580903374904) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 116561319460880) (lf 990902974870536240) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 9298239962830412316700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 122604673957896) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896951) (lf 108858631249990) (lf 7986896951) (lf 7986896951))) (node (node (lf 14832345243) (lf 1008892084880637968) (lf 14832345243) (lf 14832345243)) (node (lf 7010609527555859234970) (lf 7822257252446690033710) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218715) (lf 1004406082002976804) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548160517701820) (lf 6936714436824497684488) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1368103) (lf 1135023662652096528) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1117012562409111604) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 122606955659306) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 747687701318516772) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92368171745412) (lf 3490145) (lf 9002839863767970807850) (lf 92368171745412)) (node (lf 3288719401) (lf 1117009263874179096) (lf 3288719401) (lf 3288719401)) (node (lf 102158438020456222141603906) (lf 9150666041026793046100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175186156) (lf 1004410481660166204) (lf 16175186156) (lf 16175186156))) (node (node (lf 954848892909928580) (lf 963862690173468712) (lf 6936804531906789441586) (lf 954848892909928580)) (node (lf 135802102669463) (lf 8264961092519480180776) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 738671709124853780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131065) (lf 122609103339594) (lf 8121131065) (lf 8121131065))) (node (node (lf 778267) (lf 1134999473395925008) (lf 778267) (lf 778267)) (node (lf 35738221977629) (lf 7896161322331974303790) (lf 35738221977629) (lf 35738221977629)) (node (lf 778331) (lf 1004423674189283364) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 6936804508817045258248) (lf 2023615) (lf 2023615))) (node (node (lf 31338833174565) (lf 783712100156669976) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023109831) (lf 8265105215404137693238) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 122608834625584) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 801730896981262372) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 7231970443788607258660) (lf 1204363)) (node (lf 101716168335497) (lf 837765192095219736) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173398212802) (lf 9150512907644345892928) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 134148203995184) (lf 1941613) (lf 1941613))) (node (node (lf 5301723143) (lf 3277173) (lf 846777889042399280) (lf 5301723143)) (node (lf 92487031319405306755432466) (lf 7084333436405832597532) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852433491) (lf 122604673818632) (lf 7852433491) (lf 7852433491)) (node (lf 2007157) (lf 909834883244310596) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 1117009263874179107) (lf 8707809059874974351416) (lf 3825475609)) (node (lf 31339638497305) (lf 8855392010868080934952) (lf 31339638497305) (lf 31339638497305)) (node (lf 104576584825608357357895706) (lf 909808494965243924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 1062964968028889170) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214830105) (lf 1008906378532012048) (lf 2214830105) (lf 2214830105)) (node (lf 516155) (lf 1116992771199516724) (lf 516155) (lf 516155)) (node (lf 843811) (lf 882796792805621798) (lf 843811) (lf 843811)) (node (lf 3326211) (lf 801722100888240148) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1351813) (lf 3342663) (lf 1062939679261524004) (lf 1351813)) (node (lf 1053944578863022218) (lf 136347495333912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 8855392031758801862734) (lf 1695823) (lf 1695823)) (node (lf 138554573168868) (lf 1004423675128807474) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 3422724115) (lf 3408255) (lf 1062952873400696880) (lf 3422724115)) (node (lf 64324987412517) (lf 9298023790048298139676) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 860285394489851912) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028069) (lf 1099000917779185732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111115) (lf 116553869885456) (lf 9003074060844199149628) (lf 14698111115)) (node (lf 1116998273120780456) (lf 9298275998224501112872) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389369947) (lf 1098959680724262932) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 129757338239080) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 417827) (lf 954876376337989648) (lf 417827) (lf 417827)) (node (lf 106115624304824) (lf 981897974504865844) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258181) (lf 1099000915765919782) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 8707691946493453205524) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3211609) (lf 93463857463338) (lf 11208417415)) (node (lf 26941189349415) (lf 1116998268757737496) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465169) (lf 9298239990318203011150) (lf 5436465169) (lf 5436465169)) (node (lf 8855513644349823500462) (lf 945860937456959544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190542357) (lf 131952334995472) (lf 6979977264) (lf 46731190542357)) (node (lf 1499191) (lf 7822203205952626606120) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 990896930509520904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 1062972120894373958) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832378013) (lf 783718697226534928) (lf 14832378013) (lf 14832378013)) (node (lf 1548349) (lf 9297996778346138517550) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 891817740586237988) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 747672308155727880) (lf 1056879) (lf 1056879))) (node (node (lf 88859811120682653817520134) (lf 1135024762163740688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295801989) (lf 1135030259721961524) (lf 14295801989) (lf 14295801989)) (node (lf 7449944167) (lf 1098983323848310826) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 8707610890496253411364) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1269899) (lf 3195235) (lf 846770193803214890) (lf 1269899)) (node (lf 35737416622121) (lf 1080981565829988376) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410953392339) (lf 9150566962934502342742) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 945860937725395004) (lf 1990771) (lf 1990771))) (node (node (lf 116558702747780) (lf 954858784151683107) (lf 846774591849726002) (lf 116558702747780)) (node (lf 9076653869361651925142) (lf 8264979106917989695528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967255) (lf 860280997248581652) (lf 8120967255) (lf 8120967255)) (node (lf 16712122612) (lf 1098989372571549770) (lf 16712122612) (lf 16712122612))) (node (node (lf 86441664369572614215221262) (lf 864786790262095888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311901) (lf 9150539919346505515054) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 1062954526426628132) (lf 1827035) (lf 1827035)) (node (lf 1126035162746568894) (lf 8707709954294892953608) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 57727649128487) (lf 1134992876326060056) (lf 57727649128487) (lf 57727649128487)) (node (lf 13289160840) (lf 7822284280641524072506) (lf 13289160840) (lf 13289160840)) (node (lf 13282196226605860044840) (lf 5369225264) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424565) (lf 891802890870849572) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1089541) (lf 3506497) (lf 8117414159328276348964) (lf 1089541)) (node (lf 92919873962120) (lf 963865983540641816) (lf 92919873962120) (lf 92919873962120)) (node (lf 8634058124478159274122) (lf 9150539929242110165056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194661) (lf 860290894866645042) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745222791) (lf 3375481) (lf 945857082320945200) (lf 11745222791)) (node (lf 1089973376620322978) (lf 9150368772665060474908) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995624981) (lf 14966128703) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 945863680263340100) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946378259) (lf 1008926174237950042) (lf 7453367414664683094076) (lf 1946378259)) (node (lf 66524816023593) (lf 8855401018067335692328) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855819) (lf 945837291984273428) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 1099000918718709842) (lf 2072701) (lf 2072701))) (node (node (lf 2214797329) (lf 1008908577555300368) (lf 2214797329) (lf 2214797329)) (node (lf 1564859) (lf 981886979388424244) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1004413778718703654) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 81369229557780) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 8707628905994274553894) (lf 13221798021)) (node (lf 7315267627) (lf 1008906378532012056) (lf 7315267627) (lf 7315267627)) (node (lf 100949364644900102929432590) (lf 8265105228598277226574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 1062972119552196658) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 13086425104) (lf 107757508788272) (lf 10403094675)) (node (lf 64325524332597) (lf 8265069172313467502620) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510330785941) (lf 860290892048072712) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513108) (lf 122608834707526) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10478020867438799962132) (lf 131948911722512) (lf 9003074065242245660740) (lf 10478020867438799962132)) (node (lf 94902964506261946789871642) (lf 954858784151732270) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389402717) (lf 860280998322323492) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180221) (lf 1099008064269221996) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1466531) (lf 1080977167783411728) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 963886874261880884) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 860290894329774122) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 7748515297854340235284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 1098971775351783466) (lf 22541666230281)) (node (lf 96218744414351) (lf 1008919572671741976) (lf 96218744414351) (lf 96218744414351)) (node (lf 7584096337) (lf 8855401042256591503444) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695729) (lf 105015709335608) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 83418980732527781374738436) (lf 136352529055760) (lf 1062964968028782640) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 9297942731852075089960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 74773770788872) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880247) (lf 122609103142986) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832607389) (lf 864783491727163408) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311931) (lf 8265006131814288850990) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 1004413778584485924) (lf 139103053717661) (lf 139103053717661)) (node (lf 974959) (lf 8707628889501600137224) (lf 974959) (lf 974959))) (node (node (lf 127005875314855) (lf 1135026961187029008) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504854511682) (lf 7822257256844736544822) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 105015708942384) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 6936741473815424745508) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13624270987) (lf 3211625) (lf 8707773023381373927466) (lf 13624270987)) (node (lf 4362477609) (lf 1117012562409111576) (lf 4362477609) (lf 4362477609)) (node (lf 120410819158163) (lf 9298167937122211463254) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332403) (lf 1004423675799896124) (lf 8255332403) (lf 8255332403))) (node (node (lf 3691175955) (lf 1080969474624847936) (lf 8707854092572713254962) (lf 3691175955)) (node (lf 35737953558581) (lf 7822284270745919422504) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256153) (lf 860285395295158292) (lf 6510256153) (lf 6510256153)) (node (lf 16712106168) (lf 122610311200848) (lf 16712106168) (lf 16712106168))) (node (node (lf 1564833) (lf 1008901980485435408) (lf 1564833) (lf 1564833)) (node (lf 8389107741) (lf 8265123225404600696878) (lf 8389107741) (lf 8389107741)) (node (lf 6510321745) (lf 1098968476817285156) (lf 6510321745) (lf 6510321745)) (node (lf 8658067521) (lf 738671705970737172) (lf 8658067521) (lf 8658067521))) (node (node (lf 31339370061861) (lf 837761893560287256) (lf 31339370061861) (lf 31339370061861)) (node (lf 1605768) (lf 8265105217603160948794) (lf 1605768) (lf 1605768)) (node (lf 7315742763) (lf 115461539381296) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 90166933192740) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 801730898994544676) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 981877083783626776) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979639883) (lf 9298239979323086733370) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 12818645040) (lf 15906726059) (lf 15906726059))) (node (node (lf 1130628) (lf 3285391) (lf 828760191729549360) (lf 1130628)) (node (lf 7583703057) (lf 1117024657037197336) (lf 7583703057) (lf 7583703057)) (node (lf 8043744303020015894674) (lf 9150666044325327929434) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 1062972120223285308) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 1008919577168183374) (lf 8117414170323392626744) (lf 14429642887)) (node (lf 66524816023607) (lf 9150449844055423057960) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248285167640) (lf 1004406080929234964) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8389615675) (lf 990907379560972370) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826971) (lf 105557411659792) (lf 1826971) (lf 1826971)) (node (lf 105565801365660) (lf 9150666020136072118318) (lf 105565801365660) (lf 105565801365660)) (node (lf 123709958095008) (lf 860285396503117862) (lf 123709958095008) (lf 123709958095008)) (node (lf 8657969217) (lf 8707601874500905631764) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 8707745998485074772004) (lf 4630683653)) (node (lf 3959808043) (lf 100059182432280) (lf 3959808043) (lf 3959808043)) (node (lf 7315480645) (lf 9150593972437638709312) (lf 7315480645) (lf 7315480645)) (node (lf 139104396091627) (lf 891817741525762098) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398537) (lf 3391869) (lf 882808885621522480) (lf 44533509398537)) (node (lf 31339638579237) (lf 1008892084880834588) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852499029) (lf 1004392885984198664) (lf 7852499029) (lf 7852499029)) (node (lf 112434676557187077582389332) (lf 107759119622212) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537361555) (lf 92361661284368) (lf 8707773033276978577468) (lf 10537361555)) (node (lf 136902151184567) (lf 9150566937645734903848) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 105013293416468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 1062970465587028060) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6510092321) (lf 954868679756480528) (lf 6510092321) (lf 6510092321)) (node (lf 96716463925156082222497824) (lf 963875879145439284) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892547) (lf 1004423674323501094) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 1098959680723877908) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 1062940778772693030) (lf 4765048839)) (node (lf 7315267621) (lf 1008908577555300376) (lf 7315267621) (lf 7315267621)) (node (lf 1071978770998051014) (lf 8855419053356566134862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 882806688410271800) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 105564055535632) (lf 108857020432432) (lf 12013756563)) (node (lf 64325524299813) (lf 8043744272225569259548) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510330671253) (lf 1004411577682149384) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982748884) (lf 990900776048754758) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10478164998020239958036) (lf 85765396856848) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 103916399648923) (lf 7822239238048180518958) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 860288694903832612) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703836) (lf 6272631650169745866760) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 92370051022980) (lf 1008922871206674448) (lf 92370051022980) (lf 92370051022980)) (node (lf 1630403) (lf 1008923970718318644) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 891817740988891178) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 9002956945263654748180) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061028098951421956) (lf 3408225) (lf 7453313361573549899818) (lf 9740061028098951421956)) (node (lf 1071961176664260750) (lf 981901273039798296) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 9150566961834990714964) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 1099000916973879352) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117108525670547) (lf 131952334995480) (lf 129749620686896) (lf 117108525670547)) (node (lf 135802102669491) (lf 1080956277062271016) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 1098953083654496264) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 1004423676739420234) (lf 2039929) (lf 2039929))) (node (node (lf 778273) (lf 1008898681950502928) (lf 778273) (lf 778273)) (node (lf 8389107771) (lf 8043708253324154880046) (lf 8389107771) (lf 8389107771)) (node (lf 1135030266232471708) (lf 1004418176631062564) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056383) (lf 74773770403848) (lf 2056383) (lf 2056383))) (node (node (lf 8486322024707295297670) (lf 1135039055815114768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165191) (lf 9298023804341949300790) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 107758515421232) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 8117333094534983532580) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 828752498369429540) (lf 1335429)) (node (lf 57728185999369) (lf 1134999473395925016) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416439435) (lf 8043708263219759530048) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 129749620613168) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154255887) (lf 3539313) (lf 97861903990832) (lf 3154255887)) (node (lf 63225610018867) (lf 8855193845887406506012) (lf 63225610018867) (lf 63225610018867)) (node (lf 1744981) (lf 9298240000213807661152) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 891820484734795844) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 963886874261880867) (lf 8707746009480191049784) (lf 31337759285257)) (node (lf 35737953542185) (lf 9150512894450206359592) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398278171) (lf 891817739512496148) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599003) (lf 115455701016658) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564815) (lf 131948911951888) (lf 1564815) (lf 1564815)) (node (lf 138551150198940) (lf 954863182198259764) (lf 138551150198940) (lf 138551150198940)) (node (lf 942181) (lf 860290894061338662) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 6789167512429386874900) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 90166933454884) (lf 11074084997)) (node (lf 837765199679471754) (lf 119852807651352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315628113) (lf 7896161339924160348238) (lf 7315628113) (lf 7315628113)) (node (lf 131957302051044) (lf 122607492530226) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10035389090458612408334) (lf 3539325) (lf 945859281344233520) (lf 10035389090458612408334)) (node (lf 33538661834773) (lf 7084387479601361141788) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852433429) (lf 1004396184519131144) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028083) (lf 1062972120760156228) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627475) (lf 102258473893904) (lf 8707854098070271393852) (lf 12550627475)) (node (lf 1116998273120780456) (lf 9298167911833444024360) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057755) (lf 1062930883168428052) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 1099000919389798492) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 303139) (lf 1080969471201902608) (lf 303139) (lf 303139)) (node (lf 96718788228421268019740704) (lf 1135012667535654964) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876069) (lf 1062954526560845862) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 9002812830075578630164) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3342675) (lf 828755793683021866) (lf 13355786375)) (node (lf 1351139265865973802) (lf 963875879145439256) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 8781650092016033906830) (lf 9150593980134220103758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1004413779926663224) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 123156241842192) (lf 1062960569982206000) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 783718697629237288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 945860934235734024) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798647) (lf 122608834904134) (lf 7986798647) (lf 7986798647))) (node (node (lf 121508719730843) (lf 1080949679992307728) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 8264979110216524578862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977949) (lf 882810541331480612) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139544861982818492) (lf 738665111048454152) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 30239724216359) (lf 981902372551442448) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704818693) (lf 1135026961187029044) (lf 5704818693) (lf 5704818693)) (node (lf 15369543845) (lf 945860936517435434) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 6936723459416915230756) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2885804043) (lf 3514795) (lf 7231970447087142141994) (lf 2885804043)) (node (lf 4362477615) (lf 1135023662652096536) (lf 4362477615) (lf 4362477615)) (node (lf 102157552558725185994768402) (lf 9298239993616737894484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175186156) (lf 891817742196850748) (lf 16175186156) (lf 16175186156))) (node (node (lf 116558702747794) (lf 1008898681950502947) (lf 828760193340211250) (lf 116558702747794)) (node (lf 100617327796375) (lf 8855256902879259574312) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272597) (lf 1004392886789505044) (lf 6510272597) (lf 6510272597)) (node (lf 8121032761) (lf 1062960575552520266) (lf 8121032761) (lf 8121032761))) (node (node (lf 188431) (lf 95661001654288) (lf 188431) (lf 188431)) (node (lf 68723839311925) (lf 8043735274921919152174) (lf 68723839311925) (lf 68723839311925)) (node (lf 778327) (lf 105014367158308) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 828737103596027912) (lf 1958111) (lf 1958111))) (node (node (lf 22542605918217) (lf 963856087935844376) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 8855446061760190873654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 111063492804656) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309875) (lf 828752495148138532) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 7305757420083579682852) (lf 1335435)) (node (lf 101716168319113) (lf 864786790262095896) (lf 101716168319113) (lf 101716168319113)) (node (lf 981897982089117834) (lf 7896161332227578953792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194667) (lf 134155384815664) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301985295) (lf 3309941) (lf 882806686598234160) (lf 5301985295)) (node (lf 102816619585683) (lf 7822203199355556839452) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704933397) (lf 105013293342740) (lf 5704933397) (lf 5704933397)) (node (lf 66528306159701) (lf 1004413780731969604) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3825410057) (lf 1008923975214694486) (lf 8707854095871248138296) (lf 3825410057)) (node (lf 66524279119913) (lf 9150539916047970631720) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439179) (lf 1004413777510744084) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 1062972121699680338) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214830097) (lf 1080963973643681808) (lf 2214830097) (lf 2214830097)) (node (lf 516151) (lf 864793387331960884) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1004410480183771174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 828743699055116308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3162443) (lf 1098968476817358884) (lf 1613957)) (node (lf 8633913991695749628042) (lf 138546787024920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523139655) (lf 9150539936938691559502) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 105015306682418) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3473791) (lf 1098981670956531760) (lf 5570207763)) (node (lf 64324987412501) (lf 7822347314543632957468) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 1004400582565707784) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 909835989198389318) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698373275) (lf 117653515730960) (lf 8117513256112264724548) (lf 14698373275)) (node (lf 136352328261800) (lf 819750793317351470) (lf 136352328261800) (lf 136352328261800)) (node (lf 6241869853) (lf 1099000914557960212) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 134153237332072) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1351843) (lf 963883575726948368) (lf 1351843) (lf 1351843)) (node (lf 869299194305118368) (lf 1008919572671742004) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047258149) (lf 105014769352746) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 9002839851673342902292) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3277145) (lf 990885382684278826) (lf 13355901063)) (node (lf 91276186993368266130636814) (lf 954876376337989656) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192783) (lf 9298276019115222040654) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1004418177973239864) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 131948912074768) (lf 129749620490288) (lf 46732801155093)) (node (lf 31339772796967) (lf 8264925063722461151272) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 990866691188293640) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130775) (lf 1098987173548294214) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684861589) (lf 92362466721808) (lf 12684861589) (lf 12684861589)) (node (lf 35738222026805) (lf 7600923345159537033262) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218709) (lf 1004411579561197604) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056863) (lf 747672311913824264) (lf 1056863) (lf 1056863))) (node (node (lf 100617059377319) (lf 1008926169741606928) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369543813) (lf 1117024657037197364) (lf 15369543813) (lf 15369543813)) (node (lf 7986815079) (lf 1099000916034355242) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 9002758795676143108132) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1400971) (lf 3309923) (lf 846770195413827626) (lf 1400971)) (node (lf 35737416622097) (lf 1117010363385823256) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092925651) (lf 9298140915524447191126) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 1004418178241675324) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 8707709977384637136946) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8855274917277769089064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272537) (lf 1004396185324437524) (lf 6510272537) (lf 6510272537)) (node (lf 136905708437688) (lf 1098989367538212938) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1319067) (lf 927837185984806928) (lf 1319067) (lf 1319067)) (node (lf 4094074909) (lf 9298113871936450363438) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 1062939679261450276) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 74773770665992) (lf 8658067577) (lf 8658067577))) (node (node (lf 31338833174537) (lf 783718697226534936) (lf 31338833174537) (lf 31338833174537)) (node (lf 13289160840) (lf 9298023806540972556346) (lf 13289160840) (lf 13289160840)) (node (lf 13282196226605860028456) (lf 12818448432) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359031) (lf 90165322580004) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1409359877) (lf 3522881) (lf 846766896878944292) (lf 1409359877)) (node (lf 828755251310133384) (lf 1008901980485435416) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436432453) (lf 8043744292016778559552) (lf 5436432453) (lf 5436432453)) (node (lf 8389533805) (lf 1004406082942500914) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892706439) (lf 3449251) (lf 990893079265738800) (lf 13892706439)) (node (lf 1089971177395601554) (lf 837755296490618908) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158341) (lf 860268901815189512) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 1004418178778546244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946378251) (lf 1008926176385433690) (lf 8117450201319434911804) (lf 1946378251)) (node (lf 66524816023577) (lf 9150548923247225389096) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 1004418175557320724) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084829) (lf 120959097700444) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 4362346521) (lf 1080966172666970128) (lf 4362346521) (lf 4362346521)) (node (lf 1564855) (lf 1008908577555300404) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 122606687223846) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 945837291111579668) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3408207) (lf 846767993437683750) (lf 1105927)) (node (lf 4093992997) (lf 1080963973643681816) (lf 4093992997) (lf 4093992997)) (node (lf 131405532717255) (lf 8855401038958056620110) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584210991) (lf 1098983324385181746) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 92369915805712) (lf 990899676335603760) (lf 12013707411)) (node (lf 31339638464533) (lf 8855364982673246896156) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 1004406080123928584) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863588) (lf 945864786217418822) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10478164982626875818004) (lf 136347495104528) (lf 990902974870585418) (lf 10478164982626875818004)) (node (lf 94905178124558541550665770) (lf 1008901980485484590) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321693) (lf 105014366699556) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527069) (lf 1099008059235991647) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 1117005965339246608) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 981901273039798324) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1004406082405629994) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 8117450179329202356244) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9739988966106397196292) (lf 3440987) (lf 6936777505910978658346) (lf 9739988966106397196292)) (node (lf 131403384971431) (lf 1080977167783411736) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223377) (lf 9150548947436481200212) (lf 6510223377) (lf 6510223377)) (node (lf 62129722499121) (lf 101162049855544) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980840616371656237074) (lf 92369915805720) (lf 1098993765584617520) (lf 83418980840616371656237074)) (node (lf 93696104730989123407757334) (lf 819747494782468136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 122604674154504) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 945866985240674378) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615939732) (lf 927833887449874448) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124085) (lf 8855301942174068244526) (lf 4094124085) (lf 4094124085)) (node (lf 1135030266232520916) (lf 105014366961700) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 115457138689183988937637950) (lf 828737101985349640) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6715398561535624495238) (lf 1080987063388209168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736546106338197510) (lf 7822284278442500816950) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 122607894986800) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 7231889378995314442276) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13624369291) (lf 3228009) (lf 9002920928561263624234) (lf 13624369291)) (node (lf 3288670225) (lf 1135026961187029016) (lf 3288670225) (lf 3288670225)) (node (lf 133605361377491) (lf 9150666042126304673878) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 105015977771068) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838921751) (lf 1080971125838446656) (lf 9003074055346641010738) (lf 5838921751)) (node (lf 31339772813337) (lf 7896071247040891846696) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120868889) (lf 1004400583371014164) (lf 8120868889) (lf 8120868889)) (node (lf 2056315) (lf 12818645072) (lf 2056315) (lf 2056315))) (node (node (lf 1826977) (lf 1080959575597105168) (lf 1826977) (lf 1826977)) (node (lf 106115557187741) (lf 9298140893534214635566) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838173) (lf 1099000915631702052) (lf 8657838173) (lf 8657838173)) (node (lf 8658034801) (lf 6567779561946705330196) (lf 8658034801) (lf 8658034801))) (node (node (lf 26940786647049) (lf 864783491727163416) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 9298122885732774887482) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 122609640030256) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 1062939679261065252) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p31064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7e0de829e891b0f2c24644878796121a0efc1b903bd13b62bb84ec89d715dc27544e98aee13a217ac39f05e9458e1ce9162854706f4151429d837a0a72150c1bd054108de0dd823687df0f1c1f744198792106220dc3c90835122e1e5848a89cb15dc27244e78aee139a1dac39b07690ece1cd83b28a5315d429445258aea1492291c5750a45149e2ba85268b0b15cc2c245898ae61622925c3c72495489e1e59226a43306ec90c41c98b9a07228fbc1a923ed466e2bb919aa38306f48e051a1873e46828b9c03b22e549b63248670a4d700ac03647b9913e1ee2133c1df03ca17841335269818203ca933c263013a01b2932c02707a1498e0719261a3fe0f423fdc89f0ff5497e0288192a4bb1aa492dc3d11052225a92cc0b52459495e2e491e2a4ab06a41dc52538f6a225a928c5c707b1493e31386290b594936026805907f1492e02c85e707dd492604e809900350f461de83d08b0f155c2c3524784fe0a044d75245a47619aa921c495095e12ac7de52418e1e15543a5523f836e00bc914859922f91f1e41087c6a47b13fc27d84f114e548ee32286430b5947f6093801a947328e48fe89ff060e27ea8fec31f061a2ba251cc32106160c7451c51398b9e47f27e0cfc1092e44e291cc7610e8d48b61de802701c247fc1e8431b863648b291bc5770dbe0fa427552359a6e3c742508eb4a46743147d384a121bd48c658b8a6d00ba272a1a7c39d069d2f96026806c86372f9418d830515e12f96583830917c948be01e83d8a45b2904506830314a948ae060848aa45301340f252278aea15dc24252258bca17843ba4293836a0a4a911c711069d12261e58488a4431764021921f8be6018c90ec8830f43218c3d04351873a0d4290dc39d0e220d4290cc611010208d2134c3a104d1485e1cd81a90765072e0db85cd039548562da85f2a427194432685aca423136c283520f8b6a0f42906cf9702223d7a5cad159241a483c5c6831f1729483e182830d175948368ac8a35144e0c1c514520b807203aa904c7610df5480e0db92029053218c41452078b9a1afa3dac8630f69481601a81c6a40700d40e552018b8a1d0435f51ff90561ede40987b6a3fb00f48be471b8b46169438d51658bce45921dbc39b035a0eda8fdc1ad077147e631f839904f6023c12d51f7870a0ee21d6c77b0726069c1b983aca3eb18fc3108664a3e71df41d551f18ad61e142318582a3df02343ba51ed878e15e42bb83eea27b044425780e08fdb22843f641c9836e00e40e4458b8ae606b42c545bda3da17042de913ca3db409c2dc9028a3d7032c24642dd872e0b728f4c79d1049472e1c991caa3cf0f1c02980a107dd47961719164a3c700d48be51e180f2105a3f2c8b30fc9477e2b58583027e20de43387bf91521efa333c7850ad618f421e8667106e20f2046c70d0e1616b2044c089001602320f1c1b903c5477603c8418a2cb06e48b251dba1ae109c86543bb87360c9c1dd51d987360eea8ebc16b015d475638785550e99112e2bc80a10895474e03c841aa3a31c4c23d8524a39f15ac0d391cb0b06473640e886d90de21b28e5c1a7075d02ee01980bb0035472638481250681471e3218774a38b15cc2ac8586a38706b41dd51c18d22032c14f51bf856e12dc05a80e2a37b16dc0e151bb8bba011c1f051b98fa21e76451879ca36f00cc07551b5817e46ce01991b182ae03aa8d7c1af0f9e208c43d81c307a21a842f951ad8e221dd28d5c78d104546a6041814902a2064a1a5c04b009200248d3834b0325469e0a98082a34b052c0c951a38e4a1aaa8d0c6e302120bd28cfc15901d9467625180b701c5466e371810909d1466607191978fa61ece44387b2a32b191c337519382f605e4134876905ed4646324826881eb1c3c29240ef81ea0034077518f80ee020a8c6c17f02f213a43ba84770c1e16b28c5c5730b15142637684a70a11461e1e49186a31302ec07551878c22020420c5185a216084482640bb817a02ec0c95179836e08440e347d9a2f21f62225c6530895460e1d08266a1db06f48765181a17e10a485d47df8af2112a3cbc7970fbd45fe3ee883390c620ca41bc8b3111120b645088368f1b1e34416517d836e07228bdc6e90be545e6450887aa2e70f148b95177885242fa425c87b112245d23c9c793109521f62ec83de8f231e4443e51758be61644353482f8f2220ba3edc8a30fb545ce2e584cb07b1098e1d08262a2e322843ec516f836e072a8b6c5db0be545ae058886b0f5322343d446358206041c00d46318c6a166c3185169820a040400d43b987360ee28b3c70f025a14928b2c05903c9458e1bf81a90771458640388b31149457e1c983aca2bb11743c2856d011e06942c1915b90d61e663cc87a9015d1b1e05f829e8d831b1c2ce86c0a2b345648ad8319060228e28add15917ca0bfc52a515986260bf41888a40a2af06e412e822ea2ab13f427d84ef14ed43ce1af8bf4a1db02fc343829ea007400c87690f320460a9c87c5003a0060af415282b92011454e8a982bd05724002879c2ab05824012876d0ed200743cc15882c7200543ce80982ad21e5454e7f782c7214943b680590ed056a44328a8d1510cbe196c8595151a16a1984898514f80a201540c9514d806e0f628a5c03301e5452624984a51f893f66121824904963f628a3c1a70755) (ReplayFast.packedGroup 6 0x2eb414190ad06e20dcc1ac8aab17b62e84095921b00ee4b8c119926d25be2eb44c88283116242b41b88aab06b22e84095837317b6486c971807717ae021c311801d006a00ac01b803321ae3fdc7b190bd1f3a18bc2e185c521aa4364103888d096e4ade95b83d0a5c7166c303920325c3435c1258ff6a5bf22c4094d2550111049e0938129003522264448664a5bb04ac90d52db824e039c0af52d98ec21d3296bc6db0ee94b5620086418c8210ea345c68b0ee94b4e01c916ea5a317cc967c7910fa118fe047863f0f594b3634086c2a5970dd43be915e8f4b1e9405752c98a821dec2c152a182421c1c1a14bbb8c0e08c2458c8b113224a845dd52c78efa4b1a5ddc089241e2eea963d15f0e5e4b1644a8816a53f068c14192a8977726445e98bbb253e0a0c5d652c383ae0bdc0c4919097774a7c5d68789034a0d549618bbb01224aa2961d1a911614a7e0d2808906aa0e141bf929f17b54b0631890d6979b153c2c448b1811222c451ac1ab02ba1622458cbd701120d545e9878508ba28d41c28383175a069c142929b2522206c295888b0c4614b43328bcd0c6e18f431f870f025a22c42934a3597b62f4c5eb853d258202241aa837f14694b065d681a706aa0a1494852bf839a087295ec26304d2193411a52bb8e8a161295cc1c3256f1f5c41552b58e12100428a52b38a821e623f2c7190a51047608e81408f33066c231828723e21f94435816b0f314ac6294852708ea159a957c46305124a42956c277011e4aa2955c03301094aa68af9299a53202ba953c88f0cc91f1e3e388aea54311549504a3597421c1c51a9284a54b01340f152a384660d4a950d1a917754a7e5d092938e0e4a163bd853d0c4a49de93b8582a3af475c0a14b43825a149a458d21917762d0c05091828fcb066c949425b8e0e22c431f822711121f94403928504b54a761f184488eab03540a0466987c611343b484ea8cc719a43aa8662946b068451a529b8f0e457a94cc7ab10394a5e2bb847522cd156e2ad9286a52b00bc8be5293a3e220dc0a152918f12457c8e6d1cd0b054a3e7fd91a71ec94a36015928b80f2022a447c81f111d4a262958584a50f06ac2c4528582d60d0a3d2c83d0f494a0e3249182a503194c8c15233a48648ca93fc0b124fb1ea43e1527b8f26209a93cc89510ed49de3979275912a219a939c1fb1ff9491e1cd91c2a41f06ac8c551f590521f2a8f9c1a923b145ae0d2845f22d6160a8efc0490096064a3d6c0af0cca1eb444751cf8c8e11328e3c16b028546fe008806ca37b16fc92e51af87c613aa8d4c6470ce1469e01781c6a32744e41fe518d911619928bac64904c9457606586910541451e0dd918ca27b16fc8d74fc1806646a21a5c011069528e62d99174917314b48ae42678372099a45bc19b23bd212e2d9884a916b490c7e048b3803e44f2458c77923e922a61c991ce8ccf115c33345878ae6161a453c27d248d228e011920e91431c348e343d987920f6218dca390635227e1c991f2913705f48c9487d877e21f2446c1af237921be01591a690c7009c8df483b8daa1bd21d7c393075d096e1cc825a88170f0420545838ad6160a1eec3bf07b90f861df83e085bf0e5c16f41d5836207520e8c1b103a1074e0d881d284af0e6412b42e1872e0b8216dc39705b50b661cb82d8867f0e5419f4259873209620e1c1af03850a560da829490430e4c8a343ab87260eaa1d4c39307510e9e1c983a688e30f0c23843df877e0f7a236c3c308d911be1e1846e8a2b15b428a443b8ae210ea3e4c8210f91207e410881e9023208440847ff90421ffa3d6c8210f5905d643781748f8b21bc3e2481390de20ea3d5c86f0f551eee43787ba800f204c00347d790261f5a3d1c8130f4521664318858909b218c426488b911a222a420c88d10811fae44687ea8fc722343f147f5913e1fd244ac8a9114d2176454885c901322a440447f391521fca3f0c8a90fc121d645988748f2b22cc3ca483d916620f2403c8b3100d1fde45987f6910f221c44a4857910e215a401c8871005211644d884490ab228c42a4873914221ca3c5c8a10f15211e45088468ebf22dc3af487991721d7a43bc8b50ebd21d6458875e8b2f21d42cb487390e6165a3e6c8790b2d1f2e43b859682eb1f2c0ba47c98f9a05d23cac7c902e9001e3ca80068f1f1e3c003478b8f16001a928c03b098e49ba19ec39506790d061ca834086870e541a145138ada144a26ec56f09b910e62b88438887b15c421e4473878611ca8a4c4ad229148fe1e29250a45f084c91f40f58aea03d2914c1b9245145361e2914ca4570f149175223873a488a902c3cb245547962f391e4836f06dc90251f1834a47c28e5c789239547861e491e0a3d71a448f551d38792474a8e2c1ab238947261ca91c8a3bb0f248ee51bb877e46ea8e8c57523a146461d09190a2cf15548b35179807245e2132c3a104c909ae1d0826a838f06dc0e3444f8af2113a117c1bb045d08ce0dd8232846306ec118527187924532290c5750a4149be1e283d8883b0f2420e44178792105a20ac3c908291b1e0de86c6889315e422444478af2111a226c57908990bce1cf82f285ef0e7c17b42f9873e0be2242c3cb09090d4e1ce8352869b0e741a641e5837207920f0c1b903c1079e0dc81e6846b06ec11a515780f6455a14dc1bd0535)) (q (ReplayFast.packedGroup 6 0x2ee29bac687053936ce13a8d391b5317249014d938072072a6c3c4c919e305640774303802a03c213ac3031b0e09d415982ad056a33c46c78db31b26055c1ce839b26fa03ba6d2c611046d36863ef83ee9b274dd4550c39f07360cc213ac27503d236a42db8aa11b2600a444687d510520f4424784ad092612946788da11b4a03046ccc159229532a639f86c0955b1a1439f86c4954336a43b883a107362a846d78d830cda19745d58b4104ee263a550caa1037e09d410e85c7271d2a866d485b726ea09d40f4839f0736123c9d08cf12702009444687d50fa21ed43c880e106621b9c2f985d9022236641f88ca8953f2a8454f835d15594e866d4876d099636cc9cfc6f5273b1ba4458539b80ee08ba8cbc0e1232e22329ccc6e706614e5e2ec804307c14e56012939381c2465c0e153918eda1bea9c4c5d924294e1633f937f817211c29bdc02d09864de606080f0946f28c4517852f146d4dd60df821b04e9362e3b686f8860709d40f4839d073e0e6c14e91c1263a1a1c6d08cf11b66128c16580250b82070c3e9888727121b9c1988b951b1509d61818d8726ea09d256fc8870fa50c0e9bc8d39073e0e6c9bf8275873e0c0c1cd8b8d15be0e8413a537986060e7c1d0839b26f64e546c391391b264e44181839f073636cc9c28cf12702009c25b9393171a19e414987ef0fda1ed444880e10d520c7c9bc5395873a0e7c14e829b0b3a00348be5393a6ea0adc6c353859b660e741cf839b263a4e146c382ab1b160cbe9c1832ea6f74dec5c68adf04eb09d459b53919b5216dc2da8d392272364a181c39f07360cb4181538f806249ba9c6c6790d514e2e3a08388a7130e741cf829d0cea1a1c3548db2a7030e741cf80b3016a0a6c6c343098d0a4812181d3810736362c9c48303061228a29c4c9f9060a2b829c3c39f07360cb29c2cdb3073e0e6c6d4938311620cbc3758d8aa7071db437a5381873e1db41cd93751b0e4e0469c937b1b660aac6c586f5065d4e069ba8d87073e0e6c9bfc2a726f14df635b838aa6f74dd46c3839f0736072467882a926f30cb46c5427584ea360a9bbc02f0b9a45f29bac39d073e0a7414d931d0b3a1a1c0068cf122fa36cc1658d38a6e70e7c1d0804d03bd4dc61b7889ea6df0e543838874a5531e1c0d1828925511a2e347868aa6db1c1c39748b984f622e29b5c19702854da635986bb2425190604b8640a6cf1da433653198a5e1c143bd819b25920dec98c536580c646e40e15363826e1c64292411f823e050a9b0c1210e0e0d029afc1ad0b114d763bd852f0b0544fe296840108a244fa9adc6d101fe0b7a9acc32b23b14d5e3fd880aa6ab202443b4f79a1ce3de40ff9034a6a7283c3108a0aa6a3080c7fe534f8b860f42807d2750e653dc67b8820b03fa40d27b8cfff040a439a7a5cf4b1ee2403c0ff90a09ee308341038fee9e973d7c7b882011e954d3631a84ea817701dc0dd80baa6970c3407c86cb05bd4d263118625191d45169a491190dda45129a4c6e90dde446a9a3c4f909fe316a93bc6210e6527d629789f481931c1493b40c5819203140c9534588ea13929a1c19f06de1df418883aaa3870e7c19291c2a6834d044f08451137d4d0622f8455189d2f6e04f864717b54cfe0958350a67b30dc22c89caa6771e1431087050a5e1cba99cc453189d4cde99b9329a652323299bd33708c6116c627533793c2115c4df53358ca60284226530f81fe4c3a999c10b03254cc603b932ea6574cac2ad9300a65f181c119532d80ee08ca96ec38325b94cae2ad932b08a2117c8d489bea657278422a91a9189d4ca62288c52a6034c044f0845d13c94c9e0959222a603117c2308c8ca5831a1c36151f98e1247e28c6c5490c3e1de40cd845d2592463493b488990ea22228ebc1970f561f148eb528f8122065c22c9285a2b64b22940c02b010549fe23a84e8979b49fc09e47b982420e540cb813d0f821ef43dc8795014a04623a9cbcd0ea547262e286bea1fb01040ea4c878ca64c025e6c2870c3e118438e92c08ea7022461491630ea614f42a18c8d238a31b23a9c8b1180a4a148fd839b23861c743188625251e2fcc14682fb0e0e2a1c07c8bcd0e5e1cc43a986a505ba31b43fc8559101243f48e49281190d2f36452880723922f34643528f864a2a1c0ae928ea50b30143838c8d034a117c942532582d20d0a991c7050e5d4c0e9818140a6432104435531f851a472298ec0bf05354c6e08484eaa63349d439653178ffe21e298ac091011e2daa93bc77b24ed4c4e27b8c74a603028413451f9844e47e49808342a6231a1c900530f8da20b72947c8b1166201740e0827f251d4c36225921902394c2e00980eaa613060c3ef5307864a4762982c7c702854c0e3e2880ea60320243f3518d90d61d648c652ff8066463a97ec7c70e594bee0c18526a5f31e442cb52f583ae0994131876925e94bde0eb826925eb062417b5281853a0a6c06391d097a711d48cd411d81424a02068c0d1023926463c8882491632644458845f17a64bce9078088a5e300dc91f52ef805a477c00d52eda3be01b2975c3e708914a460d39290a3b7476c85e52e98b364b9e2d586c2a5cb17348f152e3805e4b7e2e4916ea4371e9421d4bdb87ce11325ebc3e307e504fe06a813e975b21744334ba1a2be050c555c7c5103922c64c888b125be) (ReplayFast.packedGroup 6 0xe7c151818b0eda06d433c84eb0dea122465c884b1166125475f484b8dd20e741d082370bb2212c2f98d3d193e21ea65cc6791d9635bc7868021056a136c24a80b903863ba42384cb580420ad44464c9f8bb20efc3c6887310fa17fc2fe843508323bba56fcce519c2331466d8ca3195a32d42fe83bf0bb21ba40d7867914934be42f94a458bfa21ca425c5d90be622143eb839f07360084910888d022e0ad442548b39d9635547138ed7004219e415a86e90d522b7c44648518b6e081415f885090970cc470c45098222465a26ec5a5054508a613a93bd03160e741cf876d07420e6c8a693d909d613740ef81e1270e00fc00880130b4616942e986fb046e0a8c18d8dbb1c32392c72e8cb90a1239549e8867f0451142626084bf1a02399405a82b71482494c4594229877e123c1f0883510621e4c1148d0109824dfc72a422983660e741d0801f016a04440038a450452287226ec275229a4f643b693bd031613ac247839d02fa0e7c0f4850909ba212c64f8cdb0bb2292467284bf098a3964667858909b602dc66a86e70d621bec14e8211196a328c33f85b708e217cc3c8884899ab327c05b84db19aa176467e8cb50cfe11c4424882f07ba10d49d88cc90a1a29c463a8d0f8a0231c267ec39d073e4dd2524c5d90b661ba42f9887b1102211c4438a41196a36cc66784db016e19dc2384a418b660adc9d7484b877e37bc8a6850903d2123c3b3817d030a010c4258a411492349c69985d90b661ba42f9887b0f1a21f41f0843509b6346c6d984b919fa162469081b50cf24f4c43985270bf24772524c04303d2123c1cf839b003e0444031879f0f66215c52483311e6e04441cf839b276a397490891591e1a22cc6d980b51c6d29260f4801f02224f249ed8db31c7e465c9018d7a9483212c0f4848f02fa12fc2628e590b12290400f80430222018c3cd878d108e292478684db016e0f842c884709493176443e83e1086a136c9d88f071dbe1b4420084f514f1290602181e90eda4ef40c584eb073e0e6c6938d1b0bb2136c1f0878d10f64f3c37783311a01212e02181e9091e0e741cf876d0dce1bd435886fb097e0a74108884b1a4e346c67e85d909b602e433f83e108e222e63c9883090b316dc428d2d11119212e00f80430222018c3cf885724223c3471891971ac513760f4848f04ea4ef40be876d1d963314687801f09ba13142c4884b0d621bec9db82111aa9212e9de84c51d8a3964088839f07361b4437783311c951b4653e852d1505137613a93bd1a1e044400f8ecb0eda062c275848f073e0e6c37a8ed70b661ba453b8a4114aa1b4407f884b08ce36cc26e8e2710a20adc3ff8d8326b5212e687811107363b5c3748a55073a29241d08a230b66007c2478ebf09a202dc33b88590d4e212c54588971126211c2ab87a10f222a0c03385f7117211ca42cc39d07361c741ae93a31cdd14266f7914d27b2123c9de876702fa06143b6917324a2130437a85250b124f5478f8ecb1dae3b1475f85b30dd219dc9e686e903d24ef444b889910b21f5c9f08d550422392c08b85090a5a29f29f0c39d073e008444682b5263a389a9e9c5b30be6220444393cd8d4e14f429a8c849e3f05f42c481850ece14943b686f5277a062c27593e11e3e3c3426d93d30eda1bd41cf839b27994f86021876d0dea07a49de818b09d60e7c1cd85d927c23c6426d83e10f1a21ec9e693cf87420e6c2fa8b7b184609e49e753e18bb216cc37485f310f61e3443e83e1086a136c9d88edf080229f49efc4f719094f560be8589030a1d9c292876d0dea062c27593d4a7bb170415a81c2a7b7010c031879b0f1a17649e483e109b63c629eccdef277a062c3b8817d0eda0e841cd9373042a19c46fb8eff231613ac72886fb0dde4f5e4e9828304e20a1c5af53d5998a336c6728cd5199e1ba426d93d398f614b463a53d19c96136c72a53cf94ee31ec6118c75022e1e2429688a8a79b0cc49da53cb89f214044e849d393a624fc27b89e0a79316cc3749220a78f136c53b53c58df62e529e1c22f1b714f061968e5ca77f08c46dc53b98222018a9dbc207073a0e7c0889197053a389a8cbc0b50566465a9d7c67927413ba642687d49bdf45349de93af1bde4ec49db8e598ece061425f84c50a4937be0be93b90b12396421093bd1d6e3ba40c587710eda13ac9db857d097e3b7c3388def09b6198463c53bd873e0e849ddc5e700b2079a9dcd3af03161db426284b909d2492c9dbc17d23164ebc3b686f507f64dcc10a9341276b4ed437786ed1e6d4ed672e86e91cc939661cf8e5922ca4dcc1fd4e599e3e05f42c493af0eda4ed466a82150df639643779340a76b3c7c0c287670a4e05f42c487710ce238040538661137a277c89f89d8a767009415f810f232d4ec61cf83a1082a105c2d1801103cd4ebe3b8818f073e0e8422683e507ce079a9d6c60523a54eae37486a8a753004404253a78bb20f729d2c51723a54e8e0ae838ca7431ba425786a8a703172c262914c9b670e741cf80cb0d220a8a6d7c9b104e22d826c7c39d07424e6a5ddc39d07422eea6c1c679016a360c14987ef0fda1ed444880e1063e1aa26c1c307060a038492986a89a73055c1c342759b6636bc13a8d8f0492360a13acdb304ea34e49be8767073a0e6c90183870b9a05743a3537d873a0e6c1c44bb9886e))) (q (q (ReplayFast.packedGroup 6 0x1e442f885f30cae1b9c309c62b09bb16ac35f438b873a0e6c725838b1a9e388426e82ad1d624e2c734438b9c960e7c1cd838b1a86185c6a3884b1946008c3098d7b0cf20ac46a5937d0e3a1d146b484b107a2209c44393990d4d184e1c58e4b1a86185c6a3839d073621f467582af0c2521f62e293bd1aaa212c6518043004635bc2ec818b0eda13ac43e873f1ad212941e888230f1a0f8426d8d6315bf1a14459c0c10986122243ed3bd1aaa212c6518043004635bc2ec8cb115be208c261878d1ac6136c1f04617873a0e6c15582a51af6184e9c58d4a87170e741cd86130c2e0ab415982a70d2e0e2c2e2887d071222ca658cadf195b123c1e84adf873e0e8436285a503ce002400980f0916700a49de8e7f1cde390c4258cbd1a5a0f4424784930d8a1a1473a487d80524ef43a0873f1cfe39bc7218e79094a0f446968cbd109708549b9438b8d2e00a49de839d07363b5c79b8e891a6639942ec832f042a33940218adf07a2055c1c58745094a3caa34bc1e926e607a41cf839b278208041038cb08c2f392c71f839d07362eec6dc823f27163872309ce4b056a376411c8bbb1b710cbe1cf839b065d078630981e11c96137430b8d6f056a38da30bce4b0d2a4ef41cf839b0c2e35546ba8d430cf20aac34b8d47194621f40f4832e8c2f392c15a8e3b048e376226ecd4f056a38820f0c1e11b06353a0f0c613277a13746d2884b03c235d4014861719c24dcc10a81e91cc2070c37587d10f224e2230bc0290bb219e40da83bd0086081c6908d2d0f1a21cc1e883df0962127c21a84031e4a3c4c77785172761078642585d90cf206d41de839d073e0e8430b86971946010c43e81e903be078400885a3046e34f42fe84270f9635644198ccf083121f62ec81b5077a109c6ac8cb91a7a17f445987ca8d2f1a543b8876d07420e6c9b982150cda34fc6a386f70cba1bac30dcb87185209dc4f246178cf20e741cf83a10c2e07a410381df03c24dcc43e80110b4617f411b8cac89bb184c30d8d6f1c6e00a46d984dd1e1a07a472a461b877a4ef434b8d551c4e3b440d780291b66137475f81e90cee127c0e187cf0faa1f4c414888711461aac6e3861b10e51a5e72c8db309ba07a434b8d751e2600a472ac49f193f4adc0e1469789ba07a46d985d9077a0e741cf83a10c2e358c33b849f0d2e079c2d185a50546005405f823719d634f401381b30bfa47d41e84697877a0e741cf83a1007e0044009804d0546328c2d588a3046e208c69e81b3193d13761ce839f0742077c0f0801309b9185e01481af0bb20ef40e1913d0faa1f44414879107a24e242f886970c2e21ca309c6131ca93976021810f00c539669de839f074238847138d431c7600a472c81df03d239744464e55873a0e847258d431c7639542d18241277d39760f485d90fa21e442f8865d1bb1396672a85a3073a0e840088237048236e272ac39d073e0e840f3801104824f0a725c39d073e0e84718c29d0536169400981e69c330e741cf8eb126ea3882309c61310963a926f7c009010d333e21a83de90973cc42168efe8c27212c66786131b073aac1238de48c274ef4014861319c23b449b9821503d23984153888d0fa21e4437793888c27184c65c8d83048232b26c1c39f074201340f385a31b0521f62138029077a371c0da839d0b2e1f3441787d710fa07a444682a70482184c90c8dbb042a32b243ed3bd073e0e840ef81e126e600fc00885a3198a332420c843510f9371e9de839f0742174c2ec81e7009a3312309c767073a1dc41cf83a11b06168c30981e7002208ba6c1c39d0742091c12082311b6d333e42593bd073e0e846a78ca31aaa35ec6ba9373009a17640f48d3f03ce19742d285f110f6333c2138d58999f0ef40da8cb91a7a17f46c18872909706d49de839d073e0e8442581e9040e077c0f08d4f1aaa35ec6ba803f0022168c2d285d3077a08dc69e85fd084e356420c843510fa20bc6c1859690974ef4667884b1d1a36966aa8ed11b4a109c75b4da5a77a32e41208dc69097212c6a78d75084e35642ec83bf036a32e469e85fd11661f2c33a8d838cfe358c1cf83a1086235a425d851700f2122c20d80130b46079a459c0230bb2010c41987a110520f8403184f307a1212e2ec80430042212c459839d0736223415982ad1a1234e47344d2d80421764021839f073620ac41287a30fae1e44030888d0be217cc15382870dce0cc46ee484b8042176402183bf1a5a228c411882b104a1e343d1884a9a5b00841ce839b1b1e34b421684271b06223415982ad048233d469c8dbc9b07176402187cf0faa1f443c687a10f2221f403180610be20674048865d0cb2486a696c0210bb2010c69687d50fa21e843c8806309fe17ca696c39d0736223415982ad1a5a34e47414d2180421764021839f07361e6c3e7887b00c622342f983190dce0cc47304cb9873a0e8465c4cd58cba17c2667c39d07423ac46bd8f3d048237542138ef5197301e46d24adf873e0e6c41588250f461f5c3c88063111a17cc18c86e706623992459c7cf0faa1f443c687a110971e441f0806309f217ca114c275277a0e741cf83a1045216642d7859b0b3a173c2e585c703c2079c0f4803f0022004c026823705462b7c1e9884b1af63cf41208dd490970e741cf82a3074208dc4258d431b72090471d484b873a) (ReplayFast.packedGroup 6 0x13e45e34eb78e7e157a752c5770aea3a92758c685244d3a9606084869d370f2c8f54e938b924a52746c2d505253a2616581c2852317c414880609d0717249694e7f8aea15e473cc605082939d63bd87328e331c6409b83508cfb19f4383829493eb27c44fa89f29cdf26442f84e698b6a399637781f90be533561068cd49cc34f2c4e94e598b664e8272ac339046938fe3da884d1c7e038271dc04703a538de40483409c334d9c37a4d7b8dd2140a6b4c6070c65358e303862e9abf181420c4d598dd217ba6a1c6110835349e096852899d71f4c44393a097f70b8c0f24bf58bb643f23edc5d90be51e3e3ed878e97cf22e42374bdd85c60a7a5d0c3ef009e0ff25c6c51724092d16014934e96731e5440a4b3783322e82556c0b90cfe11ca549c73f071b1714362435b8c0a18ca148c27b03a508de2e28aac80df07b46a1806f046e33ac6a582af03c20e741d08d8f1a7a0cec1ad423783da353c11b806f1a96351c6a18767073e0e6c1c682b11af62a4c148836306760a341ab8d3d17be2f9c5dd84c90e990a466a78d4b056235ec549829102fa2cdc26184c91ac635a42c480b91a9e07841ce839f07360cb419881e90dce1adc6b785db242a21ec42384730a6a14b46014b379a960e741cd836b17e92a4e019848f092612946b18d690182467a148c033073a0e7c33f828f0522358c26180c117ba03cc25281591ad10e361ce806f1a9607b46a18d8f1a7a0cec0f083a106b72a4c59c406f83da350c6a7839d073601bc69c8cea80df0d6c05a838d112e2cdc6bd8679056e01ba59bc39d07362cda1c6c39d07361ed41c68d7b166f0e243a187411ad210c46ba438d873a0e6c4318139070d01be2df8027073a0e6c355871d071a04e49314045836201bc0228006846f08dc6a1835b1a960a940f082d7073e0e6c5c683a51a7d0d6e1ce839b094a35a40ae8386846f350c0f082d7073e08dc6758b37171e08dc67582fb073e1db41cd835b0df22e521adc35b1abd2cde1ce839b054a34e46a5435b899210ac6b442379a7e357c11b842d1ae908de6a182a903c20b5c1cf83a1177634f412a8b3683db07b46938db3073a0e7c1d0839b05364c7414e80150b561a1c11b8d3d06b60e246b18d4f19d612843b3839d0ee60e841cd838702ba459c6b484d50e8e4eb46ac850d17f6089c5b7435b873a16ac1d082371a7a35ec6b18d4f19d612840f08d4b05920d6c549c2551a7d0d6e1ce83a107362cf459c8b3b09aa0d741ad8b450aba2a4a699c5db23e9349e1ce839f1a370a742ce920283db0a2c0f685c30b823862684c00d002a021a680c011010d33960068cdb802a021264fc3d124f611c20f6cd09005238dc6d981e119ca0bec0f68c9f1a3633f46998d01093e19dc0e187d3110e336a64fcce51a1212b40f0802903da0afc64f4cdb8d521b9c66d4ce59a1238dc6728e3b1a4e00a46d98cfd1e1a3cdc1658e59038538ee0f081eb03d20e7c1cd832d1bb9342671b8db30516078474d8d09004a395471d8e59038607ac6f24e598cee128c05b87cf0faa1f4c42387b5110e11c407084f90d5139561658e189c97128c33b91a29c7f13e42384e3b8516386271bc39d073e4c726eac1eb03da3772672c39d073e4c746724cf58dd61aa2672cce5073a0e7c1d0829b053a00542d5823719ea08e467c4dcfa56e2232672ce37005207840f88dd5111a1f544148ce5005207840f8888d0faa20a471d8dcf073a0e7c1d08077046e16ac14e4dcf9b66373c25083d09c7700a40f081f1111a36cc1ce839f1c764dd478c4e3b83c2176c1ce839f016e128414e86750d0e38ea6eac39d073e0e84165829b053a00542d58687046e375411c8e129c770ef40f081b10f9e211c43984730bfa17fc2858f3d275a3bd271bc28b073a0e7c71b931d1c320b2c6844e379b663a6c1e181e10bb607c414581b1073a0e7c1d0829b263a0a7470c80b3002a342433a85ab004a128c11b888d1b821f3c423887308e617f42ff850b1d564eb47494e278bb2196c2f84e218bb237aa70ec6ef0be537ae33085f09b8f044c0704b5f84e20a0c5af4db98bb217c26d2c4371379360e34284889a030b041658d009aab132c0784d2d82ae022a690c1171981339625b83d099c30b040e1469780460f448f4806084eb16fc16082298052327a0f0c22904ea1a5c0f047cb90661f2a66dc39f07362e52667c5a30c651a5e34b821326e5078611481e1199e16dc2da8d4e999f3a942e18d6e83c308a40f082749993171435e85ab0c5532f6144827b16b1212e32b85f08c2f18148ee438b8b8a1cfc35e41e1a77a078442583f883c307849c8839f07362e541988d4683c307841c586171979331625b9258997b1db465e86f5154133060218062997b1db437b93b5116132e637b8cb18dd622c2651c025021e080c9b2461783c20e2c30b805b0d2f4ef41fc46178b8a4ef434b8617198a328c6f58741048a39ba34bc5c519b6328c7038741048a39fa30bc6171962081434b4cb19b8e00a41de85c5035e1d9c0c2839f0742070c3e787d50fa21e34414879107a24e2424786e70d821b0c39f85a50cea16ac34281e710e6149401f8011009a0f7c20d84031991185e30b87411cd209146f246179d4a4ef474685c519463304010861699470e7c3b683a1009a212c0f385a510fb1bec35f46178bb2171410381c30fa2)) (q (ReplayFast.packedGroup 6 0x48529dbc6a118dd4ec62bb85790bb617649b953af802a03aa9d1c0bf01d515fe2bf8a6ca457173c91553998e8a1592086c43702194e2e4c883d099bf1ba466f8824a7130fc46ab537f82721c742b1537d8bb601040fd81d2a6eb15dc2bc804300824dce76a924b1b6128de0ad85730aea132451b53478c0e08d2931c4bd1d49494e2ff88729e6f176c2ec8f359a76492c6ab4f258d0e13245494f238aee15e42ed85d919e6492c6894f1f8dd21bbc7334f118aee15e42ed85d91b3a492c75d4f0d8aee15e42ed85d91e03365c9258e909ddb492c1fc4edb8aee15e46da924b1db53b7e2bb85751d953b3e2bb85750af23aa663a8401188138e601d923e9c1715dc2bc85db0bb2374e6d3924b1d9134ae1008cfa955b14345564cdf8f2217ba64ec68718c302fc1504b39a1da38f2561ce73055a36747278e2d11670b8c876467d8e8235a2049c093116504ee10b92948127024c33e84bf1e2204ec2658d2b0222337c1f88ecf09b613147918f010afa3b7a049c67d01263aa4487c5cb229915fe28785730aee317c27b8c6a8a1f15cc2bb81c98a024d1a049c67d1d623c44249867d0392024c013802924c634aa0e4c5bb0b863c9479a410d808e17741ef409387a2024c2b985770cfa3ac4788857518c6316c26d810d03923c8c39f8e0a8393143478f410d8ae619f42bc85771d9e492c6d6857518c63ac4788876f03223cdc791850d1dda29f46e9826b24a62dc2049c823027615cc2bb876b0aea13dc2808c5918be1bec0498c610a5e157c791409385f604ec27b85770a02317c2ba8c59121e15e461781a1108e19f47588f11078632742b48bbd1e1a11c4049867f1c720724695810d01a62b0c9b983550e860e147918c170a1e15fc59c83aaa6e719f40bf818702be3adc70541c98cfa15dc87680bf06520b8c0788b111b5a00b40e48cde9e1b19f47588f110aee02cc05b80b91a5638e487680f105c60ca401680391b5a2c447868cdea54319dc8d1919c8cfb19f4459cea91e0e3bb420f8f008cfb3c0409d85770ed615d42bc91e11dda108c2108f351e464bc425c867d0dea4dcc7888cdf08020fc476784db1dbe21862808c408cfb04ec263867c90bf121c91380130b4a47b233ec1111a55144e09c88b2808b19e43db85bf077a0adc43180b50d561aa40ca81230cfa0a5414985390a260da407c885f10c21fec40887c9269601149505373827615cc2bb876b0aea1bd468793df18e9343e2b985770aea13e46875367809e47b29b2c7650ae615d42af856102ba1d226b9c4bf1d6107260f481ef039235ca9adc6710c55333e2cc8cce9d6f15cc2ba8eb6a6ab1cfc2b985750992157a97cc5c724a14b462608ea4a27b00f48b74f3d8aee15d42bc8417082a00542d5848c9e6f15cc2ba855e9dd3131c2b04a7d8aea15e40408611083928de3a1856293eb1a1c15048b38e3a159209dc575027615cc4fa871d0aca04e42af848f146e39fc77688b3098a132425d8ea91a563c4401380b701ba1ecc4138da9269e35ca4f9c5730aea27cc2008a7c93e715cc2bc89f293eb27d451bca371e01382e2b985750abe158479a87651c163aa40ae93810e913a062ba8579082e1054005859b24dd382e78384271dd928de3b785730cd628dc2288453150128de2b9857914ba025622e8a5e8127024c04a878a93eb15d42bc8e7f1dda27d453f840114c527d673f8eed02761cfc459cee90ae61dac2bc86f5116610044f9ca5d09ea2982459c5730aea29e4774876b0dea27ca09dc5730aea3c8c09d8f3d11663a041bc913c916728dc79185730aea04ec4fa88b31e6e382c79a81571a563cac6b982410566374c1a28e38a4c7364c6b94e0b9e4615cc2ba813b13ea28dc79b88b31b5235cc9318e0aa56f4b1439552638472374c0ab83451a560acc71c4f379c163cdc79a92591ba608e47924f37848e3cda92cc6071e7701dc11a4a379e4615cc2ba813b13ea28dc69581571e75494e12a8e0a9e773c8c09d8f3b0ae615d474087271e7b29fc2968a84946f3c8c09d80cf1e7612d445982cb056e35cc71c8da9240628bc79a85cf0e46135453748b38ae615d451b413b8eca22cc6b9813b1b521d1a459c13b116634ac79185731e760b2c79e4a2f8aee15d474d413b82761d0479a8f23085e3c02459c13b1e4622cc0778a2f0e82132c79a84311d5128be45992531ae63c8c3b285751e761d1c01993ad01d63bb406080bf1e2238e428682b5145d494e3b28e832437364c3a348b382ae04ee7918ee90eca15cc2bb85751d021d2c3a6913d027600cc6d493ad1ae63bb41568e390d0e02fc45980f11e221adc2868a7d94f227ce27a8a7c93e30ee4198413b9d023c8c2b9817f030e15d4695815f027627cc29689f0a347494c355519f950a28c434f8a82a2b314d454249f593ea456453c854114fd45662988539150944f679185731e7b15d4518852d145d21f6343887c9e6f3cac6b94f31a3b24562795c5cd24053c966d48d729e3f3c1c7764edf8aee15d42b98c710af23b7c61e4f19a3fe0372789c85510493c360f78d729e0f15d42bc91e09dff15cc2bb85791dfe274422889b69dff117c2b985770af2115461e4ef58e124d5498f4eef8f0e0ea2774c5790aee29642ba8a711dbf47842008eec9daf069c3c487050a5e0dbc9b88ed1a58a1cb2765c0c109193b1644388809d7f) (q (ReplayFast.packedGroup 6 0x12547058f0d27023b6a239c5db0bb2452c90d8d8d13e632245d082050bf61bbc3b586fb0b1a16442b985751b9e3c347838f1124523b6c67a88911132211c3eb81c3000611cc2868e0b02b23ba2914c4cb0afd373e0148dcea29727cc6448ba10bf6176c2ec8d8d0dde16342c88c9125a23a9476d8f0d091e00a492e4d899c56492c6c449f38bb2176c6c681130ed61bec377857714ee15d42bc89f32295486e2bb85791b46492c7614cf58b1a164467a520ba3da00fc0314cab8aee15e4663924b195546c62ba8579084e452e8f08f109e6f1a543b5939e9d7f17ec6f68e4d806615dc2bc924b23da36440088d2c9b1b15dc2bc8e4d249636322cbc575275a17ec0198cad158607443b281871e6e024c76d85b3191215dc2bc8ebf2496355c75d8e2b1b9206bc1e086790bfe165c3c88ded1ab23af275fc09319123b6c3b58d3b1b120ad49cf4e5b840e32d2656cac303a217ec64480930aea174c2ca85930b1a176c2ec8ba11db64eb47888e5b1b3636248f6803f0022013c67d8cab004232d43e787d510523afc6c080710f1602e46d192d11d4a32b47864ebf80661d940c386071d7d396e01980930eca15dc0c385792496396c79bc60700ee3afe11a8d2d069d396e2ec8dc90bb208e46f64ac38bf62b0c17186c70b4a396c751c2152451396e2bc857724960fea6e5d1710f3533ee0f8820719552b0e56185fb03a24cc405f8765030e00cc075815902ae0d443a582a1193b16ac2ce8632974315dc2bc8f3683a317ec644857503a24eb48b993551aba354c2128d6c95871dbc0c882688bdb1dac5d041d18bf6024c3b585ed03a24d545618e5b054e0ae471a8e7d0d0e2e8637d9200958745cc9aa8ea30052324478585b70b8a124c1e8882322e22b0c3a08e05047235a46e84ac3a6aa382c3b281871cfa0ab471a8c9d21da0d4416a82e30c0e01dc1198ebf1b4d07462f680930b6e17ec2ba8b7f275a33ec5d08f111d2e00a424c83d1104620948b88791229646c45618e7303e20ab4716823f21da372c16a860700ee074411951b18aea4eb42e287411be608e46b48dcaa2973c442db8205054e0ae42f98e2d1ce61b9c9884cfb8aea4eb42958c9119f63a7a75fc1f103a3094c0e84deb817e055c8a54ba196fe17b45d085fa9a63136c2be8ebc974315dc2bc83f307fa0f1c5d0804f0b5234c46f584251cda0ab47124deb8b4617143b7874126b534c60198765030e02fc64e801b00ee46c41a84bb997720a9c15c8e1e977339141568e1a8bdb17ec2f685c522e637a412282391cda19f46e245ed8bda1b9c2fd80930aea4eb4698820103e24d547028575275a32442b985751772368c6ce8d9f0afa14345e44bb98af215dc9258bb91bda37ec21b8df29a6300a42db81c30fa21e442f98f1126aa10947054d2b8ae615dc68bcd171d7e28c268bc4f50a0228b263ac4db18e933ee78584251dc517b62f680930b6e17ec64885c50aea22c45bf93ad19f60ef401481c30f9e1f5441483d1091e4d5436186751a2e109424c8ee29a2f16dc0d78e0b1dce30b6616887299f715d49d68c910ae615dc74b8e9f26aa3a8c2868bc909ea2f12648c4c31d492ee62b985750af22ed42968bb696ff45cc2fd45ed812608040f88d850aea4eb404988b10bda15e42bb924b0ede37b46fd8671177237ca2fdcc89012633bc2fd8d3119222dfa67bc2e3053932462db8c911a1a00a468b88250f2217146958cf7047233ea68bc575275a345c1e88425091e3adc6924c918aea4eb49c093cb1a3130b62ba8579080a100c5da4b7f9a6e2dfc2ba85fb1a624eb468b83c10126322467785b7035e3c8c68c8c2d1a1a171c64885970f2233ec6acc5b7040237aa695c5b71e46181c695884b0c5d32462fd8d310ede17e4338862e985b15d49d6841f1a2d17ee2ba85791922322467781af185a024c2db8d190bf63c8c69b8b7f0782165c3c8865b1ab145e62ba8579082917ee2fd85fd1a2e29f467b4c2d985a34349c08d251e0e4f32648d1e11a2d322601c8c891b5234c2644c039191632246864c8b8b9e480a644c039185b15e42ba91e1084e345a5bfc5770aea19dc33c8d1f1d3633fa522c87b0bdd00e601c81590ae615d42b0803902b200d452292030116166400891ec948b131c1f947298bf621ca391c87b0f1a46ea34bc1b30b62291201cc7651b524f3c90d93cf1b521a5c5bf8c2d007205fc0e5872907721c8a616c76f0eca06440c38157240606dc8bc826907220e3c2cd859d064a482c363801525451ca67a08f2f0e523a2a5bfcf2b16fe05fc7a08f2f0e523a2c0ab91d907212dfe0bf91d90e4730b4391872716fe3a1a616cf290e4a39f45bfc15707211a5e9e78da90ede19b401c80930ae61dac2ba81cb0d2e1bdc5bf8c2d1c2e377c3758c8b192130b60bf91d9191219747a08e630dd60a146164c8996fe15cc2ba8c890a5a323a5bfcf291c0a3cbc72d865d0dd6324a34bc03903961dbc0c8917925a6071c13485af0b3616742e781e9042e3b7c5bf8f291c0a3cbc6d38ea319b23c2c32e8041093e2e24138869696ff06443b782690ae615d42bc841527a22dfc9e9852d26914f4e779850d1e2d2dfe644827316fd4f466f984291c214f3e6d485750af234c469291e1279b10a468b4c8b8a5a322a9e5cd250842345a9e1c1e922714f0625d8eb0a77f056c2b253bd9322) (ReplayFast.packedGroup 6 0x15e42bb924b0bda34ec1f88d970b4e17ec25685b5004e0f4441287910b26166423985f103d24a522f6c5790aee492c1f88d970b4e17ec25685b5004e0f4441287911b3e11cc6ac8d848b4f15e42bb924b1b3e0fc46cb857f019e07442168db08aff164c2d485a70b4611cc2bb876b0af23b6c2d989f30bda492c1f8804f0dea365c37484ab0afe2ef40678c8916fe34ec6c48029056a49725decedb095627cc2bb85750bf6134c01391eb24ba0adc6c44b7f877a32242fd8d3b005a02fc8bc81af0052006c6ce83d100ee208c9298d8093e715dc2ba86770cf2486c8f58d888bdb17b46ab81af1b36013476d85b30b2616a42d385a50b4611cc5bf8c2d0bf600b476f89f322f2486c75d83c310e617fc6e48077003602cc05f8bbd1b1130b62f68d571db60b2c01285b31bda080467581c296ff21ec5bf85b308e645ea4f9c2b5058236246c682e30d8d17b66cd85930b32084c94a45938ed64d9c6cd85931b1227cc6c685ed1aae32242f58edb0dee1fbe1618cb08bdb164c6c489f31b1a4d9c6cd8c2d0fde0b0415c85fb1db639c43438d31146e17b47488ec908623b52616c5931b1227cc6c693670ed632b47488c2d0bf634c465c8eda9a631dac2e584cb0df64b02656d3670aea15e48f08ebb083e3af2616c5931b1228bc90d89f31b1a009410285b703861f543da8ba1816e125c6e3459789461aa22c9d3671b360134239876f032206343b581b50516164c6c682f503ca079c0f482131aae460c2db82a714fa3aec1e085971db62e8405a802503861f3c3ea87b5195a486c33f8c2c977b29f475d83c100ee2ef2656ceb1091e371a5dec7ed036a21cc14a85f91ca92e8653e8ebb1b36084c6ab8ded0ae615dc2ba85fb1922486c5d08a371d9214345e48d3117892e861228e708b2f36343b586951971164e9b38d9b1d46085495285930b2e355c2f58edb056e366c2f58edb0b66366c33c8e8d0fda22449d045978b26009415984730b2d2dfe1008dec8b2f3af46f685958b6e08046ac92cf0385164e3b7819123063af42cb8a7d1daa108c75d44738ba6176c2ec84730b2632ac9b38595191217ec5d08b7f1b120ad41568edb1ce2055c07784cb07e52dfe2e985db0bb2164c65593670b2a32245d085fb08e627cc6c6914b1bd60ae476d84cb099239c43438f0d1c1617b421893b093e74d9c5bf45958bb617642c98cab08e6174c6cd87ef1742084c94a85eb0b3a3b6c16182c9056e36342ca8d888fdf0acc15f8d890fde36322f5c21326ed164e2ec85d313e6164c0f48207041a17ac5d08bbd23da37b25decc89019e44e42bb876b0aea0024009917d0b3a173424686f509a648c22c9c4730bb2176c2e985931b122ef46cd91ed001232b415b82b31db6072c5d04cad8ba6176c2ec8bbd1b36164c6c48473191217ec5d082ad1c992ef62ed85d90b2636245de8d8d08e615dc2bc924b1b222e8415982b5055a17ec6568edb1ce24ec451b8e0b22e610c47864d918af215dc925805b042244e41fc4bbd88e60a9c1548bbc8b2727cc02d85d90bb6174c2b985770ed615d42bc85931b1a1bec08b914b0dde29b476d86871b22492c1fc84c50da2382a6c8c18d0ed6366c17b91ed00260a7a2c9c4730bb2176c3b785730ed63afc08885931db61bd437482cb141a2e8410886712602367a2c9cebf08e61a1c2c982c51e562e822c9c5db0bb23afc2e985930b2b1dbc0c88d9b1ce20b8c14f829d00260d148c181e68b27176c2ec8a2f243602dc088801f0b2616542e985770af2492c8f6920b1b2200fc009879b0f160a841a28d8100e23c1c7884ebf8bb2176c2e98c890bf632b45d093b11d7e3b6c87682e31b36092c7264ebf99122e849d885db0bb211cc2e982c7048e3afa6c4c5770af236226f5c4730bb232242fd8ba1054e0ae47158deb1ce1452e23982c105862ef279bc21122713c8e10381c29dd33b6c758921a9d1b0b541718e2b016a0a4a663c58d0b2249741e885eb25712ef66448ba096ff366c3f7c215009a2fea239c5db0bb211cc79b8eda88e727cc23985d90bb616342c885d30aee15d43f7921b079647ac6488eb1097e1a147918f0d091a009c059801307a248b48f688230222366c6638e2b0fda3a323f7c9f308e617642ed85d30ae615dc77487ef16fe17ec2658bc109ee2ef25bfc467031a061c067811119560fc46cd8ea305c603348a547ef9dd2172c4f984730bb2176c2e987ef19562dfc5d08c89007a45f410880b7003e07a46cd80e1241646c63ce87b096ff176c2ec8cab13e61634010820703861f543da87a100c600145bf47ef88e617642ed85910ba60fc46cd8ea3042a01345fd82d5227238ac5d080b905261fbc3da8b7f96fe00940704e8d9d1a3a8a8a5c3c50ede06440888cab07e200c46cd81b9042a0134952801b00ee460a774c9f30b1a16447868ee92296132479180b7004e48b41e888231056211c3db847101c613e409c91b0a45339c49258d90a36315cc2ba88b10d6e15928a5cee91e1a119c23984cf019e452a774cf0d13e611cc774914b995a46c49d84ee98b1a16442b980b7004e48b41e88823108e11c427b8bc099eb05642b049f38bb2176c2478cf51db63ac44f9921b09263c3267ac5d90bb6125425384af2436382c93185fa93e7123c2ec85db1d62486c24893811c1511ce2ec85db2296486c23984910926))))) (q (q (q (ReplayFast.packedGroup 6 0x3f548f5823b232e3fac3a480770b9608cc8138653083e461c8164fd5a04207d47ea915504763faa8f5c1b72061372e011804126fa372c0305197836e465c81051ad8056021a8ccc6251665465e554828512864954584837915c1459e01384b70cf246f2566cb3306e62c12554cacd06f20dcc1be8aa924aa2eaa566cbd906ee0dac5669255185545562cd859922a9250e143896d06fa250a8adc25f26590a460208823105620948b887a30f220a428aac25f03c60044119514b84be08c289ec59d0b320b8c5fd8013054541d683a82490476420283ad12b047a41d2892c7630ce118fe13d863e998f00a46634dcf8b6a373a725c2c91c9533562d88cd4819314bc064511f804a465a88ec77924ed096e1b3825a9f87068c9564f3589563a8a6cbd23d1b2d36060d28d809e4716dc7914b7f804a2dfa78bc5b524c93c461ce91ac9cd3176c7344e278b62389a786c09725a93c0609292b49dd30df49594edf834a4aba11bca3523f5076e25d8236820b04140ed4bf583f62fd276ac36926c13b3e0cc92ca9d93066c96448a3877a228a410c789104100e606780388613130c1844dad8aea459a3b9c7731b593afe122823920e932b62518cac9d633d2c0fe820b1ea13a9625683d09d4716fc1e8434b80ee0124026834b1d234af41174e8d8dc64c6a705c5531c153a0636582dc9cbb153c9434e5b80ee395603991829c9b160c990843c9c1711d46f6c12d0a4937ae3b487630d2648ea029c0530325076e0ed82f69bab082410793509b9302d45de4dc78bb6074a6d8cdb105660b2c87d4db19f860ad47d54da79baa07826d1c68b0541367e6cf8431084e44926cfd11f085244726cec56b0ade31ea6cdc19d034227826cbd155150645542798c7a85a30a341684d918c2202042aa841a9b1b36a43394d898c9616b26c2c7630fbd360613d808f08c6456c8f848a98f1222a2698c6210ef21992675c09108b618f421e4cb98ec61d1a65ac19b028532c61838305150532b601282cb2541328e77c8a7d1bad327e16582b71a89217e42f8d7304ce3c1c9c08c9f19463b8c2108efa994735cc9c09173193e3c1c2b9857702fe061c2ba84db19463b742868c710a7e10a429e8ac71e0631dc3a0815e99471dbc2b985770af215f461e84530ce231e264fcf071e163b9c26d876f0ae615dc2bc8efd086e30f422e8671187d32460148c9e98cf4ef41e84c378d0e2f72616c6870d7d2ef6012919903852dfe15f81c295872b0c6a282c51c3d2b0e15982af1a9927ce61a8c6908b227223b9c77310bf099c419c3db07e51dce7838d9d04ce1dac4198da727021bd43b9885f122b4bc49b248339e0e20cc6ce485f89723b3c26d8da2906710846cf47738dd236d22d3c4531615142628485958b2a12b42578eb48b2b125c284848f1d6212b474f45098a12123c2ce92270b8e3a0424b8ee31df6108c78b4509891e4532235c8330fa9101e00f8e5c84cf099c2da8b7f0b5e11ac89e857e84cf11ac2bf8c8b08d615fc6d485090af215dc2ca924b16fe0ef4203848f04ce32ac45188250f2211cc66a8d84880f11ac2bf922b080e165613383f8880f11ac2bf8267080e00f41fe440788d615fc2038edb0b9a099c93783fc880f165490d846b0afe32242518595243615e42bb924b04ce32ac203820d1b0916562bb857510bd101e1e186e9078e27cc34a85790aee492c3b586f508e617cc2bc8c370aea319c48a8267195611cc43d888310e620a420388a31b3a3a045bf457f8aee15e479a446b88d63b6c2ca8267195600842db82470a1215fc7918e5b05960b046c48ac31b1915fe2358edb04ce32ac10385b708e61f443c8917a8a1315dc2bc937288d71654284921b0786099c6558021040e16dc239846b0bf61dcc0e8857f09962dfc451882b104a1e8c3c885f119aa0a1c9ba80608b2b15dc2bc8ded249636122bfc46b04ce32ac10385fb0ee607440df85770af215fc925917307f115fe3b7866d043a36c432e8b1488d715fc1338cab040e169c9d98d8d0a12486c1e180210b6e06fc0d784730ae615dc2ba85790222465c9c98d89058a1a1c2ca924b043a281c5008a09140a13d423585f310f621cc2fc8407177916562ca8d9b1bda0b8c14e834504723722284c2671956008410385770aea0f2c8f58d89185a3b6c7588c91091e14242fd4c2d8aee15d41e591eb1b12099c6558207196a1f4c4438a4104ce32ac10385770aea0f2c8f58d89196a1f4c44382b50cf216dc3b993aa97970e0c3a54bbda2f236725bfc5770af23c023b9c5fb0ae615dc2ba8579091e3a9490d877324962dfc748849919ea3b225bfc5fb091e3a9490d917316fd1dce2fd848f1d4a486c3b98b7f892a3b6a3b9c5fb091e3a9490d85730aea17b46cb849919ea369a2f6c48f121d169e05b80b50bda486c3488d888b2b15dc2bc92288b27081c2db82bf27660014651457f891e12bc24b8ee884cf169c75e85a704ce39c46f68d9b0afe17ac1228d5684cf169c6f686610ede19c46cd857f0b26168c2ba85eb1aae080413385fb192228dc8bc921b1d923aec2868b251796077410a90ed1b1a0a9c6c442678b4e15fc6cd85eb1aae37b402685930b4a1dcc0c880250b2a0acc15f8d891b1a0b8c10a829d068a099a2cac4730b2917b62bb8575016602dc246921a8b4f15dc2bc924b1b3e169c3308d848b4f) (ReplayFast.packedGroup 6 0x7047ea502785020b4e169861b1286409c8428ae7048e08e4044869506aa166c1c2837f16663cec57b8f930e0e4d44159833f1662201c3bb934b914a1caa842d0270d2a0b4c30d89430b363d1c1238239050e421404451618a823b2493a911ca10b0d541c2837f12da3cec4ad87791f261c1c159872b22c20cfa813c2d31286166c8138ae7048e3eb611c8fad05960acc842925321fd3eb67e48f93056a3cec1a28faca04f409c044515b8a823b2441b8146a04f3d1c169861b0b360dfc0ab8f3b048e08e47c982cb21093f5613f898e9e8f0a1c4ab42d38252186a082c2d31faa04124c2cc8d150e13dc63f486f930a0a1c8ad410585a6409c082886f1e8d4c861428287134d3d1e4d787690436097c7a393210df61bbc9a4cc2926670a1414389b0a6434044918c23d1fb546fe0ae839090df084c4d78263805648c4015915504c5041681382d3020a186c01591d9237e21ba5c3cb8704e227924c2d321130a24ac180892c930b0c3418c8984a643266445882ff127d4b3e4b582871661409e16990271fab3f548ec5229928a24a4069896ea2b7456c4588b93061a28ca8add15b06320c0451f515b97e60bfc5434961850e0a044b0502785a6186c8138222935f26bc142828704e625d2586cb0d08a22caa5c4cb8904e2279a3a9c75313c944a603a9228869714044ef42d38b36041416990352252456c1a5832b064a01ac03491eb042a4b3c99083d30b164af498053218b36166432a83b10ee21dbc1f983e3088a021c00a807526654c6e03c8086a59f166c967923104c54b3e79d837f231d30a64f28283185144a608282d3206a47ac4d78653069601ac10a91292316304c043807725914a868ae82f892ff282c58a84fd1655229e4bf828704e60a044aa461b8c36229c142828712b90d2e08282d3206a47ac4bf802b17ca0d2a918c099010d456e964931b00ee0dfc9405035842e469a7e8d2bd150e31b427e8c8c9ea314045984f47a64240d20f1c05903c53d167a281f51ea10b4e082902723d60bec1aa8f471fa208740e6915b064a0cac4c7893d132e27949a587f90fe64a844e483d30ba21a54169850101a6277c8e2894ea2b7409c0828f471fa208748f589af03ae456c19887690dea1ad435c898f127a279c1c889c901ae1894918515ba04e3d1c7e8821d23d626bc329859b1826456a7e8d1eb12fe194c4de82530c36162c4ef84511fa13d1e813859b269208748ad80a7259e097c7a3534984fe47ac30d897f0ca64d2458653518d72282c06b8b14a69309fc138858b165611647e85321847a3fa298dcf3b25914c4604391858132461296acb1504fe27227e8c59b0b5e3d3c817915b1fa208343ecc5db26fa1f642f852cf814e4cb47a3cf53047a3d1a8add15b2591304e60992cb937a11444ef4c138506304c22c8c24a59340c411e8fe495531d8c55452bda57a2a0427d8a6aa57b140427f8c6895b31a7c9db47538ea6324a4bfcad912d209b44bf4ad984e209fc56c52b9927a09c451047f5931e09c45a047c18fea1f025afc501170126be5af89af04de25fa95ac5011279186e30d88a712d14ace495898d255f140445852ad942e14045ae52a3926214044d652a181ae1a8416952778ed21bea1a5c7710ede00ac036834b24cd497600493a8a4a70d1479d52298296020a4a1c033128547ae8f5865f245147ae8f59034a4633e1c0ad9286a4531974817521b89f246ea1f0c78d07c10d1e3b8876f053e0a741a380c30325465e0ad80eea30b01dc131512982f6054c8c78262a2430e0415050758bb617c2813c5cf07f93f560d4808899b7055c0774c2ba43a0182554c5570e8d250e0ab8cdb01d507160ae808882671da437a4105820a04cc12481c5203d186e141827f160907162e78249224210b48944133820a04cc2e6903482670414898861b206a1d8c3a481c504762aa48418285050e04cc92a918e8c371d8c3a4810522622aa414282870502250c92a895c820b166c7ea81050cba092411e861b0b9a402c7ee8077041608cc12f821b204d186e0828fd50ec61d243b486f70cba0ed430d8c2b20ea0c4c1888a86a0eb22c418f8a32985730a45d5831914a5186e3b486f7049219741da910d0c360a0c31289e697b318945ec461b985630a434f8baa820b3f541da859b020a173481090110476082c1d28feb00ee08cc12f821b23d62c12082cfd5076a1da437b81052042404481c823b04160e943758feb160e30a410d825f230904163b18749076a04145548285050e04ce4c38379136504163b486f7076a167c2ce8763226a442c375820b20ea071445882ab058643dc7dc80bf18c20a7c082801b02660d44115861b230b0a141398b60a0eb2cc41428b069fab166c8c28249047a3f547ee80770466194c8c390190846406a7ead1851faa1d8c2e781c5232e08f4124859b243610b483a521b9e7641ba905c21707f946167ea859b230a1734810823b1fd601dc119825f235a08728c2cfd50ec61d248c290210ba208ec01b91f1a2aa3faa8c2d1850ec607148cb51858b3641d410b85cf03d20bec2cd86611552448c8c28f751e76029c83c82551b9541d679d9074a3d719848185197a2aa0d4499f81330115455603b80869fab06dc7ea865d204e07d4124823d1f9e45547ee50278ec646643a482490b964054216901a9fab06dc2cd87632042)) (q (ReplayFast.packedGroup 6 0x4a4c4f440d18b160342320c0d30f7903460688399014a0fdc04186470ec618dc4718933127615c43c08641124a458c8fb81a9125e25048ec8add0e0e0c94452886b10e919063c0819b06ee14fc2c1886510ce20f43df88950c823c340a28cb515ba0ffc49c80db0236250429385511269238e05283f70106191c044925523ee06a41aa91d9064a14044dd899513c615c436587770c4a4d2a470c6cb26dd21ae365892c81a3029404186490c8e25dc2b8892907ee18dc4b7886b2386491c8fd897106560d541cb89810d9623848b191f712e603444c148e181060fdc0528649125221ac923832b130215ec54e896e90d719244be8501146a2602052c2710106029432486470b1621aa457c0d312b921ae22f845516d10296138808307ee1924052886b146a288a435c271010619240528a1107ee07a4055858b143d034638387770d3e189493c40ab8c8e192450c88e111c618dc0d2878101a202ac4f640d1a4aa458c8fb8355142a4a4c51240ab834a02441bb853f1c9a160c433886b0f7e1ea408f80d10155029613883f701060294457858b0c9228d45c148af814a09c40418649115e162c59f48af814a09c404183f70c9216745b5925522c647dc0d4835523b20c9414e8ad306322d245a78b5301f23a043ff8b850c4a1c1c457877726e52dae0528271153b020c3248ad115392d4e5a4828d169d2a7654e858b15312a76069895d0b162e124aec3770eee1a7c3dec6250a9205143e38732814b067413883f7010614043de8a9d014a28d445847bd8c9249548b191f703520d545c5935925262d4a052c19d04e2191c324837701a602944aa8b8b12ba4c5429f80ab24fa0512052c0d3033a191c324863700b602944aa8b8b12ba2dac29f81450f7a20f421e83db09fa0fe41e98b74953b192451a8a9c9717192451a8b8a95bb1e041bc86250d3e14f439940d985f6088a068c043028e034406c878b0f363302569d2550ce64d7c2e285c902b636c251ac76914692b463148672959f18543394a3586561bea4aec6b52751255e0ce895581a6255a1fbc0830c920fdc13eca3512aa09f4136897492ab28d44aa826f12b928d613f828304e22b4a4b2c10905f10fde04183f70ce5256e35a86f492af0dec8ad43f7810619241fb895704fe09b44b7495792ae09c456743f78b32020c32485c707ee18a42e485c50c8e166c3b4895b12ca09fc13686f513012596324896504e204cc4b5496582662b6a4adc95b04fe070413689830d3e40dc0fa8fd692b72b741bc869f011249548b1823115a228d44aa895f12ce256c72e8227082a41fc4b24a3584e228d456b4ad18af62b44493895f12b64b3c228929295a309c40d2845f25262b4256ecadd04e225b21fbd2a503c60fda1a5d3b71655020e1a5808327a718c49e8d1f7011145861bb9160a01f1504764837b201d49e693c872aa62f0a041438926a2c31a7c8b04c018d960e5c31b916323ee3004647828d0e0e1ddc98b8e80a79f49548fb81a906aa1d4a9a5c63722c647dc4ce89e30e0e4dbc34f934a9deb0e5c77a53cd84e60a1c4b753cb864e1bda9dbc27f13bd4ece1438966a59f06840ce89669f0b0a049674b31966213fc58a4db19b6240cc7c282b7200d4ec627b8b1ea7572cc413f89e49fab3f547a34a9b93be09c45c0494f929e09c454d53a98ed20cac37b53a184e60a1c4c0539f84e60a1c4b85393850e09cc4be53738d3e1caa8fec50116550d2e8fe9375010617143b486f523fa020c614939305060d2c27f937313910d2e141834aa72747f46148083272613fc9b98c1aa72730a42808c24a6eb294c141893ca3fb0a148fe5373a6aa18c28fec0830b8a1da437a828712624ccc8fe80830c6213fc9aa9320a6cb0cc410d53558aae1612951c103091547f604185c50ed247f437a9332a3fb0a1c14292a29eef14044984f4f9eee08341008f4ea34b03e4740507d8a4e148409884889eef40bc0ff8f76904314fc8e68820a0c308740eb8f598662088a609c89f258a4c8a4d5c5c707f90d1e06981448107168404142d38bb22162130c4f718b9097e2a18732820b042417b408385a604142ce859b1356304c041802b048a091c11c91a5265a41e4044808722c6055c00a82a10fea41f47c94083837e16742cc8223043a0c940e6808303ce097c1308245048e08e483c8f590762250c1a38f9320c20acc9aa898e98270b4c08289ab0b3e304c03491fd182601a4015859b0b32469432a87710ede022404381a9002a01cc03c91d90326112419283e3021546960158089010e06a48c2821523b1304e0df859904460874192808303ce091c11c8c1281071dc43b780090022014402a808324aa06a48d24f599eba097c7ac507d85664182609c21d04be42043309082935704141228247047226bc32989ab20fa00ac044808700ee304c83c53618ec64d6e1c1874ca0fb26ac4d78653020a08e4123824505a606fc10e825f20f20224609c1c502a642042c48c12935726bc32981050472091c1698285050e26944d5802b010e114c03b908093570a1c4d78653050a269411c8247048a06fc2cd8763043a097c83c808923ba07140a5907d0802149c4d5507f880241fa9aac0a7210147f6015807523fa4a0271dc5dd1c754d460ae8cb8a10b03142454145828a05840a35027832e456a7a3cf4715cd0b4e08282d3204e) (ReplayFast.packedGroup 6 0x47144e586c101ae1a9487f931d1f910cce1998089087208dc3248653189a15c441e8bef11360d2a41ecbd10352476417d80f918011c262ab935e802f003c00b808686670ccc44d877f050e10e432986370112458c41e91c509fe4d7c4c9899b136a14ac2a783970d961c2241ed25506aa47dc3bf89bb132a26344f185710d9618849a547098e1227123e4c77f0d3e1902199c287050210e43248083118222fc9d99213248e0ccc143828109fe13e44b08ad312c51d7e27a8a748b031604124823b20d51606831823d2215144612382391f2510f62a98b62887315ec3248653087210f42888c2927564cdc8ec83b5113606a456589e5150e2fcc07c8355034a30a42b5886f1162034c4aa87b919260e046024511887a10e445d86490ed2140449e828314a647640bc857b09ea4af47868a74887b10e445d8769050e10f499991d902f224fc2bd84fd13963c344e9443d850e0a1421c88bb0ca61d8c31b843d0a0224c4496893323b20ed422b81770352249449583550d961e142b5916112820e044978ef509f624e449a847b0aa2149221ec8d9113622f221cc8bb0af615ac324865301060bec46a8439087a30a499b89e517e62a1c07c88b10a222b2c1bb80d30f72409c6028c9307020ee40bb92230d0e36c2288c3a3279d10f621c8649256a1e0421c88d5117615ec2b586490ca618dc3b481a50a0228fc52f83970d96116404884f5257a29d456e847707b613a421e8e4d01ee060442188410a561f243af91d10a2229ea21cc8d5117615ec32486530ec618dc3b482870f0a16049999337127e26fc4cc92b30342274c27e89cb08ee2b7427483db030205e41dc84390b0614ac8e889db26ba14c44f491f712a110e61aa886510ce201c41e889508720ffc29489db263e4cec4d0838113d1160614382851eee1e1414388d505f622ec32986370ed21404495892d1266115c27d84f5126a24dc23b8add09d20f6c07b818102f20ee41aa886911b605940cd8581087a249441f91f7112a250434f911c91b7160c29591d112724d74298894123ee2492434c7630c6e1da443488650ff620f4740843905160a341ff8693125e14a434a86b322c624e44a093191249235646a864911364d2446a889b0c922364280937491b30a141438f7691ab192445e88d5127a09fc50548d58c92140484048bd8c92420428093169177192404188bb2426235432488bc91ab248c14388dc917b22f428088e8917b0a1c28088bc917722ec46c48c7918e235414188fc918f0a1414388c691b3248414388da917722ec28088e691770a1c28088ba9193232447f828311b12326142828711913f560bd833323b13d1e7a382811fa942067c293aa92c3258496a507f8e821b120ccc19906da0eaa7e9c0d3116119562d285ab0ca93c06041885d8c863f4a384c5711e021c2442e4fd782f213a27e9c6330ce53d5e1b087b89e1b11dc2744ed58d6e1bd2758c6010c590bce0dc81bd05e539d6305932c9b631d8c6d84877879a0fe242ec85d10ed0da676a836902424c0a6d8c7491b3718043174d8987c62b7265ac64f1b112e2e358813296d706b49ac4b6388f637b2554d36915512d760eb810923361a4417c4b5b87960f1c2724b57837a0f2c34885ac91370c9498381d711352d4e145869296771a143614add88ee1392569c4772335082675882091e9507fe0ff92c895a325c41388b5c953b2cec138898692b7028c0c94821834e0db441048e3862222c2470c4eb254613923e3c529030213b20ffc24703fd0fde34e869f145505063e3814084bf238445241ffa10208e481841eb840207ac7ab40a5841a07cc0ff8fd28107097c041864912b6029413788e31301029612f895b0106029447189b084bf256c041864904be0fdc1378ad113050fde12f895b0106029456889b284bf020c32480a512b625741fb8777010619243398615153a067c137831f06e60eac40b889504be25e48e289450b0a15242a5932312f5097e3bb869d04bd2a765128a35a38a0222512c4ff134d256e04183f7014a19241418271142e2cec324895b15a22d8a4adc64912b6238c5b0495b86f21ddc34f8641241e2a52471c1330b8a19ca1fbc0830c920fdc471895b04de25ba4adc0a507ee261c471c3f7014a020c323864912e2256c4c4826f11c5262622889a492b719244b8895d0ed22624137850110ea26044ad8982931306843b48989136614044ad89b093131da41bc877b0c4a14f42c18867112a2b7473a89b10d2a1bd24b8c9ad04de25f24aec92904de24c243ac789033e14f48e6934287ef0294041864907ee0a0c435c271167510ee06a814487ef029404186470c921da41fb828304e2285c5b08b5d16ae10ec4ad8b6288771164048819d0ec618dc1bc877b12ae189429e8a950192160c5ad886510ce04b441e889508761ccc1ff86a50a4e154c5ac43f7814a020c324828304e24ab2068c5551685029604183f7014a034433986150c5228d42c58647268221ac4c48451131921ae323886b24aa06a41aa91d9064a21d43bb895d13761404499495d8ae211444ca86cb2695238e4bb845112f921ae435837710ea1ddc34f86411266114449d4875938211444f1486b929a11444a540d187ee28d406888b10b160344052892b0a022632068c3f7146a0294068858b127e366c4f0808924aa458c8fb83551342))) (q (q (ReplayFast.packedGroup 6 0x19dc3554921a1ae090482a48ff804e12dc8de48698d2221a2474c5bb0b79239e47488e691fb3ff482c824121cd23e6211842d217523de82982411fe523a67ec905b047e3ffa473d051216a09047f848cf9962233c18f8a3c91bb1dc43b7908491b71e1c1d748d9984213e452846658f0e199246ac1111f610a6662f84f714d907260e4923d053229a2468c0cb09a505060a0872e919f32c45f848c588ba4ca243cc5c51859204629e85828fff23147404395872a1b2c180828d10f21ffc40888c99d0205a60b48340918f011c0ea47558a8e1d52462ce370ff1230e88b84c91f6923061b08363156922fe3db8884828f034c0a348bd84460ba410e48bb88aa3132457ccbd183609dc5b9489ba2221ba488943338ee21dbc199925f03cd20863c4882090df0f8c74648698196122a432c86510d226c418c893090d30c44189893e90cb22c44c3831f12551d7e555875e90bb1da46c48cb4908721045c184f716f5210628084f916f1030606084cc8f8f1d8c3b487c6907f171431547c9842e084c17b47b985ea085417c475f8f060eaa320d0fb055a40ca2abd01b21ea0ad48964279930a09e43af8a8084f3140427c8c78833309e49eb81990ebe1ee213cc55703321ee427a8a4f04f228720ccc50109f206622abc6410f9213dc2ab483d8bbe0fba407c687053d0cce02a83328ac3134c2b047c9950e295413c8a228f732a045288279143d0db65ad934c86af0d5c1b6836f1561155e5bd8279184506662ab8b78828f0db40cc8aab028d0cce3b887630ede0cca384c609083119066468c2704f22e0a2abcc7904f230821dcc687240d0e6603a807303250d2e22f845112bd0cce91281e6853313d4532425f8c8618ca11bc31915c102ae75f901b04763f9204bc237012e046c9e880ab012e09c41398f01127902ae11b80970236020c511892904fe0a1c4fb8a210156287c8fd924723860d5417d8a13142221748fb838113da28540cb87090696286a055c929023609fc1438a211422191c50c84590155046e4ae82710506285a04bc23704be046c14c80971e022e1a14ccf01135d046e11b93d102ea0a6408d8283066614045684333827a156c54a413d8272022208dc299046e4f440ba89af010625d408d850112e1046e18f819f0f06230c462923b12de0dac1d5881d0f8a046c2ad89448237034c1a3813d0a5614dc2a2811b12f647444bc4299846e4f440ba827104de14044d69355144905d60ba898105062d820bac27104de26c204bc58b0f92191c32182990aae09c411b8501137615c404b898d23ee09c44a6819504da259c1cc831901a60ddc1dc83810666267411381210c820c944ca80f9051a05d4407833c8c83250c7c743b9a3ee25341bb80d307321d8c1da83b9064a05dc4ca864106662674113828d1f224c7482f4641932a03e418c819506a2488c11980810516470429491a513ae1ff4091817485331f242ab850104e209b44b38647137615c404188d1119e48ec4f187770c6e263418c83790d3e0a644ca86cb0c824d2c8b18247133a0a349b787f1059d19064c6869f06f21ddc320894c85330c9414c87b88f93140412f823715351ee68ec83b503520e3a14cc769064a0a648ec817905e9155e2ab825f046e14045c08b3f0c86191c18c8b690ae21ee45a480f912fa47dc54c8b3f01a61d8c7ab8b4f07020ee40bb932d06a11ee611b850104be2e043238557167e020c32286430ed225f45b4857123ee2a640698377063209fc56b832523b20ed40bc838105ea2d3c5ab87b901f6466c5bc47c19ef608f47c3455784be08dc04187630c6e155c3e087c916be191c28088f711f22e1454c8b69169248ec3bb916324aa15c4365843d169e2cfc1aa8ef516f91f262808b85115e2cfa3e0c08316be140447b88f9247613e45698b788aaf08dc2ab425f846e097a2acc7fd0f8a04f22abc4ff087314045b843338c1608c212fc28704e6195c4d793a10a024e4c12f84ff26be155c4bc425f84e60a1c32b89af0a024e4c9e691fb06aa260c27f935f12f215643e48944846f192411b825f26ea097c11b8285050e24c212fc3330c92097c11b8c2908720a0c27f8a35139110e61998a350c92097c11b8c2909fe306a199c25f046e10e43248c250506277a12fc25f050e0a1411b84390c92020c46488c7135a0ccc6cd8aa884bf097c1438285046e10e44d691c5066708dc1428287144a4cca12fc0830c923ac41438285046e1da4999861b1192231c4d98949242618841be898707220c6488584f906622d744d4423788721924199808904be08dc3a9d1c5150108de12f8089066610e411b91c51505097e041808924aa480c32491f71d620ccc21c864d0d82097c5438a8114662a2456c883d0c4a1d4a12fc08923ee495436080832406192475883330872193411b8a8311622a2c536883d0c421a943a94237850202248fb925506aa458c19984390ca618dc11b825e8ea73eb481c425f8efe2974504919f150a291c2b8889b0c421c1c51e825f0e550d2e09086a101b60b443e0813c866710e432483330696323411b864908720ccc1a58c8d248e47ec0d6865318a615c456582fb06aa0e8c4f2908111362fcc458875301f2034c1c08f5718090d2e21c83330696022241ec15b26bd0d2e45880830c9247dc7589163050e27847c289e91342226c3108999051a) (ReplayFast.packedGroup 6 0x35ac6ad807923a64e9404285531aca153c24a8c6888cb15c42b580a7041a119442285f69853171c2e785af1aee383c33082010dd230142fb8c2590ae2202602cc01094e12542578f271e2a24bc6974c018ade15ac6bd4b7f8ade15ac4298d7a948b17645ae86e90f1a29125bdc48f097211b478a4b638b72173c6b885c71e66091c70445b98b3621fc5bd8b7f18023ab42118e95274a3a745b18847112216e2600cc01038a39aa600c5c91aa209146f34bf3840a33822dcc59b274a3a742dc8088976718d42734b8d8ade15ac3748503091e12bc24a8d0b171a3a725bfcb7b1d4e2dec750887f085e3ab42e48d510b5e15bc2b586e9094e140c42b88811bce198410085f696f721fc5bd8b7f176610ac5f74bf1908e11b25f7c42d1e4d2ece2d785c9085635ac0148bb18ade15ac25586e917620f425c2c2cb12292dfe5c2887f0b5e2ecc5bf8023004e10b420f8bf10b9234bc6718bef1de12fc66528ced1ab62fbe0ac928c97672e142cd8bb30b9235949d2841f1ab52ece295859b085a107c5be4bb19e26140a5c2cb7b10fe06fc2e8841f0b5e00a45bf859b176218c432b808902b22e141658029096e0f446638cde9763107c2d7802916fe16745d88ee1011234242aa855d09152ec62cd93a523a636b40444b859a2a4e9468e4b81814e383a5bdcb7b10fd12f625e920496ff127c5c04b7b895616bc215841f16f62dfc5c0c3d124f611b25bfc59b1e423bac9d28f0e96fb3c9c77893a51e2911b62b6856f0cee11b25bdc0291ae217242168f328b7305640ae8d0b0b7239aa5b1c6770ada15bc5b14b799c4647946ca4b6980f2006a5b1c49508d92d3e03b801a967f197c6f3487f90fe34d42b6856f167e3acc013842b085a107c7968f3f1dee18149d28f1b016e12842378793104e0f442e18da91af92cfe5b18ce710fe34d459f8f1b0a0b15bc2b58111092e14145a78b49908e214a59fcb3f0b36171c79f842f08463cb49d28ef6967f3ce41e28b49006e49bc25c8f2d085e108479f8ef70c0a4eb48ee807908fa11d459f4b639e720f1443f8d3500622da49378b631e3612e4796842f08423cfc77b80790c0a4eb48ee847d08ea2d2459fc56f0ad602149438c79122e2cfa5b4cf3910fe34d42cd85c71e7e10bc2118f2d1dee4e9478d8b6387e23b6424b8b5d11722d3a5b0c85710612d7e03980790fbd2d762b8856f274d2d5e1028b7e969f15b42b780b708dd2d263308e14967f2f6c00d487f967e21fc77b4b3f96923acc211842116ad21fe5a48eb300760f142b7856b00f22d3c59f8f2d085e3cfc71c8d5f07c60f9c04580e7238a21fa59fcb491d6600ec59f4b579e7e4be47964b4f96923acc01d83c50ade15ac03c8b4f02b20524796842f1e7e171c71c93ad0c0a357c07384c11b5a14948e2862b0ec22f6c272887f922e006a422c84510fd2d3e5a48eb30076022a5a4c42b083e3cb477b8033167f0564945467f8cfe0a4a58dc7850b052c3635786b519692a6e1cf86d90ee90a0e1418a9a95c302046a14add8dae1bda568c0830ce12b2e8a781e6956b1a2c67b4ab18dbe13aa04cc64923220264132468d8d160a72344c68d0d121dd204cc09904692aa634186810ee9050e0cb837d02850d4e38883529537068c54cc37322bd11a62bb85750af22ecc5da846917612a5636a86d30b592a2e3ac872a950b493c36986af0ded274e37189d294f71b5c37a4a758dae0f8c8d78189089929a61f183fa94bf1c3c38587610dea1adc35a88e107d20232523c3e32669289635786f480cf1b5c275406580ce00040324a218b7e218c33c91a29433439425290c48bc7178c3ba4a17842e44e250ac1a30cc927b60d1915e93d31a1424249a7934e0a0c4f449a793da269a509ca1306d60d645cd4a13a1e62e924f6c285139127a69908c1a896312c485f90e5096e3e824f2c45b2551278685f90db09423e823ffc36f0efa3b449a1416382c605843ff4169903220543fd880702d20b724efc55d0e9d276e3b1866c93a70424746919b03c64a824e5c7610de91e1e8a890ac81cb217c04940df8f0e4a9c1d4400381ca000c06f49c5803e3a924d9c5c1195916e62dc8e4a84b709cc12d492f82b224ba474c61511d126c636d8f0c93530c348d249a18db62b724cec60b2295266e0118f34922b008479145e7a702245221ec7130879034638780d0820b1b8c08241e38bce078a4cac383264d264e0be9146930f02dc71f49858dda1bbc8744299853231aa4bec42b084242ea499c933095612b47d3497b8c121052356c6e90d5925d65968b1b09f2282245ac8b5248612b42498fc684c3098463449718ec61da427681810a491ab62df8027096e496c356496f8b9245f22d3cb0d096711742d344b189663e9c2588f9a896712d425990c484c30984535892589de29d2130c4fd04c1236646c8c26814b0294492496392c6283427a8a0492c714049d8495f89ee2c724aec4f31635223e7b482071ffd199694d888f0cc9255624b84a92285254625784a7092a3f120f5c5c71b35029605281eb1e8923c62df903691db13dc61f48df91be23b427b88f0929302dc250922c928b176c4a0c1f110b124e60fd8dca8d5719e43554933a18a12bc7cd492f806612f49344925925e3d9c4928f48925f24bc9398fcc925f081c0f79044925b3d9c1028f48924b081c0f88f549247)) (q (ReplayFast.packedGroup 6 0x16b2482c1810312361429443af83061104294413f8ae215b42b7856b027e0ebc6388c4516ae1a8627384e503121da422643af875e1a840b9c56f0ada05cc63b475fa3161b5c7eb46a1827e1a84274817923151a8609f918b02f2139c2c2852b241e1b5c1d7858b07c615c42b6816d02ce1d5c6078abb1372296c6248c4b063e0dd41d5d36b15560eaa1d7c13f26aa156c8c58179075e29d427486d707c615c42b68a68875f00742b6856f18b22b1c53880d501de34a209fc56d0ade1a8409f83af18ee4d542ad8ce5090d0ebe350813f02e7162c2b7856d183e1d6c3ab8585241e14ac4e78ac706ea05cc3df87c5102e22b4767872f051218543398c7282e705b49b5413f8d4221fc2b8856d0ebe0f8c4c98c31027e312c3528bb4827f15b42b880850d4229143af83e3132630c4482858b181e137c1e5856902da059c0b987570ab6023455d8585231614ac4dc817d0eea296c2308c47027e19243e187bf16ce1ea440b82770152045c1d749938d421d7c1f185710ada264c9aa8c4a932715c404286a1148a1d7c1f1856d238a2aec2c58c0f06ea462c4dc817b08ee241426f83cb02da1d5c2308549188e2cdc91d827713264a0c5b3475f94ea1d7c2c484b907e51d7e8e2858b0ae215b40b6816702f205ec27580670ed216149aa844d0a56312c6078c4914b62aec4dc8375063e1d7c9b54a758ae215b48c5817902f613ac0338769089a29a66188c4909fe296a522d18b0ae215b42b7817902f648dc61d83e50c9e113242ec4ab1d4d1a862b5856d123a15c4622856f18e20f2c0428b570d42318c42e8447089a01f44eb841b08c218143358c828d4315ac2b6887f0d42320c23089d68d4315c42b6856b188a15bc638864714ea32143508bc8912f111c2248769031213b242dc44708921d8c97d45238a42148c3b193088fcb04dc3f241bd8ae215bc0de48459d2a10ac77247c7883e108475047179dd6107c753471388463ab2348c42b093e107c25b8ee51a2a24bc77044bd8f8e111a1ffc7130e2e16b21ecc6470fbd06f66178c410d3a310a05ec769087e13b200ec87f003a10b432d85b3010a02f421181bd085e0ffc5228e8f1d7212e41ec803107f50ffe2d98a451d8d06f605e887f003a10b434884bd07fe06f225ec4a716f902f643f801d085a02f434884bd085e06f2348c56f0ad63a74374849516c6140a25ec0bd07ff021443f83ff08cb12bc24a92511a390ffe43f86e9003a196c2d980851802214c42b8855108e2204449846d0bde17dc2c881e924a21aa468e82cb227235920decf09092a29a205ec01d0cb6108c43f86e9085a16cc042842f017a3a547508517274a16ac5c684bd10ae342c44088450bee35440f491e2817b0074217887f0dd2196c2d98085006e49bc1f884b9112e1194701401d87fe0074978887f010a123c05e852b24a212e45be8c0107e2225c6d4885a817b21fc24780bd010a0fc45b08031078a300442988550f1a2dec4498b5d098234445208e29037a032c3488b7f176211d49d684211d712dfe65a8447089a01e45bcc09f003502f624783c5010a21fc6008853170213445bd803b170a2de45d983e707c60f945bf85ad0e26474429080bd00fe006a5d9cbb123ba14842918761030213a25c0c085078a00dc1fd8b81170a11f423d847517620f9c65a8b5f00352ec62b8856f0ad6161461e4b858b0a2d5a5c0c5710ada2dfc1f1847512092dfe2b7856b0b0a245a5becb7f16f71e344238b5d08da3b025b0cec716ba2d846004b798c0618142904a6994d23c225b1cb4908d9216e247885310b6211c3eb846d16c612e46918b851ad52d8e68e8b851ac9225e2478cd7180212e44298bf119a120e62578d2280cb18142d6401d912e3c9c1ff887f0ade15ac37484a70a06214c3c68b5d1da600741f88ce2803b21fc2b7856b112e3c9c25386e90a060ffc429884708da3c54042885b0fae1e345ae8ed3003a130469787a302222e146bb93c31702019200ed26f24560fc400e803b1aee338c41c8d2e912f0ffc042887f0ade15ac9288d2f0dd212bc281885310b61e3442387d716ba2dec769926f24560fc400e8d7719c620e610382cb11190ffe41c889710fe0ffc24f846d1092215460243ff87fe107c77843ff88560ffc78a85b31e4e2df428b85ab097a34bc0138bb094d311b442488551801225e43f8085083e225c2d98bb10052009c6ad92d31a29225e3028a690c5d2136426889694d346a48ee48399d5a021497988390c5e18cc04491a90ae215b42b591dd01a2311241cc5710ada17e430186050c0e3a546e18071081620e44178b5d1d1e02245ab8e9501a229a25abc5710ada15bc2b58c7107c63112534c5710ad6108475081c51cd64cfc53483e318a20d9c5fc4a698ade15ac5fe836718f921162d984af004a0b2c600885310b621543c687d711262d745ab81c314823a3c72381e903e22de22dcc5a30c5d02162dc85c70ce602122cfc5710ade15ac8ca8c3c810b2d8c43f86e90b7230a432d85990ae215bc2b5859f010a31e45348c4c810b00dc1fd88450266462c0bd81ab0dea021492e86d700f23682422c5710ade314c5348c7e8b3f21fc2cd85b90b9e2d8c61485c7108a196c2d0859f085e108c6f88e0323a601e401b93a51766153c9464bb38ade15ac63c83f11765211633982470cb600dc2b5842f0846) (q (ReplayFast.packedGroup 6 0x1c742b7851d0ad6003c00e8d9d178e035c2768ac90ada31c424784990d8a1a0c34285a11bda191c7588c790c3e34bc0ad8e84893300742b7856b0b9617142cf8c790b523ab46978e8515be056c78a84991e4d16a632f865b1c1116862b486830d0a2aa46f68c9702b63262276c56f0ad62f1c2b7856b09da30841cd80d50272123c34a875b02da059c3ab80ef0a4231f42a3c37b081d14862b7856b122e24642b68c710ad21c3c5868a9b0eea2fb437982ff1a0513b606a81390ade15ac48b89190ada31c4247875b0ad205b40b38757074613b463e870f161a2f1c0778311192e340c37987748a3b003c2b681670eae15bc8c5858b0b0a483c0bd817d0a5614745388c1f158e2f140a3c311028d1476295800f003a1a543ad816d0eae15bc2a6851d0a4227bc527893706ea4bf49b54521801e007434a875b02da059c3ab856f09da2acc3ff8aa48a3b00742b4856f123627542308c810c8e473c55487df07ca019433544ed8d2a103c1bd8375174d11161ba840e801f003c0bd8189088a13b48c5856d0ad63214282c6d7235d13b60078189091e007437383e309be4b348d7447f87e64e3c1fd447b8b8a19aa222c00f088a11b423d83af088e145c36f86d7031e15a400e8aa908fd137e2e583f288ff123c00e847d0b421b0a23ec3c9003a10fc4c9447b888a003c23686a1075f1d8426f83ae88db063c0c485690eea0f8c276851d088d111600781890ed21114275443f80ca172c1f6c3ed087d11964b38461165510fe5f78ea0881f151c97e875487db10ac2178eac87bb193c1f6844c801f007400783ab07ba1a141f3c3e30d410f763b4848f07c62382032c3c90b8a0192007c00f07570f8c22641bd9d5a124c2528f150a2e3c9a007c01d001e172c09f843f07e501fe2168b3e801f007403f86850ed22d6c325864f001e16b209fc01d0b8a172c042c3e71de2107c756407f8ed21a84274843f1209003e247800f24de2f5a00ec87f010a04fc03f801d231605ec0de83ab07ba4a721d5c1bd00fe462c0be817b02f204fc2c2854b003a02142b483ab119a232c0a0840f0ed232d423f84e8881f0ffc3ba87df0db610342d643ab837a01fc8c5817b027e16142a5854d0a56483c00e858b08c2119423683ab081e31ba236c40f18351196562840f87c6473a1d5c75b02da1d5c1ba936b166e1f14456872f0c2a465452388ae837b01fc09f85850a961534295920f0b161d6c2b8816d0eae06f46058c39156e26d41ba846126d630d43e288ad159e1cba0dec07f231605e409f85850a9a14ac907801d0b1621fc2b8840f1d1a019c0de83ab18ae13fc53143ab8ae205b40b387570d3a30545608a6117d20dd418283aa881f103c43f8085027e01fc2c28465231605f40bc81770a9a00742b88569078e11ec91b847d07fe14a423f84df08d911f6485869d121911ee53d801c88db48ec3ba440f80fe04fc2c2854d003a21fc2b88a7b037a118420744658a2e119452d440f98aa1a7462943e7884610b474a41bd93821a744df41418b4a16a41f68992803b01fc2c5813f10fe1d6c2b8816d02ce1d5c2b78585241e14ac2a6854b003a30bc0de8c0d188626dc55c8a5908c20dd406a8c3f0282185470c401d80fe04fc2c2854b0ade00744e184612352317200ec07f231605ec09f85850a9a0074042887f07ce296c3ef864b0c8e18ac34887131d290f9e928883887bb148452d4369985e152c2c2407f803a21fc1ee885d07ba01fc09f808510fe15bc2b5846d08f60f1c1f183e707ca245c62d83ff099a134c1d7852b0aa2154c0678c7d15920da4206840f0b5a11f43498a950a0a31ea23ec56b0ade245c05f801b005a0ff21b4c56f0ad6245c0b387e50fbe2ff43b48cb516a60da223dc3dd07e511b61ee807f027e02142b4856f0ad60f2c38b83f508da245c62d847d08f632d4223844d081e147c28b817b031e4bbc26b471787960f7403f813f003a02142b7856b07c60f9448b8c5b08f616b4206871687bb01fc09f80850ade15ac1e289b907ba20bc1f183e7122e316c23e847b07aa006c65a840f01361f7a417c3c50ade15ac236891718b611f423d83d5097232d442d844d081e2de2236c47f08ea244c4c943dd80fe021400e813f137221fc1ee846c8a0b1a7c5e3446d878a15bc2b583fb19ba3c3c28283e307ce0f94694891718b60ffc263803b0a4614942078b5687bb15c42b7856b07e24cd47668f0f08da2124417885507ba46ec28185d31b561bb495282151cbd26e643f8085003a29d241cc4af1a511486247926f0076129c41c8517095e125468e407f8ae215ac042801d027e15bc61e8907121226e4534807f0a4230cc43f8a75894e12bc79092511a51148623a83d513420fa41ff8cdd1e1e148428284c71a5101fe53489b90ae215ac48489070ade30f409f801d010a29d4619847507aa26841f583e907fe337478785051a524944292807f16af04c400d4a7594d226e42b8856b1212241c2b78c3d027e0074042887f07f612541f583e91e1e120423f85170b5a104c00d803b094e20e2534c9b907f9296e25584a7092a3a8428b8e9c948b002c9d749b9827e007404289b91d4e1c5c21686171e65273e27f8c4e937315c42b58909120e15bc61e83f1006249bc4d0c47513424d1427387610dbe060431a85ad082614a24c9ccb5088e113420681891562) (ReplayFast.packedGroup 6 0x3c00e86950eb615c42b6816d02ce1d5c05e8c0f01aa021462580db23150216007801d0e7e478404240db83562aec2958375028103562c2807e817b04fc03f8e5d001e15c42b780bd231605e406a92371571035691b807f01ea162c007801d0d2a1d6c2b8816d02ce1d5c2b78c0d188629642228368817b01fc72e80f50b16003c00e875b0ae205b40b387570ade0354341868501b6303455c80ed0a9602f2076cc43185e1a5407640db803a1a0434286830b56003c274818123ba14a206ac07f01ea162c007801d0d2a1d6c2b8816d02ce1d5c2b7918b0356035406d8903121a23ac47288fb08ea111448040db8ade1d5c0b3816d0ae21d6c00e800f00fe03541e5918b02ee03d41ff85ad01b6152c0b983ec81eb15342c240db8ade1d5c0b3816d0ae21d6c00e800f00fe03548c5817d0b161a542b486bd0b0a145c06d80850c021dd436b8c2f181a310c076c44514b1036e03f81ab02fa003c2b885690ade2ae44a586d708c21dd43218abe81ab462c0d581770b161a5406a85850a961af43af8c2f181a310c52c8445157103562a680f480ff04fc00785710ada15ac6228909120e15bc61e83ab07d20ffc0968abd003a01fc36b80d508ea1ac493f8bb70302297406985290a4a019426484ec81ab15bc2b58571001e30f403f86d7025a2af400e86950eb605b40b38757186603545128c51176e151c52e40d58ae215ac0078c330ade30f403f86d707560fa40968abd027e2424483801d0d2a1d6c2b4816d02ce1d5c2d68a5d01aa03bc64b8d2901b631448f788a10c02313432d8d2e81b70df4207407f8ade15ac2b8800f187a04fc00e813100fe060436186850d0213a203fc13f001e15c42b6856b188a2424483856f187a0eac1f483ff01b614a403f800b02620074973841881b70074098813f167501fe2b8856b001e04c4619813f0ada311448489070ade30f41d583e907fe0fac0968abd003a01fc34284810b5a006c209852714ba03b41c580da80ff007400785710ada15ac622856f187a241c484813f07560fa41ff813124de30cc09685250a52159c39f80790ae215ac007856d188a1c24335807f189904c609f800f0ae215b42b58c451212241c2b78c3d07560fa41ff83eb003a11d409884c507aa14941e4c13516ad04c62b7856b0ae2003c61e856d188a0eac1f58909120e0ff41e48135026200ac00d43c98ade15ac2b8800f187a15b462283c9136211d409f8909120e0eac1f483ff003a14942a886be879315ac2b8800f0ade30f42b68c4508ea04fc484890707560fa41ff83eb003a060408185250a5213141fe83af80562da21d5c00f027e0fcc2b8856b0ada31142b78c3d120e24241d78c3314ba0eac4e743af87aa26821d5c56b0ae215bc61e856d188a1b5c9a2847e837b1b5c37d412d825a16940de412d825a15c42b5800f0ada311409f8909120e00741ff85ad0d0a4774693412d8ad6003c2b8856d188a04b42aa8553027e00741b0c5ab0d8906f62b8856b001e00742b68c45025a155409f85530d8904b6096813f0ae215ac0078909120e15bc61e856d188a00dc9378e0b13420fa41ff418fa47619c2096c01d001e15c42b6856b188a1474096813f0ae215ac0078909120e15b4622801d07da1f1c0b985a323ba21120b9c3ff00ca149a09fc13f0b36003c8ee4141a60a1cb205ec52502ee1622007c01d037a003c34280bd07c6225a007c1bd003a003c2e58bd6817b0eac05e83610379003e0de83ab031e05cc00785690ad60504489847507cd063e1e583c9078e12f20a0ccb50282264c1ff85ad081a1f7c0c783af0ee90eae05e81bd02e6003c00e856d0ad6126463140bd837a0f8c0de801d017a1a1435040bd8ada05cc2b580bd123e24740de800f18c60f7465a844d03120eac00e86a1156212fc03283ec87bb137c00e43ab82e615ac2b680bd123a247c0de801d027e0eac44b84470d0a32d21d5c3e3037902f60de80bd07c6216a05ec1bd02e6003c00e85690ad602f40c1818f08861104554846d0ec21b7c2928475122611f205ec1bd017a1d8c1d540bd837a0f741e48173001e00742b4856b017a0f8c226897108ea147c489843f08f502f634285250302061405e8aa88a430c9c90b447b87fe16b42068526837b46a40b9856f0ad631e423089d082e7161425d81bd0a964d540b941bd8976003c2b781bd18ba11844e141bd803a191c2b7800f097624442b4847b037a2aa223dc64708f6462c0bd919508fe1f7c1f280648977462c0bc817b0cd1126625d83e686c3145c1f340db81aa13b2007c499001e036c1b0856d0ade13fc2c2854d14e106f60be918a80ff01fc0de451d8d061a146f640db81b60d8624c86e7091e1b0400e40db8ade15ac007856d18e2007424c86e7091e14741b0855515921cfc5e380db01de13b600e8d2f085a4e0468543618ada15ac2b78c710e1e245c48c848f0ad21d3427685c5081a148456485451cf6148c9b18bfd06c22f1a291c48f16751486387874d0b8a04b46d6868515be16b465a815f02f605f42f1844c8a3b15b42b5856f18e21c3c00e87430e8213b41f685cb24e113b683e86850a45126628e800f0ade15ac539800f0a3a36742b6856b0ade31c400e84ed15922f1c06b849918fa36b456f8c970a4112662b7851d0ad6003c00e8d9d178e13b4564849906aa0dbc92a8c208933)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41521a9c353070d0a0e3be82828f8f044488f47ad8ef2188439547518c9a09aa399c6d906591cc639987510e611e3e1bf87188f171adc4e54777869e0d34307932c8ebf0f14922475d892e3fe23adc5db0b6e07c42f947578b8616d47fe4717804e1c5a3aacbc108c6262a397c24d1f411cb60f8911e8e2f3c641e847138e2625f4866841f217d1c4e86590d3084a42f231fc1a508c618fa384c7630e951bc61bf92168357438c0d590cc8d971d843a54537824614dc1b88b368d8b367c8939123084a44ba35ec5b51e2e17648fa46b18aba13521a3c377068d1a868278fef0482428a34ec315064222c2348d1491f7e125c89b449189223ef2341cb4908e11a06382877d0e5917768b885dc8cff1bf445840fd8db203f233ed1ab07a117762ee88c6878f1d843a443c5878a0f1c1f942df83823ffa16dc2df05b519a617581e48ccf06a49ac438583520e141d94181830205e40af4327864e1b6417a81790775197e2cc85a5248919668899033057244b2315cfb920420b2c89a45a98b520b1c16d45a98b523e241588f7e8b530abc16490088b431cf4667459fa56215922b8c53d0a762c622b5c31105fe2ba22b4c6010c061dd22b3c39912b5154e34286c48aa3484c2d686072305147e27d851e8a971cd439d84d68a8f09e4140847c8a733b543184529a4da18c2291ca09165a13fc589451f9406140458b451b88ba118422989ba89bb056494344818b361372065c0cb233511ee23d8481060a0bfc5d5451789fa31e228ac2bf09db12b411444df8d0a122a1d5c09b075512f635786b50b5912665e8845f131d120e72d9280890328cc17e8a5288fb258c4ba447b972628fc1888be288db06ec02783c700562d3a222c21726ed1106041916e887f49dc04b441987de168c20e4417826619c2209c4c9232d01ee303807a882307a4207c04f24d5103622a8c1087ef396c04343ed88aa2c2a1f3c3c707d2040c27484830b59019e0338a4c87bb1da433843cb892e261a03dd347046201ec13443ab88221f7a114c5c304510e568e0908e8717191c41e4369a1b212ac85e4003a4c2000a1b1c6e312c90d8684982b31f4d0d5e2ed8e64868b48742f943438c1a146c20d434195c2047420b40f584aa03d216fc2b5058e0b2c7d442db85b60acc16290f885b73eec1568fae85a3166c1b042cf953e0d5c4608aae84db0e741cd8d3884b3145c18442578aee4b5a128c5c50c5d059626280b18b9649ba056c0ad02ca02c2126c4a9094e3e9a04ac0951502114c52e409588a20252113c77d024614e459b41d3812227920e1c583175a14520d5c42722ed05ce048866680cf019c0444171856e40020b7c62504a1027604b867080cf06a40b88a6d26b2280c0b991f714de05c453681a926b2280c8ec82fb077628ec8b18a4324aa0d54515828d02de286c38381c1073606ac112811d14ae019c1a0931f02d605845338575126a070c53586492306099404e81e5156a16648f18fec83871de4310863d08c21eb2033d1f714de05c453681a926b2280c92a8355145606ac11281c1101a1f8c0338a6b0c420942033c17114da28ac8b18a4303520eec51d828d23b20bec40587fb261e29948fb8a6f26b2280c92a835502de286c324918304ca06248b28066835747dc537817114da06a49ac8a03077628ec8b18a4324aa0d54515828d0e0e070419f880d0fc61894126416f8e0e09b40e7822702de0cfc3ae880d0fd609620b8d1f714de28ac0b88a3b010a458c5214171a3e647dc5378a2b07ee1b9c3608325140607040b8817384fe24d20b8c1b7200102161b1808482df0d9c383822702e205ac0b7834326ae0b7a0b8c367044e1c1c12b87e90fce1fec404932505bd05b619381698db21bea05cc0b90cfd059e2da88f082c7188c3128c6e8283188c3128c92827f3a340f1810481fb0ca437d40f58f1e074a06fcd8f01be3aac6f2823d1b81037e6f28bbb1b8208e46d48d4e81b7067c0d1893a80c3018466c80df1ada1dbc0c8817f1c0a19c406d80f51e523bf406f8d6d23c6166c8bc84231dcd03d6702876f0ce2037c6b6806119b200bc0c8817f12de036e109821704d247644d7406181be35b4644801f01ea036c04984731dfa1dbc2ba85791c0a19c4330820d014e26f446988d700c227643cd87a30f1622142048cd501fa3b9a098d1b100c503f673f8f2881eb15dc2bc80410086374a076c4db272d037e07e80ed01be171470282450cfa39f206fc0df01db374411c8e0481bf3cbc09882cb01b603d406f8077028238d407687ed052a0ce409f40ed859600942e087cf01da070a0a0c077068a04fe9a380fc826303d4692812d80ee00cc69640fd9e52091c70240f59cfa091470240db816e02d406d40ed8126080470240df8cf219dc06dce35145e3c2a06ac45d163502f63be82850c422a2c06f408586020a3438387770d3e02143f888a5059e1cac05e880b04820cfa05ec69f0e0e1ddc1468301010a229439586150e5a14ac365889d0de216c43f882d1059e00940b480bd113e0b5437387fb05b626a474081f10bb605c407e83950c6e196406d80d501da19b454040ed839a06fc9af936481ab03549af89fe81b712a42a080dd117e17c206ac66d165502f6180828d02c502163fb8807119101fe35c86b10b5900761d086510ee9003e00e800f27020352007c07f0b16) (ReplayFast.packedGroup 6 0x480c2d785c90b9e21cc75a865d0fb209542138ca292e324ec49b84f5127d1f260da80610e860ece2b9857502ba1592101c28b04060ecc2fd440780124c2a1d9c3b3056a06d4030815b0f9228dc20347c9836a01842b985752731101e70b876b0dea024c3b785730aee3d04336865d04f10ece0da8061146e1dac37a803901261dbc2b985771a823584338866104f1080e0fb8971191235320fbcd07036a018426485730aea33d20bfc17f012600e464482c3138603943b98509031a1dac6458eb51e2e20ac3d181f7245e1f248d341f785f626e42038ce882ff06d403081f72782264c17d818d0aee1dac2bc817f04060ecc4c782b9137a28dc73b82f709b6492c738498f836a01840fb93c102fe264c10183b3057e15dc2bc89cf2496347c26d8d12840707e4049417f93260c3c18a82fb0aee05fc8ec8a4e83ef27044c781f7005a0bec4c98315061e0c5c3b586f904064e8a1d9cd6709b615fa101c1b500c205fc0ad83b314a907de4c98203194e07dc2bf81b500c227049318d67062e0c5417d85770ed61be49e342038582080c674499393a227040da8061132635fc15e8d4d02b6270c2bf92631ace263c17d85770ed61be426d86ed13aa329c08b8a76932727444e0898f036a01844e182fb0ed60b0415c8edb1d16056c37c8993091e131c75a85c300520f4441587a31a4233a44eac02d2745264e2b9857700ad263e4c789931c8127464e180e4939f33cc15f8d3a93870bec3b5818d039a0bdc0bf86fb1e6127064e08d7f058633ba4e0c2bf058234da079c4c701e526fe0198159274526f617d81b500c243b451b8bb91a8a0a946a64913856e3312203c20f003e018c20389129373399c69b810f19d126de4db8027004632824dbcd0d003e330a4d8c9b1136e341415c8d06936f0afc1628e449363352467782bb1a9902e616b80b89343044c9164993858235124c7c2ab054e35fa45cc4db12ea22e49c2498785fe2f824bec02d01d525c64b88e8b055a39024aac9550be5000e013800292f73abc32e8de892eb136c8dd462d8c0e1d043164971856a0b1c70f47dd8aea15dc2028e9b0fba347a355c5c1056a1aaa4b2c6770cf2359c5178d4492c70adc510495b9d6a109c77c4957822232fa4aac1f503e235024a5c1f503f632ca22dc45b186525060e68cfb03f6329a49ac0251281121e2bb8575016602dc2438f1c923f38cc26d8e2a923739e473949138082099a484cccf03c921ce71e82b71e811f7678e82cb1acd10162028d3719de0ad467f4405993e39041598d7e880716ac2ce862e836b3c1c4898421084a3a6478389130842024c48d81b504ce3af401b83f1012633340fd8041039a1dbc0c88dfb04d245546e6825526fa1f743d085e31912087445341b592123c1c48984210782024c239876b0aea15e4978848f126a3c1437a85b30dd2247c77d92d1145e17ec71781b50cf22904448887308061014624491f8aee15d448f493581ca07446b98efb0a1a02dc26d8be72375247e2868c7492133c1c484491392263a5c2158edc9227247c2d58edd126a0fc44898eba926b246c6658edd012615cc2bb857907f60f6c925826703f6169c4908c89043924862b985790222025248fc91b121224762e3862e92371dbc33849198082010c1334917965e1a7c59649138aee15d477f8d09091a136c771491180123402486c5b30b6e35fa485ce9f145e3892484c909085e10a476e49099de61084781490789161a14385874a81ab14b406a47bd9b4e1ef222dc45908b631a2482c02b25d923162bd88c4828f1df42a481468a47148c50d850116e9148e27d84fd1445147e291851f162e13f4506486190c2298427a8a5890c313dc43049038b9e4b4a480c0b7094211c247dc4c11c711b6e36d810309cd23c629e85351791184622f861091d7423c86c82b51fed23960d280ae91c33e9c7ca82b51ef9050e3df814291af0d5494946118a7a4a4214cc5c520fd015e0e48d970531014e02b805284671de434f83130e564b1477740818102184411947e5a75a106c306874c850b18f414287e491a7408c15b9004919b027c00d482188ba2082465c77d0c4a0dcc60941c38246066c0e148c9840216dc0108043014e30ac71046db89ca3a3436d829e8f97171c30291a90c5d0006000800501c10f7e3e583de918f088c6d48f2b0cda17de3b486f68beb084489e917c8b1b17dc2c685f48bc7007c9dc45df8bbe178a2a8d17f1c750f161e28550897b0f1425e465f878a197a03fc3c500fd0ebe1e283ae87ff0f141ff48c1878a26821e4c3c50791063e1e2818e824f0f1409348af878a297a456c3c5150922861e28a94913b0f145864897878a32d243fc3c51bd521761e2936881770f1405d485b878a484a424c3c525dd21161e2924e907b0f1491d4839878a47ba046c3c5011920be1e291688c6b0f1431a401b878a006a2d6c3c50b5920369d08b868683461c1a0897b1ca9202e0e087ff9a2e22c20b8c1711fd91ef60f08d6f03f2351a2d4c37d0f790dd61aa85a8844f0dd411347f78b6e2fca0b3c5c302cd036e0d380da8fe31b4c51243ab8c960eaa007c00f1bf115b61e28017249101162b68044828f067c0a347eb8ef6403a3f4c45f12ad178625789548667178419947e792423fda092c12523f11f9631186648c7f1e1431f47e38dae3b521c3d08f0676)) (q (ReplayFast.packedGroup 6 0x1f72003c0eb071a001c02f81ae8387063467482cb194106be0c681b500c215cc2bb876b01261bd4076805719d2330c16584c7194103760fb8d1880bf0f6c43b4007871a05fc0da80610f1a208c00391970766123c5a240079062215c3c988350f461edc26d838d035e0efc075818d036a15cc2bb8579078634dc67480b7092e044400f80dd0086001c238846f14e6296402f9211081219ec22c878103850f0e16585fa876705fc10181b500c2465c26391b51c490e360c3818d02fe06d40308d7f12ca359c26d84950766354c1c688310f2611c405b8cef098e465a1c6c0eb194e061c1c68d66876703ac65381871ace06346bf899b10461e341c6c0ed01250a4665580930dd21d6a075c38d052217ec0c3818d02fe080c0da806102b600b48cb80eb2746123c26380b31c8235147198e250cee1704648438d830e05fc10181b500c215dc2ba8579071a056c016919701d64e8c20384c7002a389448f84191c5a107c717438d852217ea0fbc18d03ed0a460c6876b0dea1dbc338829103ed0d3e33882918ae615e404a930109f23bfa0fbcf05059635820e8c941194e24642f141c9a37207ba0d9c5c50c5906363e4817f836a01840c681b302fe0b141a7417f82fe06cc74382471bc505fe0d9818d02fe06d4030873f03a22b0c162868703920e342628e6c839306cc014818d036a018439f85c501ca024c0f885b708e605fc0c382031c3e39dc0fb8c2d09421b9c63341b3831a06cc049847301ca05fc0c38203036a01846a28d67080a125c0e484c51aa6009c2da83d1104620943c6879112ea355c9b38599052235e439f8c2d0dce2552148c17f031a06d403081c9098a354c2168d60839305fc0c681b3040635143438405030e039404981b500c22a4c32e8d790b62359c24b84731aa6072401383d126ce20942cc879125823584373865b0bdd07266b38d571af2354c4ba85bb004e19f20d9c18d02fe080c0da8061036632fc6538cb7058a328426480bf1b3106ce049818d01ca07ec0bf8203036a01840d981c91a8a101434380cf152609ac2d88d78839306cc049818d01ca07ec23982030b6e09ac06781f703a207242f9887b22e22fd416a824b167107262b98577039109ae049891908e615cc2bb85fb0bc607241a241b38126063407281fb123205fc0da8061091e132426285fb0bc61e8c41588a31aa60b14736418d82fe06cc6bf8e8b058a080c720818d1a6d06ce0d9826a83df008402081ef00c509ae1018e1f02fe35341658d07031b02fc0da818d00c106ce0bf8203036a018416382c91a8a26fc677418d82b246da0c3c1b500c2119c9e092630fb905fe10181b500c205fc0c393c1145e39020c3c17f01e6080c0da8061030e39047198445196e024c072818d270238920c6c1fb08e600e41018cff003e16d425088a30522376a0c3c17f01e615e40c38217088a44e494a8e930b363d048ee895a830f1d940c3818d06a205fc645809308e603cc01c81b31e3a375c6748eb5246a0f0c01a8da9114617d47a088231b6a45c434b81fb21fa19d416a829c8367322407981b500c21dbc0c885730aee1a1c2e680e513ea33dc14e800d04d645f40f483250652481c39f81b3131d0bde14888a283974e0466141b38cda06620bfcc89059206346df81b302fd063601a80f30ede06448b781b70b360844134932c82ff15d42bb803902fe3a6c64482c91cee02dc33b83c3012616cc239818d0f9a072c65f801f1232001c0388f071ce5072e2ba857701e600e40bf8e9b19120b2473b84a30cee0f0c049821722724a5473685990d7a4d9c738418d8aea15e42fe85ff12363a1a0bfc2031c3e0b2467f40f382fe063473380f31c8a0b1c16485ae81e705fc07981cb240635220e5c1cb02fe06347338575036a01842b982cb277e34120e5c17f031a399c04985b308e615d42bb82031c363a6c72b8677078606d403085790e3a1d1473181cb1c92127c17b8d49035e3c7c8f086a71c9e1ca444842f781e6480a0e5c17f01e6063473381cb0596322c6a441cb836a01849288d0481e706340bf8e670406386c0da806103961d1417b8d490ba20b2c1eb8d05017e056c07942f7836a01843a28e630b36173c72485750af2105421341cb836a0ecc030418d82fe080c70d81b500c206343b585750af21a1c07281cd05ee43b414f8015039626c43a185630b36172c2e2841d1c92398c213c4271c9d158e3b5887c839705fc1018e1b0d0e1dac0c680e5039a0bdc14f800d0395080e10182b1055e0ab420285628b5f32246a445639a6e00e46bf4405836a01841a7c5730aea17ec2648cf484070a2c0bf81b500c21d940c38203056e10147228ac3069e3a2c9e084451cee32fc00f809301ca11cc0fd804112ae125c031879b0f4645c441590fd11460a3473684c514851016101840502fe0adc73382b31e563522208c2212271101610182b3016a033c14581b500c215cc2ba80930b5e10149e0874301ca359c24b88b90822329c4a0801f008204442f1879f0f461ecc41580dd114604e46a984c50ac510466ab81b500c24f046b384970e8611cc9c493671aa616642d280270b6a0f4435f88250dce1e4420885f28b5f40d41018f2b0b5d264e23982911389263e0498cb31bd201042da89c510e747a42f1465d836a4e0403045af81260adc1458ce9036e07a41088db51c2e) (ReplayFast.packedGroup 6 0x15d42bc8d791cf23572003c05f008a20943c888230fda03ac01c8031012611cc2da85f10cc2350401c80930cb619843738021000e06d403080dd042e084c7088e171bbe1dcc39f93c1077237fc05c8dda81bb15e42b984b30071017e41287910062024c2399214808b03ac412879100be011401885bf0072024c2398e21242a389c3758d411c2200840178ddf042e25ba02fc0310b7e00849b385d322f6024a022cc9b006212dc2df8695104e221c41587b710461fb4013800701ba3b0c5178e2b0cf2017c0228d0f11fd03ae0188039085a03ac20f8f071de503ae2bc8575036a018473c8007006200e4114848f096e107c75b8ef881bb00c425b8027019e0f3400381b500c215cc2ba8467233a248c269937e807303ac75e809304ce00c42da802101ba03cc6b08c890072044c20782171ca503ce018800703e208a2075c03101cb0f3441940dd80620f340da80610262124c9e08efa806300840da80610aee1dac2ba857901ba03941f8803101d639e491f84b901261bd40798f051d7a3b7477d86e909b63aa2079c0dd0ed61bd43b7834e81d703743b586f5000e024c075939d1e0903ae06e876b0dea1dbc33580930ae615e4075865b1e821ba4462933881d703743b586f50ede19ac2b9857704f1039606e876b0dea037475a8007273a024a06ec5770ae6197401080eb088a354c0da80611b0e3434003809301ca11cc06e40eb800e1dac69586fb1161037668b8934807f019c537835d148500e600381b500c2252477d93c1145e3c1402f8e2e804300840758ce9007e03cc01c8ca7000e1b9c049817f08e6216401480dd198503ae01f85730aee1dac34a80ea81bb06d42f38060807f00e46538007036a0184247818d0d2a06446618029045200fc9318cd30cee03743738039194e15cc2bb880a807f00e4653848f0d2a06446618029269e209c44388230fda20ac64a8ca109a6119c01f867900be03740228d0e832300e465385c1091e001c0da8061098e12e46508cd3004a19dc05b819108e2136c655809308e61ba44a088588323123c00381b500c215cc2ba884f108e1edc448919d0a26248a0c6c48f036a018467484c5198600e46538ce9000e08a40bfc039012625040724021804203ca098c1b500c216540988eb51a6e124c9318f1c826316540da80610956125468692631d3d00863738039000e06d4030876b01261bd4239885f278225040108d67080a044424b81308043008442c4131836a01849e08093000e28ac09884c51aa6359c20285b5129104c6003809301ca072448a405f8b7e244a01cc0390aee15cc0038d1680731dac02f80390df2001c458407189de28b201cc093036a01849e0805f000e217c644803900e205fc2628e49136e330c74f8113174207e448c813082ff017c644803900e206d4030817f270239220bfc05f00723224038817f036a01849e0818d24563a7a0c6c85f03f632240878919003e018c3cf87b3000e2e820bfc05f191200e403881b503960182038c85f036a01849e0817f00e216d40fd826a82ff217c0da80612782123c0388919114607ec43940f58f46178a038c027000e32ec6698e69117e2e8202fc0070ae615dc0bf81e90126322423980f5004e16d402f848f1a2e319a02fc1b500c2017c9e0817f03d23224108877301ea063404981910ede09a4003857500e2334c2508469177e2cf412a8caf14fa100466540718b6a009c4c9405f82fe07a464482110ee603d40c680930b6a009c1e6847303221dbc1348039036206bc48c805f096e121c91a92271e7a16ac9968ef900e2375a0d7cce9096e06bc67485b5000e00fc33c89130a1e23fa0d8c17f03d23224108877301ea063404985b5004e0f342398039000e123c02f8ce909a6119c3749167007d06be33b80b70b6a009c00383d1245a23fc411884709f224020c6c3cd131d03d6645818c80e30f040d8807101e906360bf8de903221dbc10882690ee6024c0038da90cda25ec5a082551b8a061e996859b240505fe0498c89007244e40c385b5136e16540bf83d0830f024c00385730aee1dac6618d17022222c44fc86f503f603920bfc991227215dc2bc817f1dda1dca0bfc0071a56024c239894b242903ce00385730aee1ffa06ec007198646f4674400781e6001c06e8773042206da06ec5750aee080c06e8ddb1d36001c01c818d0ae61dac0bf84d301d71bd402b40dd800e03ac6458007007207cc02085fb031a080c2b985770ed6037404986f500ae178c26987a308ce20ac451890a81d705fc00380f301d640d40038039031a080c0da80610ae615dc2ba8cb71d3615820bfcc8b000d03ae0bf81b502ba018206ec0070072063410185770aea03747208e9b2469037600380390bf6080c25184b71215017e0fa82f6807f15dc2ba8cb71d36334a003c18d01d6001c02f8187007e03746bf8ca70afe33bc00f8111012611cc48681fb0dd2487a0c3c05f000e03ac0c6818701bb03ac02f81c30042063404985fb08e6243410389190222018c3d1888501ba212c49041879afe355c653857f19de47b42e98093121a07ec374834503a1017e0bf820300be46d46a2405f81d6001c0bf81b500c2465c263848f031a017c6748cc305221704014938a80bf03ac003818d0ae615dc3b580930dea081c13392bf08f9001e0c3818d02fe080c0038e33236a))) (q (q (ReplayFast.packedGroup 6 0x2ae837823d2245008e055827300450f1681d823d209905d62f28668823701540db80550422084c1e2825d2406166c99685810112485c4d788c702ea046c432831f081221aa12ec055006a0972207c8d51ed9097612e83f687af44048818425220d0f166d4805484c741a4832842520cd097604192028307060c0bd815e84071d8437b40f5806e19241fb4075895a04444e287171056001407a405580ea005c02a8037010e396c041809701d7216c5c5926e81031d545e1405587fa01d4936807504c600ac8aa8081049208ec015805500ea005c7f58be503b208541fb87690106025c3008eb1097a1bda040c0550102015403a901f040649b407542459cb646b2101d01b190e461430b9019083e095480a40eba03600ac5f28215076a00ac5f282152016075c330847a81770afc9ca40ab80460a1c49c4055848e0914055807504a601548268245048e44c42db8201047241e489586610fb20d847ba4055848e0914055823920f2029c891807504ba44c410083a10112342402a8fb901760f1427640bb84063ee202ac07701d6054402a80ba878b0afc159910b186e43da137c10b00c104be88682cb1f6104365ee821c815702ac03b825507fa0d84055c24500ea047430b8239021a192472d825520de08e4122812f0155095601b8086825f107c839410da7a6186c122823900ea005c086821d03b2106483780370b8e100c684856d07890436122823920ee02ac330861b00ea0f5c10a81d708f6418a053c03722a90206810823d06c23f7203ac255081e01d48f58673025e26bc453821d06560c9404b93bb021a08ec1248feb1ea640c48158081014e40b42238da4821b01d42079021203608f47ee84230219095620780750056095411d824923e109562078075204208f48aa8fdc825319cc4d7410d81024062011c0410bb6083401185b5084d01d6094827d04aa08ec207810d043a07340f093311fca10647ef803725e24c6c04380891fc601d42108fe70aba055466781b5117a064a086c9af0cae09f40f482550476103c097806b042a046c998931b1fd23f947e58fe3083e3f7c1f892f11fc2022404391c5008e10dc0868073106a1e34224879710f6371c2c682710a0226ea12ac12904fa103c9988fdd1a9604bc80d82551e9a08740538445202a00dc98d8089010e4064039842104de40749dd815505d206d2222c40f203604bc9988fdd04fa106412ac1e90056085498d8fcf2032095420f901507e2405c2a8810c84df103c80d9019202e112421b89a504de25da213c7d90be209c461543d7805608e412280ab20ee40ec98d85db20e60f5c6ac440f8252103a20ec2e32775103e207827d043a08e4122812f135e19cc99880ab20ee3d6c464907127760ca404e4419879a0ff2207c239048a04bc015827d03d208544d786570ce64cc498d80ab20ee40ec83985b70bb617c41ebc87b0f1a043483883f1083e41ba1b0c02b22a908661619022825f0f5c11183d700d201ac10c821b265a01dc2d1812f045d0866207821907ae407c111821b00d20ed410c840f1a960d841eb440f876a0f5c11182390432086c02690771b7a0d861b080fd0dde05d2204c311063236ba203d12506a10e9693b8670843308ec12282191a7a0f5c1d282230436013407ed20901fa101607281e6874b0d841d283b51b5e08ec12282190dde3fa2200c1b5010d0ffe37d86fd0b8a2282116c5c50c650866998821907ad04be00b801b03ce04bc14b8776843301dc8d683ff00ee08bc99685a3049209146ba8361002e08647a984010236043c7c392ab006605243bb8209045a064a200c077049209146ba83a502f205ec0758f8705762a721ffc077049209141b0921725564a047c38f530576043c495827114210f5e1da827c86c30d84122823b04923f6c998901086c3402c11c824720c64cc4885417186c205c21e4c5cb097e154a1e1c2bf058640021e0c2bf1fed08b614b822d00350ece1e4852486c30b2c1b042419ff6415c12090e2873317040128e88871b3ecc265911286bb18d427341ff83fe1f9a0bfc17f053d0d3e1ff8526868b0b141638fa685ef0bdc15f82a71f550bde7d982b321dd0b6e8ed88f9219e107c861429185b6234c7c1426b89ea1404538420980aa014403040438086083c10442678b6645b2104c10f003e018a101d1350c5612dc11441f98b7e49920fbc4b710c647fc75140b98db24f2a029c061024e02e2003c00700a507d6003890483e7001c2ef41d1800e1a320e5c0070acd07260038568803b001c00e41c3800e368a0dac007073106c60038688835f001c5544193800e2b2a0c8c007153506360038f1082ff001c34540bb800e02ea062c007018904c6003884881e7001c8ef40eb800e3f02072c0072449037600388388173001c8c44093800e1dd2030c0070325017e17d8dd5041224b2022c0790f96357a01cca5109de293a018c03100722c4c27b8b10807313f44ae4031940628142778a08804316cc3548ec50be5001e010848f000e06d403085730aea33d42fd40218126008401880f301ca099a010c00719120082003c031012616d4239800703d2009c01c842d083e14241e888250f223c1c7799257004235646f940078062009c01c81b500c215cc2ba8007085a024c2da83d1083e123c25b855f1e0e3bcc39f8ef8804300e4018841f085a) (ReplayFast.packedGroup 6 0x43147f982cb1f3515e621890d285e70bd4179882e8aef08048884575863230722b9c313062229b2094c8cf02511446288857314620bf451e4573860a0c445c840c7818e01822b4caed165e2b94596808515e9159e555814487cf18d4274414f829e167c26b427d8cbe19b4321827c84af00641f3408d8c52211404682568acb19c43398645002e22b22b1c31f11c51426284809282e3033c0b8434991423b520b0c8a102c21cd4049429d86920a721c8c3912129154e3b1874c8aa34adc8af43a98f060ea21a9c353072103960f080e48a8f1df439592c5268514a65af83ee847f390c6dd823f1a8d14665ce8b9f227e2e62273c7330de9127e1ee818f0b8a1bda064c0c9160103e607c8b0284df2c8450784f7165d053e26b84d3029e14642b240f381e609ba02fc05f1e950c7600883ee82071a74081830f062e2952081c31d116103f608180fc863b0c8418e8a28890f0fac00d4271801209c2118c60f0461120e84a8fef0496428a239c9f913fe0c4c50643658012413c851824321290b3e1b282ce84e309c4861436586e20df41b28bf688d3157426b44459f320b2c85b433d801236dc11f8d3e864f00247f7823f209d0b360048ff7047e415213ec4bd026509c600488f684bf002435042478c52063a11ec1cd03c2079c2d08404847316d42d890c2845f009c7be419385da0cc208cc25d05f103f623c84e681f327fc27b8afe81d7287c4208b8281972bd43838b2e817316fc2e188e9207102660e4862e80f71884064405181964682011c21b009a086c37d876d01f9002602880b9001219cc4534009817219cc0048051135e199c04440098172014404b80090cda229a004c097017219bc04c800900d602e40288023135e064c40691f7070203ac03d831901f20c9401189430232120c7da4099812e19c4004806b017201444d783270326203404c80eb0d3e0c640118119047a3cac117906b04724042117c247246104668c7807706fe08ba04cc00900a226bc406832700d602e40119035064a0264075808504e20dfc03d80231286463c22240b980a2097c13e802304be1d04004805100d20464166832b01724b8c37b821b0daa079a166c1190046097c3a0801700a226bc314862702c3228437a411984be4f4423440f98012016c028802306aa064c40680eb00f6026407c8271051a26a43fe87f90f761fcc4048119059a058419e4469812e014433889ae87ef054c23443b18b8a184a12fc25f0c6106be0d791c880ff190c03f427da7a209f2186c95905fe249a143c0110619072e0a581b51bde072a139d24d03cd002600486730012008c12f87410ce204cc04e425f8ce22b4412f427184e6267c1388b5084e70a1c1398972867b08e419e4099a73e0262193cb89050e09cc4c14281a5a616746304193a5720a1c139892881d74f343fa407b80f61fd495c80d3129d02664cb8271169501ee14382732451002603d839b00a2002445383250132491c01a8f2b0172022404381a9036a042424f4099864a088a004c07b0736014401183fd006e005c45391291916087411193bb0762064c00480990b320224234926f06fe47dc460871a801300248948208813303940c9407b935e014603d805101d600ac036804d24cd014604c805102da121a13fc6270c521cf4132c25d012505d63b0834905e902662b180f507f90146075807b0ace0264324866d22ea4a0c028808923ee242204cc02301d601ec2b38175128606dc04c8f47011247dc318844501ae25841fb826503eb45941fd417581d601ec04b91831faa159a04cc55104fe0a0449e407b804603ac03d809902ea06a41d0814b03e905d604c80772501026603b847280f7158c03d86728107188c8cc407b81d60e8401186070a521cf42b38381268e004400a80990806358c8908083012601ec2a98175064e1b8c92385468acf49b42b1c0eb0c35158667291b68abf27e49578ae48aa3249c1438a0a8133005c1d086490c52154404c455381ca07922a8c09301ca09740f24513a3821b6a288cba9130e2942287c6030e2a16b2284c2570dbe16b201cc039182e306427b8066807300e427e84f3184104a65f08129184d13b6986924a89730684498423da0da08f488d4483847a3e3a220c035010d03ae0758c8b09060ff4017821308820992259c3a103e6479a250c503184a1632244c9b508ae271a241c0eb087f00d48aa4361818a122212ec6e10dba16b2075c361044601ac075825d0cce10fc241449f84f20a1c24bce6112e10d86075832b092e085404b836104c9125e075832b090f025c72d847384aa0ff2222c5110f8110de22e843687ef005c328864d00ff01fc0994245802e1bcc00e84bc81d703ac1228445005649dc1fb44699a12021c08581b488cf1834049444581d600ac10a9310886f117c9654245812e0914075d06107fa00dc00b80871cb6020c075442782ca1bf2210c8b1083f28ac2808bc088331bcc049440980f609921e2c6070b590c3600a810a84bb025c1fb424988ba263211dc73d012504a61868a50815702ac37786ed2265038e8d180e280ab18cc38585ac804701540db80890046485c02a8da904ba04a208dd2770cd902ae88686e92211008e02a8c8b042e00d46d49155023608ec1e284090156008c83b823d226108ee11d8249207a420c7ae802320f510267ba823d1eb5)) (q (ReplayFast.packedGroup 6 0xdf41a38b230a5611d409b852481972c0c1b58b2b00122cbc06586210dfe08ca042c0ab0192157c28f80ff0c6a02141c286b30d7603e44f583770a7e1e6449340f9819218d42af851f0a022a441bb80d30c4614fc07c88c2810b032407f86350156157c28f8009076204545068a0f13f60de43108085221627f41bf918d13d504562808b350c423dcc0888fb5099214f488b40ff815603242af851f14122cac07f83850d661aec546837701a6188c07c85611f6903e6900862f081e181407c40ff96562cb43bf8a090d2a157c597856907620de4310910b1ee60dfc08885a9151902ae00485f501fe032405581150c6a157c28f847d00122bc4583819506d6472c94b8815164e201c98f8af90706425207fc0c9022a18d407f855e822b032400485f5165902ae064855f001202ac31a8115070a17d40caca0d1522068429f845d163620dc1a341158c6a03fe31880ff166a188419040ab965a28245768115070a2a341bb80d3032a02ac1c08af5051a04842ac89a8822b18c408a425b965a0c64504419f833e283418089fa833f0c6432f416d94122cac5818b0b06d6067c14240ff8a02282c507869f01fd04565958917165e03fe310911a8197032c50440c98c56032457289f909ee06f457140c98c561bf43488695019206f437d8017006209bc36986d90d720de407f830d0d4e045450440ff8c561bf434880c9037a09bc1bc80310d721bec36980170d2a03fc5048927022b069408a40ff8c561bf434881bd04de0de407f41158ebe1dec30a853d08be160c93a873081ff18ac37e8691037a09bc07f86251ee6442c08889431f6903fe31586fd037a00c400b86fb0daa1b4c0048065241a03e626484cb12860f5a064c62b0dfa1a4434a828f01920e4407f40c98192282450589ff141e0dac1d6881710362254445911d0afa173a064c315022a0c4407c8b0516062c2443784fd06f2188457d8afd08ae2f4c06440ff80121bf4348869502da06f437d868b11be1a9c1378a050d9222845048a0b13f60de43bc856f01fe11741cb86690de227f4383828d04b622243d689f70c7a22ac4528a010ff6201c05082e1067e07341128750851f1bf4315828f07231ae40de8030851f1bf434a862b051e0e443508a0887230a3c00486fd0d2a482431580cb09ee0f244bf8b05159a2ccc58e8ed7164a382c1c843c98dfa1a5431586930dae114404183218012428a065c0090d2a2cac5818b2f0c420dac0cf88db0a8e205c0658705112a2c8c88e81370a560f241fe428f8dfa1a549c892770c5605b40de826f0c620a3c5048a0b13f6281422e86210cd21bc40e889fd051a43c2147c6fd037a18ac018863104de123c0b6828f09ee2c7431083211ee604447da90ed15be132c8789115221e4e1493d88a2851f1bf497281bd0c5600c437d863111be22842fc826f091e05b41d188ef11e61a34595862106423dcc80881110b6e3ed487684cb21e20fe4887828f22ca228c699904a864318c488c4315862a0c82353c2ff15da13dc57546a1941602f64ff80bd141d1a4e07c80bd04dd18ae34986fc817b00248e58817112a0dcc05e857d223906be1cd86490cda18ac0d74693a5ca017a348c6fb0d6e1b5c01845cf86f21a442e7468d8d1a2c0a348c7590f591a360b68aec8d171a2c17f93528d172bbc3108af2825f04bc805468985823fc2241c009090519f68a99094849311841244491a2921a4425484908cf7118445d440d881a117c4c4440d881a26b22cfc59f092d168627f8a0486eb1ba42d0429186ea0a42132c73504c919d652784f514a901860a9814b00c119561e1820b8bea22c20e1c2a10caa070a063c20b1ef9030e06180c68cd713841f9456ba17a08a47fb451789ee2db2190c9fb05fa27fa185c32106150c5618a856a84c3145c130466989ee1fac4f5446788ce1052330d3870f790f0e1e18fef1f2e0b2c852465f8d3a0bfc5784651858a194232ec1710ffd194615990888c8712942568fa08c6b3d4450543c987921492316c605123918ae3a083b48c133fbc7cb82b3210d158e22f8c6888cf1824233446588ca117c22e896887870f0c7be82c11f4d082e164900083fb082c0fe902e88e70ac4163900687830f047ce42d18c563ff211bc2d1107d040e08184730ac608dc5834445888a3fc22bbc5772019183e05f88d08c17183c3058418861f0c3c18a806686170c2c513462b9f460b2c87446178e7e0ec2309c55d0999146e1cf86d9039105c60b888e088a31bec37a832d073e026204ac0950a364b2c22888ba8c1b125c230827888a311444764265873e0992235c46b2375145e28b89251501145e27985168c031da43b18693112d17fe50c84ab094e42fa2fec75d1ef90936126872f095e43922fdd043218e423c45c90d08beb261485086e9214917c644b844c8133171404c41f783ee3fb22dcc5990b71090600482408bdf0dc494f428588a60a122f3c5351195179600488fc8a6f00248b5407f8c8a01fa0fbc02703ed0df6004853682df0df40b745df896e258a2e8c00911cd173e0048d30849f0024127429d8d1e0a722dfc06b00d2005c00d43ad80120eb22d8c6290c4e005c2d640e5839a039205ec373017916be1448a1482df00240b745a18bb624d22cfc45508be4d0452e84f91879165616282c71f6d1606051806080db00ac680806c8aff) (q (ReplayFast.packedGroup 6 0x18e3d0800500c5069e00481a6813f027c97543c58dbe103a055c77d015506ee0dd83c4877f0efc1ef43ed893e19ca1c3c4ad13410cfe03c87e484670dbc1194247848e19ca166c9f3059a1222183c50f267d0b36231845a85770dac1af837917ed03a607480e70035026e04d87de8547342404492dd05450a2e16690ac84c70fb4824405380a6022211fc28b060e2f02029c631067e05440198d0901e2161c201915525ba318498d80d102b236a400b80530b8e0fd418d82770a32002415d4053867e00cc8aa931b1b52100c318841f23ee05440198d0901e2161c10f92dd18c2021c03980d102b21c244888017070e014c2668331172a08fc131840109c2113c28c90ef067644121c3c0d11a120e1a20fc33f0066100c3189155263636a48fb92dd18c2400c0a880331a1203c4043807301a2244400b833100a60e1e2468612867f18c419f91f700da0cdc02f433f8c62156c318833f132a49646d482911a12100c00b821f00120e1c2e38045006e4bc4068855d05760fd428c4387852222c4234841f096248cc2aa848a867f34246d484030c620a7c15092dd26624554035833e80f701ec21042ef85de086a160c56d057f216c8c142bb870e42b210cc52d14fd04be09782bf057608647c142bb857a0aec7c4412f825e165480982c91f01035606a8659057a0b0480d43e587ca226a06ac65901aa40321f2c6ed0dde45020eec25d0b5a225c0ee83e50bd111268d087fe8537112414d42bf857e0ae41608fba8563425485282b1210d11262248fa7057642da224c2bd05863e6214dd095214a0b247cb40c381860a6a21bc437163e13cc506443789e21682207c3e909c90fde4d990d087eb026c44b87de87db3e2c1658fcc86eb3e7486c8ff721aa410c165837487d70c6c6fb43db82e211dc3ff43d7a1b63e8425190e4861b42a481f90af117242220b3c30d02ce40a42d9902486330c6422e845f13cd0f261ce829a80a70e7c0848052876f2d1411783d0875b026c1d78448875312ac06f438d842a01b2060c4cd01821232003c151000d03ae0758843071a288a1cbc5ff232e24ca060c0c109ad0b1e85690d9058e3fda1c8c7df06350e3627a850114390df68f3826886cb112c18d42af855e19447f6434f85d60cc21a5c20905d2160218dc43706350cfe0eb821c823321e4240811906610c9e7a78ff721aa081c7b143218ada460a18ecffb21c2081c7b2431b8cf626ec22992ca8633278c2308c8e8137026c466431784de13a2038c4fd00e109de13b85568607002c1814315a63a1b1c347933e85f320bc17c430d82ce17042db913a8617004c5fd43078a5a2efa180d19b00ad0b864788bd4851f1d843b48508851714ec2998bc8850b134c8e0829084ef11cc320426f8ec21da43b6850884b707cc2d6424988c613bc27e8936843f092424c41af82a210020d0c1af03420c4c17e8bea8383087c02f41af83422f7c1808c1c834f069494241a191622e941838b8e833f0c6c6ee406794da019c1898a2a832b0eac18e4175871619c2051c0130146030a0b9cb0306de2cba008c08700220fda0b6c77d0aa105960b6817302ca29420b9c3190622309a0b6c8b117520c7c518416586262a0a003c0e70292001c00d413f8442017a09bc6b30d7616b2093cb11140613e458b4115960e09dc56d410388ee134a07fc34b07da259a03dc8b109f613fc518405f80f6017c37e83fd2702161202fc05f00f607142c240fd884a433a03ac3272129017e03d8089076e03f492b810300be04e4004909521423d7c7f783270b6e01dc12a909700ea3e5c019915481fb01ec1db8103090610fc1b240f9a2a619f434490b681931e4432d858c817b00242fa40ab80122a6203dc00900f603240558103017a03e407e8317061604fc3ff40fd88fa157c09f819e81f306bc2fa40cb838201d2055c0ab019202f41fe83fb2272017c00b847d0a3e28241f483eb07c60f4c1ea8a0106964444374808904aa444c093807902ca0d3c89f8a06817b02ac06480f9141902ae03d80c90156040c34e839b08fa157c0cf86e3027e04248cd91a10c9245740498175076902ae00480bd0156017c05e807b019214044b3851f08fa0ff40658b0b08aa44447b786e902220e3205ec0bd01f3464c02f40bd87fa44e4064851f11620ff405e8f6f201a04447d9838d1286035616391048197005c5ed864707c6113407e83f501360f5400d40bd92d6117c59640aba5ca17d2042c623214501ee8c9805f0012032423e851f0abe01ec081819f04b621bc7468bd30c6a0f6c2d380bd141a280449386ef02e501ee064855f0a3e11f4042886f1d1a2f4c1ed80ab02da18d403d89ff14020dac0d3828480f700240d0850101f22c1c5878b27166a0dac22b807a8157169c05586350f0a02f45008a07124e18f40d280911c9a14bc2988a0f070a27aa05ec785034214045878b2712d618f40488e4d0a5e14c459a8385152102ae5048b2b161600244b392cf0b4e33ac04887a4810b03242af851f08fa00240558085019618d405e80f9141a27fc1b583a9034e2074436882101aa27ac94b8a0681f3147c23e81a10a022c1c8e5881d10da208406a8a91252e2c9a05ec6350d2a0ec408a80bc8197157c28f847d00122cb45048b2b16062bb43bf836b0752206440e87fb0f8a26a4145828d15ea032c3888995151a) (ReplayFast.packedGroup 6 0x61408a833d03161db41d0839b00de24bc2749383033101be19e8e1300de04641d4406f8232037c0378d8f1bc236dc1218e831c19037e19e8e13023207b46ec818502b2046406f8029037e0e741cd81291bc24f743e988870d561c741674185823207b408a833d07420e6c6c7826d135e1d9c3a5839d0742384c6ec8e011b6e3784393833b0486300c4d18c070c7e2d52094c1e90cc1046608c833d073e0e6c0369383066a017a08cc12915420462094c33d2705046619e8d8b02fa462c08c812903161db402b83f109d504a608a833d03161d9c0be81850eda130426384e90a4a16241cf83a107364ed413593010252394208cc1e1039a088208ac33d0ee20e6c336811506fa07840e68e83043504563b8866d067a495c19787bd03c20e7c3b683a107361bd49da8119022a067a19ecd9306790d9e1cf876d07364f120f7c75b243a07ba1a9d2f100d10cf60048d8f073e43b419e8d8f030a0e6c0ab835286b316442c7820f1c390aee15d8367175e0d645d1436786ce0dcc5cb445b806e4c6a1a6c52d0a6a2cba18ac52b0d022c92173c12b062a0d320bfc2e702fd11160da807705ca0c52207c6770b2d0fae02a874b0c650156301805483f312dc0fc43e98dfa1fba1a2c0092125000e08884ad0005031e2228345018d019e03383e90ae615d21f4c8b1063e2e92135c279092e03ac6c0852d04d64c4c36843e784c619ba1efc30106610f3e14f84868543342415043b78e224d6a0fbc4b103ed04964c58b3d177e2f0c0928b9a8763086c0364397a3ee0cc2101c2030e8d065e0cb8bcc871f139c19b437d873e4e0c1984375871e47cc1c4435d8dfa1952185c59d0b320c2c5ee43258446017a071c679016a038a18ec32b0ac90c5e0368f6285d70bec92342d180da017a128c60504a10a8e04982e703a106c60d88509091909a604982eb0809022e04580770ba1095e509825683ab176c0ea42638ec61d2212dc31d13c2122212bd0b1214e109485540b9817216f200dc1b900b2006a123cf7121464464100901081b7036c24c416781b6059c0ce89ac846f430c1148ffe83e72cac30f8b2e839f42c4871824320ad04664cc81191301059e06d849914a1055621590c28233073c4b54069802e116c1fe821503e601a400481190b8a05540b386d707e60f8c11b87f10e7e22bc2c283eb04b5059e2e283b125821b0c3a0831682ab01a40f981550dae14e20aac119001201a40f980170c2e0ec435983f307d20194389411983e629ec004806903e6116c1fe821700d608540f4801700a605541cb826905460f8c26482cd0231055622d83fd00d2014c00481f3042e08540f4848f04d20fcc26483e3063604661ba8103a36a23aa034c45b03d20ff410a82170012040c0f9801707ba01ac1ef81190b8a01a40aa85c507e60f743608ca90c4e095c1d7871282ab063c3578c9c823305541ee86570dea24cc08c857f04c6220c41483b682ab1d5c7f985b7218104660b384d908e60df41ae811907c61ba499e84a082330df41e790b905a24102081c1f308b60ff410a80170206055423b85c50662042456982470231055622d83fd03e600241f983e3020601ac20b8331073e04245e98e7902aa1c4a134c8b106fa1ba41ae4103802e116c1fe806b03e60f7414f81e9042a085c32b8009091e11cc1f983e307d20e6c192832b0b1607240818269081d040e123813723ee25f40814269993a4724134429f802a11e41f34269853e09a44a1817088e7435482190bd1fee176c3ab8e6f16890f3e3ab82291fea0b447e6437d9ffa08a4860435da18a08a480042d18e4636e2151c28502e20c0c9bc835c850b3a342894269a4aa25f414241f388b60ff410b821503d209a4239832905a20fcc97980090dce005c1e786310fe207cc2e286f30e821cd412d8bbb067907ce9c18133139607cc1be82a2879f087c27d90d5208642f47fb83cf12890a8e20180f102e20a7c1518015265d11ce13482d108e6127c66484d2893f161439f845288e7015c134c45b07fa085c10a81e9002e13d49aa847306520cac3f88ed50f161adc1f9824710761da413484a3135e123c27d849f02e111ce27a845b07fa01ac03483f302ea11cc35985c5002e16e41f780651a120fd2239c45b07fa01a427a83f302ea11cc4a1805289f7087c2b544f58c620b4622d83fd00d205d41f9426384c641d416841558112055420043178b561a141b1831702f227c219ec33d1bc113be1568f9489a7014c264d2bb0c6112f60eb8c8683ef05c40fb44b9847e12ce5d288a91781128e307817e893f005c04489110a5203a224cc1a5097103c668480f087933e643288ff082ff0f240bf4489891242fa0d7c089006606ba0fbc1f71fe63e6c6e4908a83ef08a40fb9000891308a47fd425b8392096a23bc07f0ce111ce22984d684d312cc13444698b8a327435f445b80da0ff222bcaa3154e11644a344538e8a014a00ec6e1003907de11481f71ef910de85e84ad1f39103e22992b285c3103c1704127886e049a0fec45703fa15da22bd0d51fee081484d445388aa117c5db4451929a14f44a9444d897a228400e40f1806603c2210c0e503cd107e7fb90ad058a3e72207c8f10a5a2f3a0b9c17315c90f9620789d70a6a278a06ac3e501aa22c213bc7ff0b3e09da207c53d0a5a27721efc30326f20f9a03ec07d0be1))))) (q (q (q (ReplayFast.packedGroup 6 0x6161098ff682f7189c1ff4161874a057e20b815f0de606d42e280170d5e20f40b0415f882e1bcc0da822c82471bbc10292148243130c342829881f716d41e8400f8012003a069c62317b102a603682fb00bd0176095837f02bd011e0048a1b008e01745ac83111679017650d8047167a0bec0548385152e034c077805d12f20ddc1558381169a048408b81968153011c17d8b77015247cc07d8ad5061e2cf207dca9716ee2dcc19a80fb16d62dc207dcee912f102a6023897905d62dc40548a9723524a3c5b240a985f647ca02ec2fb14360cd402e8b59060a05a45a3405d92f2162c19e404792f202a45b8845f008e2d6407d8a9700ba47dc5bb405d81522dc40238b5912f2286c3bd853d02462b5402e85368247199c19a40fb967a25e40548b710a7e011c5ac8a1b033a0cd406987e916ee03ec05680af00ba05ac56a88b7063a1e145b940fb943614fc3d387bf068d02a6023858b16b1011e0238979015212ec5b2845512f2011c05484bb16ca02441778a1b033a4a641d340a9808e25e450d819d05de0e9c40e87ab0f8a20541c980a92512483c54b91d712f102a650d8b6d01f615bc4bc819d241e462c2c28a9702f614ac8e3879502462dbc2a6846108aa2dcc5b280a9232a0f6402d80f7830a0ff2023cb3d12f22dc43c482ef008e18541a58b6d068a03dc1a283350dae25e400b850507c606248e78b7305b216bc5bb8637115e024a023ca1b0a2e0bbc1af852b066a005c36b8047051a0b645bb87110e8e227404942d98c2225e2146c35b0f1203dc4bc404792f20bbc1ad8789169a011c07bcb6501224a7a023c3350dae25e450d819d05de0e9c40c87fb11ea10d44379195235e0f8c5a38b7301ee0a14146909105ba0b64846861d0c321b3c366804686b725e4231835a86bf25e417788a91dbe0d6e22c8b73232a2d921a5c4f714350d261fd81e301490cd619a8a1a867745341fc4335866a2d645ba858b08710cd64bc833516ea148c5b8833b14350cd604884550a462dc45ba878312f217bc19a434588be25e219ec45f16e10cee27c8b6509762db219ad20f152d0cbe645822286173cac10e42fd861628ec17e8a2a86170c441828b8e85df0dac59e42e797862b6463642cfa67a31aa074c3d7059e3e7c24d80e885c317844a880e8859f0f5c24e84b521bd01be037844481bf01bc06f41cb80de072a151c06f054509a6037826884ff01bc13f400780de001a160c06f0c150afe037836080c301bc030423b80de119a04cc06f01310236037808c841301bc11d416180de0582079c06f01e507460378418839301bc10441c380de07420dac06f039104c603781b4818b01bc06240dd80de04c2051c06f01b9024e0378092802b01bc0e1801501450af6339831a819b033429389e8838f01bc20040a583d201b4052803503d2071c05242b184220c2c8be42afa776466c92542ab80123e62152c3f100d1062e4e6861f1391045608a818a84f7435484d90d90fde3e720f8d0d50bb2431a023c047077d006e028801a83c309ec04788e480c70b2c031406f801201bc15582a51bb901be795806f0dce0aba037c06f19f234fc0f88e1319fa3764159802503c2251470341f19c0e34fc0378cf90596170401281e103e222343e981ed110e37f45208db31bb10abe1558aa11bb90aae17d8366854b0e6c1be429f897e2cea147c4cb0d810a1e02085e30dd248740fd826684ef1c94356426d801242ca135c1111ec109967cc82431f19018e0128399272a018c3ea42198aba155443441ed8fa6221c3ea8025059619dc1e5840e83cb00ec6aa41af80de06ba0efc00d053d05fe3b4817e82cf0ca403640db82ce15ec06d41dd879a0b6a0e7c1e50b4a06e42cc82bf03bd06fe1cf834a836300ac1d640078066001a0cfc017058106661aa82ae80fb106c03e8414812f025c1ae41858b8e0d6a0bec20f0dde045c91040e980123e9a072c1e900d9030e015931a808b00241ae401180221dc433840118112156c2ae86290c4e005c00886450c92191c004813702fa055c0a98383039636a40c4804501860b941774045882e005c41e83db10fd004631380170c520d24044855d122234240088069008a03040ab803301d206bc0be91550b4a039496e8c61030a13341e28265050d06160348309200602f44584045811215744888d090c52189c00b84d70a96133c09b80e5036100460448037008a1004008855d0c52189c00b808d051e0f1411d84c10301004601b80450802095403b808925ba189c00b86290692156c2ae8011050e05f40c082650b4a03040ee8c6104ed011612a807300ee4a0c044804501a2189c00b8629069215744888d0902f205440a9817d0b4a48dc24684d104ca1cd42028da9072e086a008c089002e09fc00840e5802e1c3c06880e5075e04fa0bec017026e0faa07ec43101f9030621f808901e247140ac8c8b1b2603c42668033010e01e403781af1b52055c969859d036e03044e586fd1686085c76584e107f103066458d93099a1d3c969859d0182042423a82e702fa06120c5d089216e0aac84a417d82fa1b120c2c74f05c200240e7417d86f20d7c6018a4b0a023022060c74f0ffe030436283790e320d7c5258c0909f22ffa094c53d043104660ac874e822b0ac415282bd0689037e96c855301b901be037817d0b1205642b0406f84da) (ReplayFast.packedGroup 6 0x3ffc1598fa4812b188c8488fff0566055c7d2408d9e56004a040d32b08c60c7c1898a32801f003c44440718e72024a029c0150cdd00e684f90a30862425a005c0150cde004c7958057007201dc00580090026090403c80b101fa09c201cc015002647dc01c85d10e72024c8d680528073020400480f100ae00540f48013002e47dc2ad8139046a48642d1859b0b561c3497482c101a2028c0c880df0446086c36b81c322ae1214046814b01e602cc01c8f970c12428c84f8fef213a12740388bc28073002401c847a80e318745de40398a2200e417e85fd04920bdc038408d844605dc0bc80cd0b7d020602b83b680f7055c2e8406780124b8202bc01500261cdc049874323ee3cac029802b22aa1742029c223043a07441a74015802a004c033859d0b9601ec029808102ae015a040c05302a6005c0098f2b0c9e192c09b889d23ee020403088dd018a0afc0688109020e0ebc7ac40818026005c327864b026e110c0688d0909bd01ee3298e7525ba0a8202bcdad002e004c79586531cea4b74327864b026e2274323800923ee156c029835502ba124402b4067802e004c79586531cea4b74327864b026e227432391f70ab6225c3428dad00a60d540ae815700ce243c24840678d0e1a14004805780ce04941ef860880a7004c79586531cea174200ac0131e5600543b480130ab6086c11180532702172c37d83f126c219cc4ce829f03fe139404a4053802a088c015800900a500560048769002600542aa938104760b6a00ac7630ed2004c00b91f70ab64d8479580150c9a2174122833120c2075c015918505f2457418040158aa6054c0a580131e56005410e80570665005633993610aa6054c00a801323ee156c10a802b00f60cc435b8013001200ac06180b105b501ee0048769002e0be403c831b21ae432c21490d280af087445e8131037d0136026822f1fe5013601480251f35011e1e4819909de3df2022c04521ae05548714045808a42f421790be808b10b42bc4013809a0564026855d0aaa14ac02b807b051a47dc2ad871d027201144d780810e8a1cec201829b043e011c0468219090a122c8d0800d00264b7c210821a811b48cc6458204808f2f0c023898b1b022f02040c08102ba0132040c04500f6015c8fb89af05360f1c37c820a80a74c6c16d4045853236a403d8044809b015c03d828d002e014c040808d0142159410d8223009a063411e809704fd0286040805300f6015c8fb89af06b90236040805300ae01ec8fb855b0e9e32e410183830cde26bc1e1808d0142457422440a180f60204029805723ee32e43a7866f135e0f0c1c183551b5a03a42688124811b015c146874f070601ec040808d1c62086a046c08100a601ec02b91f7197219bc4d783c304061c7409c8b95213e42947f78f97210e170425a80e28103014c02b807b23ee1c7409c80811b521d3c65c820319160e0c3378d1b135e12c404684d70341023684b90a51f2e177c84340819b52014c02b807b23ee1d3c91c8cb90406322c1c1866f135e12c490180350b3a020484b909f2636109484c4081806a02048d082f505e6019c080807909aa03442464081a2ba1ac403340538232055c040807b00a5020633881570e11015e040807b051a015c32680e7011a3cec97a408d80ae01ec00486530c9247dc2ad85f7172a0c6c84d4057810202e4050805713b61d1a02bc08100f602e405080e7051a159400b855b002210240ec808d00ad039e3888bca8173020403d828d25ee075c91c86cb07061022050c08100f602e410180a102ae02841c1807b0ab64c3418d800904f502e60508383051a47dc104840903b202e45ca84030dca01ec2ad8a470636002484d40b980f61bf2050c07b01021d3c029c6cb0df2014a040d26d0102112c0ae855d0aaa156c38e81390636028401a8d091b5210fc2b682632305028600490ad1fee092c6788d0921ae0814201848a810315546c8811d068101ee07391f704ae01ec1c1815d026601cc05c915d0102028417089a68143095426a408180f60e0c05c915d0266064c0ae8257045a039c2ad871d027206d4358915d01d2081404082cd0afe02849cd842b048106d60398254817304cc0398255045a039c004807b02ba064c14681e9027202e2099c07b045a04cc07391f70ab60184198810905ca002432e40b9817207da03dc1930e9e277c116813301ce47dc2ad833100f60a4410c83008327064c099825708a5064e12b81930d9606d448e8068832704cc8fb873d02a60b44049806904aa064c09842d184ae07ac0344257851a0a640088352831b0a64146801125e234248fb86cb0e12490419f8907031a22d4004825685330f9c9a8866c845b322c905828c82670a640998c8b00d104ce004829901ce0bec8fb855b0dea1fc436b81330a5615542ae8745090a08b2099c29900d20a6437a828d0daa1fc42d8855b01ce04cc19486cb0706070c0b8821f049a1b5c8fb82fb0c5a0344684848d09a212e214cc6f5078e057491c40e7823201a448185c725f200ec14680170ab61c7471c88fb091e004407384030c5a358c1fa92dd00120c6c63090d91fee432c84790d321a21aac4268aac851b0b448fb838e80eb002403a422da5e2031c919807b0966058410f42059fee3e741fb90d881c70094071411982ae046207bc0c301ed065e1f982af0761)) (q (ReplayFast.packedGroup 6 0xac482180a504cd003e007890307fa003c6c9800f206a435407090d8801f435400780210dce1ba486c84cb014e0a3a010c00f005a4be4869861501f200ec7fb90d50b6e37d48b990d925e2130486880670cee019448a80211ec60fc40f84065801e01948479173017e46cc16340678fa61f444438791147216342f987210e3e039a032c00f01f200ec7fb90d501de16dc15a938d1132224c3eb8791122a1f6c7b183f1218d003e007802d80ce07fc09690ac801f03a486990bd00763fdc5a288250f22209c443802901f243546fa8615005a436406786e90baa175c51c858d0e421c7c007402d807642f47fb80f9045200b4032908f055a42b43a080cc80cb00b401d8ff7217a03e486a8b45104a1e442db80bf116605fc82190750cae0262016c5c500763fdc85e80f904522d144128791005243542db909b064a036c3778123054e0ae4075802d208616342e981f1211e42b40dc8657017e1a1c0d9806501a103a601d90bd1fee03e41148b4510561f5c01490d501d2040484d87f7054e4364792908e82033fdc86a80f9217a00ec5a288250f2203a40809043071a0ff2080d0bd005216dc2ed875b20ea033c37386570c2e436207cc1e901e701b419340e9a17a00ec7fb822900ce42b42098102807700ec85e8369094a124c86990d101d200ec1b490bd0926434425281db21a503be8b990d8807700ec86c84a7092a434c49790d08077123c01d80b081d709d411490d90572048485640e984b20772073c5d50bae003a04ac1fd012a3e72070c0d901823e7206cd09b0d2a0fa2067c695217a0da405ac0fb0dd24ef204ad09b1fee145485e404381b23d8c087908f055202d40f490d500861bbc191880110061fb444083590525010e0679043012a43547b1810f003e423c15480b505aa48ac24780e10f621e7402190c72776033c821801f211e02d408782a9091e03843d8879d0086431c42a87910f5e1fb437783590a0e0a5426c833909d9025686a908f055202d404a90bc819f435417d81cd0436088484782d7055207a406781130dde0c8c400880522e21ed400081d4819f084c82182172136423c86a81e905ae0aa4067843702261bbc1f88323218e177440040e38dfa09ea06fc0cf04f600741dc40db86ae264407d409b8c02026a068c3f5033e0aba066c0690076171c00b894306a6455412a8089091e130464e8631199e18cc48881af060e31840af83ab24aa0cc415d82e923360fbc004830c818b094c0c340c3803a30b205cc62d03d6111a025c34d00962ca2059c3190316187c2b140a98ae22cbc2a18b12814f002c07740a3801618c2050c6830a0502562da8386812700247cb405d83520172046c5490ace3b3a043c1e900da07d405240858cf20adc47f408180160bec8f98081010a021c17d83890576002485b90b30fde1bac15588b1022a0a0407c40878256021c05482fb23e6002c1ee867325864cc42038673193a002400b80f7011a171c0c7408da37e1c4a043c2fb23e602045ca4085810202a400586730d82011c8e44081802e020404285ab05f60ffa042c01705f60fb2040c2fb023501fe8c090c280c716cc103806280e307ec14340618dd20094165839910b21f4c2c888871cb1015e0e780a4809714f45914031a4ba012c01840538c8612a47cd4049802e01fc33640478022327201cc3e51bda114429f854913c500c60248060803b002c044400d816200346c14013802e216a005d1f7001601b402f8337003a00e48ea80130d5e1adc196855b008e265414b886917ba466c0528030808f00e400591f700da017c19b801d002e09f430d808d008e019c8564047a3ee002c036805f066e007401c80130de602342ad80470126014c98682310ba1014e00b827d0b4e0fec457924b0149011e8fb800b00da017c19b8013003a005c2ad889d057900e600591f700da017c19b8013002e1abc35a86b70de60cb42ad838300e2216c4e9806d006202940f1833a803b002c036805f0016004c2e291f7065a0cdc28d81610c5d00567be8fa504960aaa005c00b1b520024009800b0b8a1d0400b855b002a0074019931b008e244468481af010e0624085805309c61da4137844f0c4e00e2023c013003a002c01981af010e014c176804680a702640088302808f0bc410d403986360a2a00ec0150012004c00585c50e821cfc2ad8183003a366c12883910515007600a92dd0012004c005874123ee05840088d0925e2007400586270022004c39f87410302171400b855b04ba1b0c4fa87b90d0a1474023823f04b500761988b9500e90056009800b0b8a1cd400b91f726624964303844d132a1a1c0dd81d9003a4d92005c01323ee156c00a800b0d6e014c004803900e2015c3ff827901420dac3c34057811a004c00a803900e2174400586b7002e47dc0ef805709062e54746846d0649015e0058039002e077c94b808d0026005403885d10d6e1acc02b91f70662466c746830908da060c040810d1329020603b939b03ae3a4201cc08d0012014c009800b0d6e015c00a91f70ab64b641db809501021b8c5ca825f014e00e2040c55b23ee004c00a805700161adc0298009011a4b641db809506aa036c13c849701424a6c40e87ab010a05940408b9503a6078443084bd01d502563b0833105461b8c3ff809504f1028646c867509ee14046114097a122) (ReplayFast.packedGroup 6 0x3e92033c0671ef100be0178f6880d31e3490d404b811229ac03f8c1b17860c440258c690ab631bc4e4819d1cba179c632404b8af601a40d48fd100f60eec043804a80f73f4403d826080d3306c5e180691392483c2b1407f8012002c0b1863100fe012c0048bc3036e0b7a03fc00b03524d6417386c121d501a643a806880f70cac0de4069801631ba02ac0550112002c64e80690b8e005c0c74055802601a4645862d0b8e005c979807b063616e40f580550172027c22582a504d2087203dd2f3002601ec04a807c80f701ec036834880fb028c044407b80f603d4034407b80d218b41b240538c86014c85f4071835603f403f404b80e22b9c025835506f60dbc54792551609012e505804b162a13f4595807b0b162c1203dc0711416012c58a807b15de2b9c17f84fd1656035c27f80650746051c1968a8f01264a1c295815b00f901ee505807115ce02345828147151e020c505807115ce02345829343102e225403d804b162a1a949438e5d0629023604181ad0776012c5988a0a80f701c40258b1515ce282c1aa837b06de2a3c582852100f5020e025897e80fb01c4505804b162a25a40ce889f09fa2cac40b8895220e153c59286810d2a2b742798b1c80e30074599404b811a2cac0478b330ef625a40d284650106012c03e807110ce21c454787e1112a207c048824f26460a0c9b68225164a2c143c78af680e31504038409196660de4573408f811a2cac0478a0b0fc6257a047ca0b00ca47f4046c08d238a2a3a046d35516662b9c2c58b05028e282a03dc4ff00c901768a286fd00c9012e044800b0112012c054852b250d012e295808f26be0224047807b0a7a14ac0258ae5087a023402e81b700120a843128171012e18c40b08468811f28d403d853d02e6023c5818967012a1df429e8090812b46a407f40919f8649b456b408f96061df44b381a311e623bc23281f316560a24572817313da199440d87590c7218ec445823302da198c34d86a3149101ee04491c512da2cbc22f801280af07a402b4067911e08341008f528093168c0ca40078026055c0a8815901e24b6c00b81490182001c06e800b00f603343394007806605440ac815709ba03c404692db002e0fec1fe800703ca13041e9807300ce01e403b809b06364a0c02482af06620d8c2cf404982c2012203dc00b00ee18c403d408d82ae4952042c465001d008e0118222801b12fc00640198032077a040c153039501be37e80d480cf05440374023a4da008a032c065165a162c0338a9100ca483c596406792d62c1c0328b2d01022c5c506808508aa019c587408580120dc40d1854508761efc40b83a70f861ea408b80ac8103020459a806526aa2cb2040c96b034602ac40b88950fc2207440987c50012089c1b88625011a15240b792c70e62475c08f83990e061c0416584550f9e23fc416840b086501c60d38ec902d6050c433406580e22a44040896b08be01c4548853f0012066c04280af0f4e1efc0328144810b25ac2bd8091011e2c3c56d8a4708f902061bb88b080e301c4583800912d6002c59a83730c2101c603891f280fb1dec408407192d6117c0d2800b166a01c48b1925511ae2be2038c96b034a002c59a877b08be14f42c18871103e0bec58393711161019e25d812680cb28347e98a9080c7002c040863080b316d406d401b820a006c1b64043891e02c4126403b8b7645c443d862320e900be0888fa48043425437790b280270024007c02f002644e400980f30042436401785cb0086007461686e7007612fc868848f21aa3fdc2db8059001e3d8c1f890c7242230943ed400f8042436401785cb0086003c031801d185a1b9c1e0909b21aa3fdc2db8f9d004a01640099221218e47940f7904280c7003c7ce802121b200bc01d84bf21a202dc24790d51fee16dc02c80f927290166009800f1f3a044418b40438042436401785cb211e4534009848f00da3fdc86a800f1f3a3d8c19387c68027004c01dc02121b2243c0174013802600ec010830b21b1004e01d83fb001e3e747b181110042436401784bf21a202dc24781e921aa172c0218f371fee16dc88f9395211e107c343841d05c60a7400981d10185010e01d83fb00b206e401783d5001e3e747b181110042436426290d3097e426c111804301be482435b8585076604a48ac8a788077003c7ce802121b200bc25f90d1016e123c0f490d507e2005c0318185042a16dc01d909a80c7008486c802f097e434486384db001e3e7405b84c521a6123c86a85cb208617ec4ba868710621e343c9887b08e211bc2c7850b0a1a1f6c86586e700fa0074240403b822602ea017c3fd001e3e7485e8027086e008486c90d50b6a00bc2e6813b2136036c2f59042805f0ff40078437217a3e747fb802f211e0acc0728228805f003c04a8ff7217a10dc7ce802721aa03ec412879110561f5c1fe802121b21a1c1c69043014a1d6c44686e7083e480400e81ff0902494a010c03b005e4354374806d001e3e740108ff7059622c42e084af03d20ca41cc87d303da221c868938d072900ee7b1800f1f3a00847fb90d5005b0444257806280431a540078f9d004244e40168f63005e084486a8071208500be0078f9d0d2a426c37682c30cfd00b60078a1701c500860078f9d095e42f401383fd005e435437480fb010a2094847879101b2))) (q (q (ReplayFast.packedGroup 5 0x5f41078cc1279208e43cd90eb0f1a4e5c07684d9001a4372012cfa521ce009c1f890c90bb20094851803b19163ffa012cfa500da439c01383f1219207a481a838d1ffe411c012803f012e00f444682d309e211aa01fc02707e201b40f4903500c20a14007803f02ce3424407403f8032172c9608c2d26aa183201ecfa5206a3ffc012838d208e01b4873802707e243240f4809721222234169872d00d21f3a013cfa5218612b4013403b804a1bbc42840279f4a009c03681e90076428c28a8fff0426411c02c90e6807701b40f48fa5079a40d47ff8237058a008c85a4003a18600d47ff803b1f4a04f4001403b85b600cc98d4035818200647d290c3095a044400781dd008a00d421f8079251607141a1800b029a42d41a8803b007e24f48e2845d127500ee00c800f03ba118422f803525161d4c025403983f600ea01bc52b007100560048014806300f42134011802201f2011c009002e02240ae80550089005e6458023003202240a9815d0b12003c1f880310636342400b40238112054c0a58023043a07240f4815d000e00dc021800b00aa09548aa81c700e622f4023914d121e166403081e72506058a023c089238a008c0448153006e071c45e9155043a01541fd93bb001e047415e40238032008c51a80850112052c0a980a50392029401b825522aa071c03982e900ad008e044815d250e0064044815d000e00dc021800b00aa003c23280b300cd005e00b81b0804302246d48c8b00120574220807900e1006e06488248007170c06580028033004433940138c6200468d48013002201541f992f302c2322c9a08009008e17d2008c0890016006c00c801116be46b2008c01113560ff4319804904a9006666780550022492c00c83ee8037004402a86470716492c00cc04f027d0046979801100aa06f41f18019013a003c1da800b26821034010836b06e2115a00cc3e300aa06f4979801100323a0c234806f00fe4d0200cc08900aa06f400880190b921714097807f116100666b4801100aa363403180748023017c00b8055010e4bcc1f8801902f61d043a28011013a46a400785ff0105006600c80551b1a086a00cc087009e05d402a80870426008c1ee912501ee01ac00b801b00320f3c0288649064208ac1ba405187c632741f892f300aa065c3359201010229140a7401b87c60154043821307ba44946678c9d01ee01ac1f892f3002e49b40cb82730cd6014400d848b026a0204958408787fa0154197405f80da015402f4083817a0b3a03fc0550179011e2e38055064a0fc41ee86fb00fe11fc0238011239101fe02a806d064901ee003856080c33ffc87590e700c2) (ReplayFast.packedGroup 4 0x1bf40088001001b006400e8140800f008c03d80c6800b0044000400384d60aaa000c0031ed2001c861800107e24322000c0072186439c00690eb0dd200042ec8017091e131c26090e321ba19dc002857d001d001626d80a10a0600141f08852802f006400690eb001e005c87184a70afa012c2308585138d005e6788000801b001c00690c2800f000c7b48001003e43ac003849326f64372003c0072146005c7ff800121ce091c6e782b9128642d2003c0070001007e00b8fff0052000c7b484ab003e411c03681e921ce176c05a401f8956005c7ff80031ed20e34851824704e9005e06080008007000c01a8c8b000500368b980008007016c0338001000645cc03d822300b9001e00380330182250c0454001800200940018f688003322c7ff8fa500020b1485a80170019000601380251ffe019c8738fa51ed2007c44687d50f6a1e8401690eb0bc60004254938121c500b67ff80251ed23e9401690e6804f0094017400d804a00340e080251ed200342088002801b00947b48003001a43240128f692146439c10786ef004e48ac111916502d20192013c019001e428c87386ef004a3e947b4810f091e164c7ff8027127e118454340278032003c37e801d241200c425f90e30b0a15f401b8461150100368738fa5004a3da4851810f003e)) (q (ReplayFast.packedGroup 3 0x431485382c9003d00460db800d042240d4901859b03d200246d480011e5600640088f431f463e2c1328041007203146e3401980123dac8749049216e010401c8dc70486094c996905c802307e4412879110460ef40db800d042207a40048da90002007421f801f059209b481f90510bb6099c34c8696801b00246d480011e56322c0068093214a425c01090a1212a0a6c13b400d8022002400082fb1e56261437e800c800b0024002400b8016483c00c800e802f188c00b401980320c6200fc01901a5005e00c8a88800b001400b9381000d005e007842f0846116c86640078032003c00b8c8b000e4bcc10f40178bea) (q (ReplayFast.packedGroup 2 0x140048001003a092c0018016800b002400780070bda0012007c005091e336c00481c500a50016006800500460c92002c943000a008c03681e900560024007800d009a45540048001001a179412f827101f61bbc00d4011801a4bfc2e8400d81820044011800c802300246d480011e56322c00e80111f36) (ReplayFast.packedGroup 1 0xe8013001200043128005001a174403b91ad00060014004800b0021000e0048001003a0014006801500063d2408880168007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31064 : (runProg 6 (evenMask 217) (s31064,get4 s31064 0) p31064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h70 h72 h76 h86 h88 h90 h100 h102 h104 h108 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,(R Z7214 u88 88),(R u1 Z3 1)⟩,⟨Z983,(R Z4929 u76 76),Z983,Z983⟩,⟨(R u38 Z1873 38),Z5702,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2727 113),(R Z6386 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3797,(R Z7472 u104 104),(R u65 Z239 65)⟩,⟨(R u22 Z1195 22),(R Z5051 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2122,Z5861,Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R Z6524 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4622,Z7633,(R u79 Z550 79)⟩,⟨Z1398,Z5263,Z1398,Z1398⟩,⟨(R u44 Z2261 44),Z6122,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3125 63),(R (R Z6644 u104 104) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4811 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1530,Z5503,Z1530,Z1530⟩,⟨(R u44 Z2467 44),Z6236,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3270 63),Z7041,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z7246,(R u1 Z38 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4963 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z1926 38),Z5739,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u22 Z2768 22),Z6410,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R (R Z7509 u88 88) u116 116),(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),(R Z5104 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2145,Z5960,Z2145,Z2145⟩,⟨Z2981,Z6555,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z621 15),Z4722,(R Z7694 u116 116),(R u15 Z621 15)⟩,⟨Z1414,Z5302,Z1414,Z1414⟩,⟨Z2342,Z6154,Z2342,Z2342⟩,⟨Z3189,(R Z6691 u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z765 15),(R Z4847 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5530 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6270,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z7091 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R Z7310 u88 88),(R u1 Z91 1)⟩,⟨(R u22 Z1083 22),(R Z4989 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2016,Z5826,Z2016,Z2016⟩,⟨(R u63 Z2826 63),Z6448,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3984 u72 72),(R (R Z7528 u88 88) u116 116),(R u65 Z441 65)⟩,⟨Z1303,Z5170,Z1303,Z1303⟩,⟨Z2171,Z5990,Z2171,Z2171⟩,⟨(R Z3014 u90 90),Z6579,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z694,(R (R Z4750 u72 72) u76 76),(R (R Z7831 u104 104) u116 116),Z694⟩,⟨Z1470,(R Z5428 u90 90),Z1470,Z1470⟩,⟨Z2364,(R Z6180 u88 88),Z2364,Z2364⟩,⟨Z3221,Z6712,Z3221,Z3221⟩⟩,⟨⟨(R u22 Z875 22),(R Z4882 u72 72),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5568 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z6310,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,Z7136,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3741,Z7421,(R Z164 u36 36)⟩,⟨Z1174,(R Z5034 u76 76),Z1174,Z1174⟩,⟨(R u38 Z2046 38),Z5842,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2878,Z6486,Z2878,Z2878⟩⟩,⟨⟨Z483,(R Z4061 u76 76),(R (R Z7561 u88 88) u116 116),Z483⟩,⟨Z1367,(R Z5224 u90 90),Z1367,Z1367⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6607,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4777 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1506,Z5462,Z1506,Z1506⟩,⟨(R Z2396 u102 102),(R Z6208 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3253 127),(R Z6795 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z965,(R Z4899 u72 72),Z965,Z965⟩,⟨(R Z1789 u36 36),Z5604,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6358 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3528,Z7193,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z7226,(R u65 Z19 65)⟩,⟨Z987,(R Z4933 u76 76),Z987,Z987⟩,⟨Z1886,Z5707,Z1886,Z1886⟩,⟨(R u113 Z2738 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R (R (R u70 Z297 70) u72 72) u86 86) u102 102),Z3826,(R Z7490 u88 88),(R (R (R (R u70 Z297 70) u72 72) u86 86) u102 102)⟩,⟨Z1202,(R Z5055 u76 76),Z1202,Z1202⟩,⟨Z2133,Z5867,Z2133,Z2133⟩,⟨(R u113 Z2952 113),Z6530,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4636,(R Z7640 u116 116),(R u79 Z557 79)⟩,⟨Z1402,Z5267,Z1402,Z1402⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6130,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3140 63),Z6659,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4818 u72 72) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5507,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6244,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨(R u63 Z3274 63),Z7052,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,Z7256,(R u1 Z45 1)⟩,⟨Z1037,(R (R Z4968 u76 76) u90 90),Z1037,Z1037⟩,⟨(R u38 Z1932 38),Z5750,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2790,Z6415,Z2790,Z2790⟩⟩,⟨⟨(R Z374 u6 6),Z3875,(R Z7513 u88 88),(R Z374 u6 6)⟩,⟨Z1291,(R Z5112 u90 90),Z1291,Z1291⟩,⟨(R u44 Z2149 44),Z5966,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2989,(R Z6560 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4736 u72 72) u76 76),(R (R Z7715 u104 104) u116 116),(R u79 Z646 79)⟩,⟨Z1429,Z5306,Z1429,Z1429⟩,⟨Z2347,(R Z6159 u116 116),Z2347,Z2347⟩,⟨Z3197,Z6696,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z787 79),(R Z4853 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1628,(R Z5538 u90 90),Z1628,Z1628⟩,⟨(R u113 Z2533 113),(R Z6282 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7096,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,(R Z7319 u88 88),(R u65 Z115 65)⟩,⟨(R u22 Z1091 22),(R Z5000 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R Z2025 u104 104),Z5830,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2841 127),Z6456,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4008 u72 72),(R Z7537 u88 88),(R u65 Z450 65)⟩,⟨Z1307,Z5179,Z1307,Z1307⟩,⟨Z2181,Z5998,Z2181,Z2181⟩,⟨Z3018,Z6588,Z3018,Z3018⟩⟩,⟨⟨(R u70 Z702 70),(R Z4757 u72 72),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1480,Z5439,Z1480,Z1480⟩,⟨(R u38 Z2368 38),Z6188,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3225 u128 128),(R Z6750 u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4886 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5577 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2574 113),Z6316,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3460,Z7172,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3760,Z7430,(R u100 Z177 100)⟩,⟨(R Z1180 u88 88),(R Z5038 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2084,Z5847,Z2084,Z2084⟩,⟨Z2885,Z6494,Z2885,Z2885⟩⟩,⟨⟨Z503,(R Z4112 u76 76),(R (R Z7565 u88 88) u116 116),Z503⟩,⟨Z1375,Z5236,Z1375,Z1375⟩,⟨(R Z2238 u108 108),Z6028,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3085 44),(R Z6618 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4781 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1510,Z5484,Z1510,Z1510⟩,⟨Z2401,Z6218,Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R Z6804 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z970,(R Z4903 u72 72),Z970,Z970⟩,⟨(R u100 Z1799 100),Z5630,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2645 u116 116),(R Z6364 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3539,(R Z7199 u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z7236,(R u65 Z24 65)⟩,⟨Z998,(R (R Z4952 u76 76) u90 90),Z998,Z998⟩,⟨Z1913,Z5728,Z1913,Z1913⟩,⟨(R u113 Z2745 113),(R Z6396 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3842,(R Z7499 u88 88),(R u15 Z309 15)⟩,⟨Z1242,Z5071,Z1242,Z1242⟩,⟨(R u44 Z2137 44),Z5871,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2958 113),Z6536,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4650,(R (R Z7670 u104 104) u116 116),(R u44 Z580 44)⟩,⟨Z1406,Z5292,Z1406,Z1406⟩,⟨Z2305,Z6135,Z2305,Z2305⟩,⟨(R u127 Z3154 127),(R Z6664 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4824 u72 72) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5517 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2515 49),Z6252,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,Z7071,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R Z7276 u104 104),(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),(R (R Z4975 u76 76) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z1941 38),Z5818,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6426,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z379 u6 6),Z3880,(R Z7518 u88 88),(R Z379 u6 6)⟩,⟨Z1295,Z5137,Z1295,Z1295⟩,⟨Z2153,(R Z5974 u88 88),Z2153,Z2153⟩,⟨Z2994,Z6566,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4740 u72 72) u76 76),(R Z7730 u116 116),(R u79 Z657 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5310,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2352,Z6164,Z2352,Z2352⟩,⟨Z3202,(R Z6702 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4857 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1644,(R Z5559 u90 90),Z1644,Z1644⟩,⟨(R u49 Z2542 49),Z6288,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,Z7107,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R Z7400 u88 88),(R u65 Z126 65)⟩,⟨(R u22 (R Z1102 u6 6) 22),(R Z5008 u76 76),(R u22 (R Z1102 u6 6) 22),(R u22 (R Z1102 u6 6) 22)⟩,⟨(R u38 Z2032 38),Z5834,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2850 127),(R Z6466 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z465,(R Z4036 u72 72),(R (R Z7546 u88 88) u104 104),Z465⟩,⟨Z1311,Z5210,Z1311,Z1311⟩,⟨(R Z2185 u108 108),Z6007,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3037 63),Z6594,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4766 u72 72),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1497,Z5451,Z1497,Z1497⟩,⟨Z2380,Z6195,Z2380,Z2380⟩,⟨(R u63 Z3232 63),(R Z6761 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z939,(R Z4890 u72 72),Z939,Z939⟩,⟨(R Z1736 u36 36),(R Z5581 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2593 u116 116),Z6336,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3489,(R Z7181 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3764,Z7435,(R u1 Z213 1)⟩,⟨(R u22 Z1185 22),(R Z5042 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2107,Z5853,Z2107,Z2107⟩,⟨(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),Z6500,(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4238,Z7576,(R (R Z509 u76 76) u90 90)⟩,⟨Z1387,Z5245,Z1387,Z1387⟩,⟨(R u44 Z2245 44),Z6106,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3093,Z6623,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z737 15),(R Z4800 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u22 Z1514 22),Z5490,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6223 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6826 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z974,(R Z4916 u76 76),Z974,Z974⟩,⟨(R u100 Z1848 100),Z5648,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2670 u36 36),(R Z6371 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3563,(R Z7204 u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,Z7240,(R u65 Z31 65)⟩,⟨(R Z1017 u88 88),(R Z4958 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z1920 u102 102),Z5734,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u22 Z2757 22),Z6402,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3849,(R Z7504 u88 88),(R u79 Z340 79)⟩,⟨Z1274,Z5098,Z1274,Z1274⟩,⟨Z2141,Z5911,Z2141,Z2141⟩,⟨Z2969,(R Z6544 u104 104),Z2969,Z2969⟩⟩,⟨⟨Z586,Z4680,(R Z7685 u116 116),Z586⟩,⟨Z1410,Z5297,Z1410,Z1410⟩,⟨Z2328,(R Z6144 u104 104),Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z6670,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4836 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5524 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6258,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3335,(R Z7084 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,Z7292,(R u65 Z69 65)⟩,⟨(R u22 Z1077 22),(R Z4980 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1998,Z5822,Z1998,Z1998⟩,⟨(R u63 Z2808 63),(R Z6440 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R Z7522 u88 88),(R u1 Z426 1)⟩,⟨Z1299,Z5166,Z1299,Z1299⟩,⟨Z2167,Z5982,Z2167,Z2167⟩,⟨Z3005,Z6571,Z3005,Z3005⟩⟩,⟨⟨Z671,(R (R Z4746 u72 72) u76 76),Z7758,Z671⟩,⟨Z1447,(R Z5419 u90 90),Z1447,Z1447⟩,⟨Z2358,Z6170,Z2358,Z2358⟩,⟨Z3210,(R Z6707 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4878 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5563 u90 90),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2546 49),Z6298,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,Z7126,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3730,(R (R Z7408 u88 88) u116 116),(R u65 Z130 65)⟩,⟨Z1151,(R Z5030 u76 76),Z1151,Z1151⟩,⟨Z2039,Z5838,Z2039,Z2039⟩,⟨Z2860,Z6478,Z2860,Z2860⟩⟩,⟨⟨Z476,(R Z4040 u72 72),(R (R Z7551 u88 88) u104 104),Z476⟩,⟨Z1362,Z5219,Z1362,Z1362⟩,⟨Z2189,Z6016,Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z6599,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4771 u72 72),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u22 Z1502 22),Z5457,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2387,Z6202,Z2387,Z2387⟩,⟨(R u63 Z3238 63),Z6777,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z950,(R Z4895 u72 72),Z950,Z950⟩,⟨(R Z1763 u102 102),(R Z5585 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2597 49),(R Z6350 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z7188 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3774,Z7442,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1191,(R Z5047 u76 76),Z1191,Z1191⟩,⟨Z2113,Z5857,Z2113,Z2113⟩,⟨(R u49 Z2921 49),Z6518,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4356,Z7587,(R u15 Z518 15)⟩,⟨Z1393,Z5256,Z1393,Z1393⟩,⟨(R u44 Z2252 44),(R Z6114 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6628,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4806 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u22 Z1518 22),Z5495,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6228,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6881 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z979,(R (R Z4923 u76 76) u90 90),Z979,Z979⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5683,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2700,(R (R Z6375 u88 88) u104 104),Z2700,Z2700⟩,⟨Z3574,(R Z7209 u88 88),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,Z7215,(R u1 Z5 1)⟩,⟨Z984,(R Z4930 u76 76),Z984,Z984⟩,⟨(R u38 Z1874 38),Z5704,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2731 113),(R Z6387 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R (R u70 Z294 70) u72 72) u86 86),Z3799,(R Z7486 u116 116),(R (R (R u70 Z294 70) u72 72) u86 86)⟩,⟨(R u22 Z1196 22),(R Z5052 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2125,Z5863,Z2125,Z2125⟩,⟨(R u113 Z2943 113),Z6526,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4626,Z7635,(R u79 Z551 79)⟩,⟨Z1399,Z5264,Z1399,Z1399⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6123,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3126 63),(R Z6648 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4812 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1536,Z5504,Z1536,Z1536⟩,⟨Z2478,(R Z6238 u88 88),Z2478,Z2478⟩,⟨(R u63 Z3271 63),Z7042,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,Z7247,(R u1 Z39 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4964 u76 76),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u38 Z1927 38),Z5741,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 (R u22 Z2769 22) 38),Z6411,(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩⟩,⟨⟨(R Z349 u72 72),Z3868,(R Z7510 u88 88),(R Z349 u72 72)⟩,⟨Z1287,(R Z5107 u90 90),Z1287,Z1287⟩,⟨Z2146,Z5962,Z2146,Z2146⟩,⟨Z2983,Z6556,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z622 15),Z4724,Z7695,(R u15 Z622 15)⟩,⟨Z1418,Z5303,Z1418,Z1418⟩,⟨Z2343,Z6155,Z2343,Z2343⟩,⟨Z3194,(R Z6692 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z766 15),(R Z4848 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1606,(R Z5531 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6272,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R (R Z7092 u88 88) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R (R Z7313 u88 88) u104 104),(R u1 Z92 1)⟩,⟨(R u22 Z1085 22),(R Z4995 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2019,Z5827,Z2019,Z2019⟩,⟨(R u127 Z2834 127),Z6450,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3990 u72 72),(R Z7529 u88 88),(R u65 Z446 65)⟩,⟨Z1304,Z5172,Z1304,Z1304⟩,⟨Z2172,Z5992,Z2172,Z2172⟩,⟨(R Z3015 u90 90),Z6580,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4751 u72 72),Z7839,(R Z695 u6 6)⟩,⟨Z1471,(R Z5429 u90 90),Z1471,Z1471⟩,⟨(R u38 Z2365 38),Z6182,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3222,(R Z6734 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z888,(R Z4883 u72 72),Z888,Z888⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5569 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z6311,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3455,(R Z7157 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3756,Z7423,(R Z165 u36 36)⟩,⟨(R Z1176 u88 88),(R Z5035 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2050,Z5843,Z2050,Z2050⟩,⟨Z2882,Z6488,Z2882,Z2882⟩⟩,⟨⟨Z484,(R Z4063 u76 76),(R Z7562 u88 88),Z484⟩,⟨Z1369,(R Z5229 u90 90),Z1369,Z1369⟩,⟨Z2235,Z6023,Z2235,Z2235⟩,⟨(R u127 Z3063 127),Z6608,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4778 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1507,Z5463,Z1507,Z1507⟩,⟨Z2397,Z6210,Z2397,Z2397⟩,⟨(R u127 Z3254 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z966,(R Z4900 u72 72),Z966,Z966⟩,⟨(R u100 Z1796 100),Z5605,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2634 113),(R Z6360 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3531,Z7194,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7227,(R u65 Z20 65)⟩,⟨Z988,(R Z4934 u76 76),Z988,Z988⟩,⟨Z1897,Z5725,Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R (R Z6392 u88 88) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z3829,(R Z7491 u88 88),(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨Z1235,(R Z5056 u76 76),Z1235,Z1235⟩,⟨Z2134,Z5868,Z2134,Z2134⟩,⟨(R u113 Z2953 113),Z6532,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4642,Z7641,(R Z562 u76 76)⟩,⟨Z1403,Z5288,Z1403,Z1403⟩,⟨Z2295,Z6131,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6660,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4819 u72 72) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1549 u90 90),Z5508,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6246,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3317,(R Z7054 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3641,Z7263,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1063,(R (R Z4972 u76 76) u90 90),Z1063,Z1063⟩,⟨(R u38 Z1935 38),Z5751,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2800 u102 102),Z6416,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z375 u6 6),Z3876,(R Z7514 u88 88),(R Z375 u6 6)⟩,⟨Z1292,(R Z5113 u90 90),Z1292,Z1292⟩,⟨(R u44 Z2150 44),Z5968,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2990,Z6562,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4737 u72 72) u76 76) u90 90),(R Z7716 u104 104),(R u79 Z647 79)⟩,⟨Z1438,Z5307,Z1438,Z1438⟩,⟨Z2348,(R Z6160 u116 116),Z2348,Z2348⟩,⟨Z3199,Z6698,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z788 79),(R Z4854 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1629,(R Z5539 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2534 113),(R Z6283 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R Z7100 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,Z7341,(R u65 Z116 65)⟩,⟨(R u22 Z1094 22),(R Z5001 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2027 u104 104),Z5831,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),Z6458,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4022 u72 72),(R (R Z7539 u88 88) u104 104),(R u65 Z452 65)⟩,⟨Z1308,Z5190,Z1308,Z1308⟩,⟨Z2182,Z6000,Z2182,Z2182⟩,⟨(R u63 Z3025 63),(R Z6590 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4760 u72 72),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1481,Z5440,Z1481,Z1481⟩,⟨Z2375,Z6190,Z2375,Z2375⟩,⟨(R Z3226 u128 128),Z6752,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4887 u72 72),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5578 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6320,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,Z7173,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3761,Z7432,(R u100 Z183 100)⟩,⟨Z1181,(R Z5039 u76 76),Z1181,Z1181⟩,⟨Z2095,Z5848,Z2095,Z2095⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z6495,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4158,(R Z7566 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1376,Z5241,Z1376,Z1376⟩,⟨(R Z2240 u108 108),Z6102,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3086,(R Z6619 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z732 15),(R Z4782 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u22 Z1511 22),Z5486,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6219,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6805 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z971,(R Z4904 u76 76),Z971,Z971⟩,⟨(R u100 Z1800 100),Z5636,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2656,(R Z6366 u88 88),Z2656,Z2656⟩,⟨Z3540,Z7200,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7237,(R u65 Z25 65)⟩,⟨Z999,(R Z4953 u76 76),Z999,Z999⟩,⟨Z1917,Z5729,Z1917,Z1917⟩,⟨Z2750,(R Z6398 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z315 15),Z3843,(R Z7500 u88 88),(R u15 Z315 15)⟩,⟨Z1259,(R Z5088 u90 90),Z1259,Z1259⟩,⟨(R u44 Z2138 44),Z5872,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2961,Z6538,Z2961,Z2961⟩⟩,⟨⟨(R u44 Z581 44),Z4658,(R Z7672 u104 104),(R u44 Z581 44)⟩,⟨Z1407,Z5294,Z1407,Z1407⟩,⟨Z2318,Z6136,Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z6666,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4831 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5518 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2516 49),Z6254,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3324,Z7080,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3649,(R Z7277 u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1072 u86 86),(R (R Z4976 u76 76) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 (R Z1949 u6 6) 38),Z5819,(R u38 (R Z1949 u6 6) 38),(R u38 (R Z1949 u6 6) 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6428,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z406,Z3881,(R (R Z7519 u88 88) u116 116),Z406⟩,⟨Z1296,Z5142,Z1296,Z1296⟩,⟨Z2154,(R Z5976 u88 88),Z2154,Z2154⟩,⟨Z2997,Z6567,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4743 u72 72) u76 76),(R Z7731 u116 116),(R u79 Z658 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5311,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2353 38),Z6166,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3203,(R Z6703 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4858 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1653 u88 88),(R Z5560 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2543 49),Z6290,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z7111 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R Z7401 u88 88),(R u65 Z127 65)⟩,⟨Z1129,(R Z5009 u76 76),Z1129,Z1129⟩,⟨(R u38 Z2033 38),Z5835,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2852 127),(R Z6468 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z471,(R Z4037 u72 72),(R (R Z7548 u88 88) u104 104),Z471⟩,⟨Z1314,Z5211,Z1314,Z1314⟩,⟨(R Z2186 u108 108),Z6008,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3045 127),Z6595,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4767 u72 72),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1499,Z5452,Z1499,Z1499⟩,⟨Z2381,Z6196,Z2381,Z2381⟩,⟨(R u63 Z3233 63),Z6762,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z940,(R Z4892 u72 72),Z940,Z940⟩,⟨(R u100 Z1752 100),(R Z5582 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2594,(R Z6340 u116 116),Z2594,Z2594⟩,⟨Z3493,(R Z7185 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3765,Z7436,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u22 Z1186 22),(R Z5043 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2108,Z5854,Z2108,Z2108⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),Z6504,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z510 u90 90),Z4239,Z7577,(R Z510 u90 90)⟩,⟨Z1389,Z5246,Z1389,Z1389⟩,⟨(R u44 Z2246 44),Z6108,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3101,Z6624,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z739 15),(R Z4801 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u22 Z1515 22),Z5491,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6224 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3262 127),Z6827,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z976,(R Z4917 u76 76),Z976,Z976⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5650,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R Z2671 u36 36),(R Z6372 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3564,(R Z7205 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3617,(R Z7241 u104 104),(R u65 Z34 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4959 u76 76),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z1922 u102 102),Z5735,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2761 38),Z6404,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,(R (R Z7505 u88 88) u104 104),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z5099,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2142,Z5918,Z2142,Z2142⟩,⟨Z2972,Z6546,Z2972,Z2972⟩⟩,⟨⟨Z618,Z4690,Z7687,Z618⟩,⟨Z1411,Z5299,Z1411,Z1411⟩,⟨Z2329,Z6146,Z2329,Z2329⟩,⟨Z3175,Z6671,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z762 15),(R Z4842 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5525 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6260,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R Z7085 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,Z7296,(R u65 Z70 65)⟩,⟨(R u22 Z1078 22),(R Z4984 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2001,Z5823,Z2001,Z2001⟩,⟨(R u63 Z2811 63),Z6442,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3974 u72 72) u76 76),(R Z7523 u88 88),(R u65 Z434 65)⟩,⟨Z1300,Z5167,Z1300,Z1300⟩,⟨Z2168,Z5984,Z2168,Z2168⟩,⟨Z3008,Z6572,Z3008,Z3008⟩⟩,⟨⟨Z690,(R (R Z4747 u72 72) u76 76),(R Z7767 u116 116),Z690⟩,⟨Z1452,(R Z5420 u90 90),Z1452,Z1452⟩,⟨(R u38 Z2359 38),Z6172,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3211,(R Z6708 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4879 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5564 u90 90),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2547 49),Z6302,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,Z7127,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3732,(R Z7409 u88 88),Z141⟩,⟨Z1153,(R Z5031 u76 76),Z1153,Z1153⟩,⟨Z2040,Z5839,Z2040,Z2040⟩,⟨Z2871,Z6480,Z2871,Z2871⟩⟩,⟨⟨Z478,(R Z4042 u72 72),(R Z7553 u88 88),Z478⟩,⟨Z1363,Z5220,Z1363,Z1363⟩,⟨(R u44 Z2191 44),(R Z6018 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3056 127),Z6600,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z716,(R Z4772 u72 72),Z716,Z716⟩,⟨Z1503,Z5459,Z1503,Z1503⟩,⟨Z2390,Z6203,Z2390,Z2390⟩,⟨(R u63 Z3239 63),Z6782,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z951,(R Z4896 u72 72),Z951,Z951⟩,⟨Z1765,(R Z5586 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R Z6352 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z7190,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3793,Z7451,(R u65 Z232 65)⟩,⟨Z1192,(R Z5048 u76 76),Z1192,Z1192⟩,⟨Z2115,Z5858,Z2115,Z2115⟩,⟨(R u49 Z2929 49),Z6519,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z519 15),Z4522,(R Z7617 u104 104),(R u15 Z519 15)⟩,⟨Z1394,Z5260,Z1394,Z1394⟩,⟨(R u44 Z2254 44),(R Z6116 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z6632 u104 104),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4808 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1519,Z5497,Z1519,Z1519⟩,⟨Z2454,Z6230,Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z7038,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z980,(R Z4924 u76 76),Z980,Z980⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5688,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2706 49),(R (R Z6376 u88 88) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,(R Z7211 u88 88),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,Z7216,(R u1 Z9 1)⟩,⟨Z985,(R Z4931 u76 76),Z985,Z985⟩,⟨(R u38 Z1879 38),Z5705,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2732 113),(R Z6388 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z3800,Z7488,(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨(R u22 Z1197 22),(R Z5053 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2130,Z5864,Z2130,Z2130⟩,⟨(R u113 Z2946 113),Z6527,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4630,(R Z7636 u104 104),(R u79 Z555 79)⟩,⟨Z1400,Z5265,Z1400,Z1400⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6124,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3127 63),(R Z6652 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4813 u72 72) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1542,Z5505,Z1542,Z1542⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6240 u88 88),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨(R u63 Z3272 63),(R Z7046 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R Z7254 u116 116),(R u1 Z43 1)⟩,⟨Z1023,(R Z4965 u76 76),Z1023,Z1023⟩,⟨(R u38 Z1929 38),Z5747,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 (R u22 Z2773 22) 38),Z6412,(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩⟩,⟨⟨Z359,Z3873,(R Z7511 u88 88),Z359⟩,⟨Z1289,(R Z5109 u90 90),Z1289,Z1289⟩,⟨(R u44 Z2147 44),Z5963,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2984,(R Z6558 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4733 u72 72) u76 76),Z7708,(R u15 Z634 15)⟩,⟨Z1425,Z5304,Z1425,Z1425⟩,⟨Z2344,Z6156,Z2344,Z2344⟩,⟨Z3195,Z6694,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z767 15),(R Z4851 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1617,(R Z5535 u90 90),Z1617,Z1617⟩,⟨(R u113 Z2531 113),Z6278,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z7093 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R (R Z7317 u88 88) u116 116),(R u1 Z100 1)⟩,⟨(R u22 Z1087 22),(R Z4996 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2022,Z5828,Z2022,Z2022⟩,⟨(R u127 Z2837 127),Z6452,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3992 u72 72),(R Z7530 u88 88),(R u65 Z447 65)⟩,⟨Z1305,Z5175,Z1305,Z1305⟩,⟨Z2179,Z5994,Z2179,Z2179⟩,⟨(R Z3016 u90 90),Z6586,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4753 u72 72),(R Z7852 u116 116),(R Z696 u6 6)⟩,⟨Z1478,(R Z5430 u90 90),Z1478,Z1478⟩,⟨(R u38 Z2366 38),Z6184,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3223,Z6748,Z3223,Z3223⟩⟩,⟨⟨Z906,(R Z4884 u72 72),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5572 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),Z6312,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,Z7159,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3758,Z7424,(R Z166 u36 36)⟩,⟨(R Z1177 u88 88),(R Z5036 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2055 u36 36),Z5844,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2883,Z6490,Z2883,Z2883⟩⟩,⟨⟨Z485,(R Z4090 u76 76),(R Z7563 u88 88),Z485⟩,⟨Z1370,(R Z5231 u90 90),Z1370,Z1370⟩,⟨(R Z2236 u108 108),Z6026,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3068,Z6615,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z728 15),(R Z4779 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u22 Z1508 22),Z5481,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2398 u102 102),Z6211,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3255 127),(R Z6802 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z967,(R Z4901 u72 72),Z967,Z967⟩,⟨(R u100 Z1797 100),Z5606,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2635 113),(R Z6362 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R Z7195 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z7231 u104 104),(R u65 Z21 65)⟩,⟨Z989,(R Z4935 u76 76),Z989,Z989⟩,⟨Z1911,Z5726,Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R Z6394 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R (R (R u70 Z299 70) u72 72) u86 86) u102 102),Z3830,(R Z7492 u88 88),(R (R (R (R u70 Z299 70) u72 72) u86 86) u102 102)⟩,⟨Z1236,Z5069,Z1236,Z1236⟩,⟨Z2135,Z5869,Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z6534,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u44 Z569 44),Z4646,Z7642,(R u44 Z569 44)⟩,⟨Z1404,Z5289,Z1404,Z1404⟩,⟨Z2300,Z6132,Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z6662 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4822 u72 72) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1550 u86 86),(R Z5510 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2509 49),Z6248,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z7068 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,Z7270,(R u65 Z63 65)⟩,⟨Z1069,(R (R Z4973 u76 76) u90 90),Z1069,Z1069⟩,⟨(R u38 Z1936 38),Z5752,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2801 u86 86),Z6420,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z376 u6 6),Z3878,(R (R Z7515 u88 88) u104 104),(R Z376 u6 6)⟩,⟨Z1293,(R Z5114 u90 90),Z1293,Z1293⟩,⟨(R u44 Z2151 44),Z5970,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2991,Z6563,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4738 u72 72) u76 76),(R Z7717 u104 104),(R u79 Z648 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5308,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u38 Z2350 38),Z6162,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3200,Z6699,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z794 79),(R Z4855 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1630,(R Z5540 u90 90),Z1630,Z1630⟩,⟨(R u113 Z2540 113),(R Z6284 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,Z7105,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,Z7351,(R u65 Z117 65)⟩,⟨(R u22 Z1098 22),(R Z5005 u76 76),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z2028 u104 104),Z5832,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),Z6460,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,(R Z4024 u72 72),(R Z7542 u88 88),Z455⟩,⟨Z1309,Z5191,Z1309,Z1309⟩,⟨(R Z2183 u108 108),(R Z6004 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3031 63),(R Z6591 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4764 u72 72),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1494,Z5447,Z1494,Z1494⟩,⟨Z2377,Z6192,Z2377,Z2377⟩,⟨(R Z3227 u128 128),Z6753,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z917,(R Z4888 u72 72),Z917,Z917⟩,⟨Z1712,(R Z5579 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2576 113),(R Z6324 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3467,(R Z7174 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3762,Z7433,(R (R Z188 u72 72) u76 76)⟩,⟨(R u22 Z1183 22),(R Z5040 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2104,Z5850,Z2104,Z2104⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6496,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R Z507 u76 76),Z4230,Z7567,(R Z507 u76 76)⟩,⟨Z1377,Z5243,Z1377,Z1377⟩,⟨Z2241,Z6103,Z2241,Z2241⟩,⟨(R u44 Z3087 44),(R Z6620 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4783 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1512,Z5488,Z1512,Z1512⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6220,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z6818,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z972,(R Z4906 u76 76),Z972,Z972⟩,⟨Z1808,Z5639,Z1808,Z1808⟩,⟨Z2665,(R Z6368 u88 88),Z2665,Z2665⟩,⟨Z3553,(R Z7202 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z7238,(R u65 Z28 65)⟩,⟨Z1004,(R Z4954 u76 76),Z1004,Z1004⟩,⟨(R Z1918 u102 102),Z5730,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,(R Z6399 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z318 15),Z3847,(R Z7501 u88 88),(R u15 Z318 15)⟩,⟨Z1260,Z5091,Z1260,Z1260⟩,⟨(R u44 Z2139 44),Z5874,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2965,Z6539,Z2965,Z2965⟩⟩,⟨⟨(R u44 Z584 44),Z4665,Z7676,(R u44 Z584 44)⟩,⟨Z1408,Z5295,Z1408,Z1408⟩,⟨Z2319,Z6139,Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z6667,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4834 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5519 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2517 49),Z6255,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3327,(R Z7082 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3651,(R Z7290 u116 116),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1074 u86 86),(R (R Z4977 u76 76) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1977,Z5820,Z1977,Z1977⟩,⟨(R (R Z2805 u86 86) u102 102),Z6436,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R Z7520 u88 88),(R u1 Z414 1)⟩,⟨Z1297,Z5147,Z1297,Z1297⟩,⟨Z2155,Z5978,Z2155,Z2155⟩,⟨Z3002,Z6568,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4744 u72 72) u76 76),Z7732,(R u79 Z659 79)⟩,⟨(R Z1445 u76 76),Z5312,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u38 Z2356 38),Z6167,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3208,(R Z6704 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4876 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5561 u90 90),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2544 49),Z6292,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,Z7116,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3726,(R (R Z7404 u88 88) u104 104),(R u65 Z128 65)⟩,⟨Z1130,(R Z5010 u76 76),Z1130,Z1130⟩,⟨(R u38 Z2034 38),Z5836,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2855,Z6470,Z2855,Z2855⟩⟩,⟨⟨Z472,(R Z4038 u72 72),(R (R (R Z7549 u88 88) u104 104) u116 116),Z472⟩,⟨Z1341,Z5215,Z1341,Z1341⟩,⟨Z2187,Z6014,Z2187,Z2187⟩,⟨(R u127 Z3049 127),Z6596,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4769 u72 72),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1500,Z5453,Z1500,Z1500⟩,⟨Z2384,Z6198,Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R Z6765 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z941,(R Z4893 u72 72),Z941,Z941⟩,⟨(R u100 Z1753 100),(R Z5583 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2595 49),Z6346,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,Z7186,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3767,(R Z7437 u104 104),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1187,(R Z5044 u76 76),Z1187,Z1187⟩,⟨Z2110,Z5855,Z2110,Z2110⟩,⟨Z2912,Z6510,Z2912,Z2912⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4341,(R Z7581 u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨Z1390,Z5254,Z1390,Z1390⟩,⟨(R u44 Z2248 44),Z6110,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6626,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4802 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1516,Z5492,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6226,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R u127 Z3263 127) u128 128),Z6837,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z977,(R Z4920 u76 76),Z977,Z977⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5656,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R Z2672 u36 36),(R (R Z6373 u88 88) u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3566,(R Z7206 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3618,Z7244,Z35⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4960 u76 76),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1923,Z5736,Z1923,Z1923⟩,⟨(R u22 Z2766 22),Z6406,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3858,(R Z7506 u88 88),(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),Z5100,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2143,(R Z5942 u116 116),Z2143,Z2143⟩,⟨Z2977,Z6547,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z619 15),Z4694,Z7689,(R u15 Z619 15)⟩,⟨Z1412,Z5300,Z1412,Z1412⟩,⟨Z2338,Z6147,Z2338,Z2338⟩,⟨Z3177,Z6672,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z763 15),(R Z4845 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5527 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6264,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R (R Z7088 u88 88) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,Z7305,(R u65 Z71 65)⟩,⟨(R u22 Z1080 22),(R Z4987 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2002,Z5824,Z2002,Z2002⟩,⟨(R u63 Z2814 63),Z6444,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3976 u72 72) u76 76),(R (R Z7524 u88 88) u104 104),(R u65 Z437 65)⟩,⟨Z1301,Z5168,Z1301,Z1301⟩,⟨Z2169,Z5986,Z2169,Z2169⟩,⟨Z3012,(R Z6576 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4748 u72 72) u76 76),Z7768,(R Z692 u6 6)⟩,⟨Z1468,(R Z5424 u90 90),Z1468,Z1468⟩,⟨(R u38 Z2362 38),Z6174,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3212,Z6710,Z3212,Z3212⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4880 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5566 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z6306,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,Z7131,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z3735,(R Z7410 u88 88),Z158⟩,⟨Z1167,(R Z5032 u76 76),Z1167,Z1167⟩,⟨(R u38 Z2044 38),Z5840,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2872,(R Z6482 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z481,(R Z4044 u72 72),(R Z7555 u88 88),Z481⟩,⟨Z1364,Z5221,Z1364,Z1364⟩,⟨Z2215,(R Z6019 u116 116),Z2215,Z2215⟩,⟨(R u127 Z3057 127),(R Z6604 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4773 u72 72),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1504,Z5460,Z1504,Z1504⟩,⟨Z2393,Z6204,Z2393,Z2393⟩,⟨(R u63 Z3241 63),Z6791,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z952,(R Z4897 u72 72),Z952,Z952⟩,⟨(R Z1786 u36 36),Z5591,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6354 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z7191,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3794,Z7466,(R u65 Z233 65)⟩,⟨(R u22 Z1193 22),(R Z5049 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2116,Z5859,Z2116,Z2116⟩,⟨(R u49 Z2930 49),Z6520,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z524 15),Z4542,Z7628,(R u15 Z524 15)⟩,⟨Z1395,Z5261,Z1395,Z1395⟩,⟨(R u44 Z2255 44),Z6118,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6640 u104 104),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4809 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u22 Z1520 22),Z5499,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u44 Z2465 44),Z6231,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3268 63),(R Z7039 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z981,(R Z4925 u76 76),Z981,Z981⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z5694,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2707 49),(R Z6378 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,(R (R Z7212 u88 88) u116 116),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7220 u104 104),(R u1 Z18 1)⟩,⟨Z986,(R Z4932 u76 76),Z986,Z986⟩,⟨Z1885,Z5706,Z1885,Z1885⟩,⟨(R u113 Z2733 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102),Z3823,(R Z7489 u88 88),(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102)⟩,⟨(R u22 Z1198 22),(R Z5054 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2131,Z5866,Z2131,Z2131⟩,⟨(R u113 Z2947 113),Z6528,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4634,Z7639,(R u79 Z556 79)⟩,⟨Z1401,Z5266,Z1401,Z1401⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6128,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3128 63),Z6658,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4815 u72 72) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5506,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6242,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R u63 Z3273 63),Z7051,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,Z7255,(R u1 Z44 1)⟩,⟨(R u22 Z1025 22),(R (R Z4966 u76 76) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u38 Z1930 38),Z5748,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2781,Z6414,Z2781,Z2781⟩⟩,⟨⟨Z372,Z3874,(R Z7512 u88 88),Z372⟩,⟨Z1290,(R Z5111 u90 90),Z1290,Z1290⟩,⟨(R u44 Z2148 44),Z5964,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2986,(R Z6559 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4734 u72 72) u76 76),Z7710,(R u79 Z645 79)⟩,⟨Z1427,Z5305,Z1427,Z1427⟩,⟨Z2345,(R Z6158 u116 116),Z2345,Z2345⟩,⟨Z3196,Z6695,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z768 15),(R Z4852 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1627,(R Z5536 u90 90),Z1627,Z1627⟩,⟨(R u113 Z2532 113),Z6280,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,(R Z7094 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,(R Z7318 u88 88),(R u1 Z104 1)⟩,⟨(R u22 Z1089 22),(R Z4998 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R Z2024 u104 104),Z5829,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2840 127),Z6455,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4006 u72 72),(R (R Z7532 u88 88) u104 104),(R u65 Z449 65)⟩,⟨Z1306,Z5178,Z1306,Z1306⟩,⟨Z2180,Z5996,Z2180,Z2180⟩,⟨(R Z3017 u90 90),Z6587,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4754 u72 72) u90 90),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1479,Z5436,Z1479,Z1479⟩,⟨Z2367,Z6186,Z2367,Z2367⟩,⟨(R Z3224 u128 128),Z6749,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4885 u72 72),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5573 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),Z6314,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z7162,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3759,Z7426,(R Z167 u36 36)⟩,⟨(R Z1179 u88 88),(R Z5037 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,Z5845,Z2083,Z2083⟩,⟨Z2884,Z6492,Z2884,Z2884⟩⟩,⟨⟨Z492,(R Z4110 u76 76),(R (R Z7564 u88 88) u116 116),Z492⟩,⟨Z1371,(R Z5232 u90 90),Z1371,Z1371⟩,⟨(R Z2237 u108 108),Z6027,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,Z6616,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z730 15),(R Z4780 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u22 Z1509 22),Z5483,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2400 u102 102),Z6212,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3256 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z969,(R Z4902 u72 72),Z969,Z969⟩,⟨(R u100 Z1798 100),Z5607,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2636 113),(R Z6363 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,Z7198,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7235 u116 116),(R u65 Z22 65)⟩,⟨Z990,(R Z4936 u76 76),Z990,Z990⟩,⟨Z1912,Z5727,Z1912,Z1912⟩,⟨(R u113 Z2744 113),(R Z6395 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3832,(R (R Z7494 u88 88) u104 104),(R u15 Z308 15)⟩,⟨Z1239,Z5070,Z1239,Z1239⟩,⟨Z2136,Z5870,Z2136,Z2136⟩,⟨(R u113 Z2956 113),Z6535,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z579,Z4649,Z7650,Z579⟩,⟨Z1405,Z5290,Z1405,Z1405⟩,⟨Z2302,Z6134,Z2302,Z2302⟩,⟨(R u127 Z3153 127),(R Z6663 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4823 u72 72) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5514 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2511 49),Z6250,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,Z7070,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R (R Z7275 u104 104) u116 116),(R u65 Z64 65)⟩,⟨(R Z1070 u86 86),(R (R Z4974 u76 76) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z1938 38),Z5817,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6424 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z377 u6 6),Z3879,(R Z7516 u88 88),(R Z377 u6 6)⟩,⟨Z1294,Z5127,Z1294,Z1294⟩,⟨(R u44 Z2152 44),Z5972,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2992,Z6564,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4739 u72 72) u76 76),Z7728,(R u79 Z656 79)⟩,⟨(R Z1442 u90 90),Z5309,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2351,Z6163,Z2351,Z2351⟩,⟨Z3201,Z6700,Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4856 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1631,(R Z5541 u90 90),Z1631,Z1631⟩,⟨Z2541,Z6286,Z2541,Z2541⟩,⟨Z3412,Z7106,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R Z7399 u88 88),(R u65 Z118 65)⟩,⟨(R u22 (R Z1100 u6 6) 22),(R Z5006 u76 76),(R u22 (R Z1100 u6 6) 22),(R u22 (R Z1100 u6 6) 22)⟩,⟨Z2029,Z5833,Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6464,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,(R Z4034 u72 72),(R Z7544 u88 88),Z459⟩,⟨Z1310,(R Z5208 u90 90),Z1310,Z1310⟩,⟨(R Z2184 u108 108),Z6006,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3036 63),(R Z6592 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z707,(R Z4765 u72 72),Z707,Z707⟩,⟨Z1496,Z5450,Z1496,Z1496⟩,⟨Z2378,Z6194,Z2378,Z2378⟩,⟨(R Z3229 u128 128),(R Z6757 u104 104),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨Z922,(R Z4889 u72 72),Z922,Z922⟩,⟨(R u38 Z1730 38),(R Z5580 u90 90),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2577 113),Z6326,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3488,Z7177,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3763,Z7434,(R u1 Z206 1)⟩,⟨(R u22 Z1184 22),(R Z5041 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2105,Z5851,Z2105,Z2105⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z6498,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4237,(R Z7571 u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨Z1381,Z5244,Z1381,Z1381⟩,⟨(R u44 Z2243 44),Z6104,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3091 44),Z6622,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4799 u72 72) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1513,Z5489,Z1513,Z1513⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6222 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6822 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z973,(R Z4915 u76 76),Z973,Z973⟩,⟨Z1817,Z5647,Z1817,Z1817⟩,⟨(R Z2668 u36 36),(R Z6370 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3560,(R Z7203 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,Z7239,(R u65 Z29 65)⟩,⟨Z1010,(R Z4955 u76 76),Z1010,Z1010⟩,⟨(R Z1919 u102 102),Z5732,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2756 38),(R Z6400 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3848,(R Z7502 u88 88),(R u15 Z320 15)⟩,⟨Z1273,Z5095,Z1273,Z1273⟩,⟨(R u44 Z2140 44),Z5883,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2968,Z6540,Z2968,Z2968⟩⟩,⟨⟨(R u44 Z585 44),Z4678,Z7683,(R u44 Z585 44)⟩,⟨Z1409,Z5296,Z1409,Z1409⟩,⟨Z2326,Z6140,Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z6668,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4835 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5521 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z7083 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3661,(R Z7291 u116 116),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1075,(R (R Z4978 u76 76) u90 90),Z1075,Z1075⟩,⟨Z1978,Z5821,Z1978,Z1978⟩,⟨Z2806,(R Z6438 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3884,(R Z7521 u88 88),(R u1 Z415 1)⟩,⟨Z1298,Z5165,Z1298,Z1298⟩,⟨Z2156,Z5980,Z2156,Z2156⟩,⟨Z3003,Z6570,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4745 u72 72) u76 76),Z7755,(R u79 Z660 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5418 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u38 Z2357 38),Z6168,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3209,(R Z6706 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4877 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1655 u128 128),(R Z5562 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u49 Z2545 49),(R Z6294 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,Z7117,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3729,(R Z7407 u88 88),(R u65 Z129 65)⟩,⟨Z1150,(R Z5029 u76 76),Z1150,Z1150⟩,⟨Z2038,Z5837,Z2038,Z2038⟩,⟨Z2859,Z6472,Z2859,Z2859⟩⟩,⟨⟨Z475,(R Z4039 u72 72),(R (R Z7550 u88 88) u104 104),Z475⟩,⟨Z1343,Z5218,Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z6015,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3050 127),Z6598,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4770 u72 72) u90 90),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1501,Z5456,Z1501,Z1501⟩,⟨Z2386,Z6200,Z2386,Z2386⟩,⟨(R u63 Z3235 63),(R Z6776 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z948,(R Z4894 u72 72),Z948,Z948⟩,⟨(R u100 Z1754 100),(R Z5584 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2596 49),Z6348,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,Z7187,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3773,(R Z7441 u116 116),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1190,(R Z5045 u76 76),Z1190,Z1190⟩,⟨Z2112,Z5856,Z2112,Z2112⟩,⟨(R u49 Z2920 49),Z6512,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z512,Z4354,Z7586,Z512⟩,⟨Z1392,Z5255,Z1392,Z1392⟩,⟨(R u44 Z2249 44),Z6112,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6627,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4805 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1517 22),Z5493,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6227,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z6866 u104 104) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z978,(R Z4922 u76 76),Z978,Z978⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5662,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2673 u36 36),(R (R Z6374 u88 88) u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3572,(R (R Z7208 u88 88) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7245 u116 116),(R u1 Z37 1)⟩,⟨(R Z1020 u116 116),(R Z4962 u76 76),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u38 Z1925 38),Z5738,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2767 38),Z6408,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R Z7508 u88 88),(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),(R Z5103 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2144,Z5958,Z2144,Z2144⟩,⟨Z2978,Z6548,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z620 15),Z4696,Z7693,(R u15 Z620 15)⟩,⟨Z1413,Z5301,Z1413,Z1413⟩,⟨Z2339,Z6148,Z2339,Z2339⟩,⟨Z3183,(R Z6690 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z764 15),(R Z4846 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5528 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6268 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,(R Z7089 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R Z7309 u88 88),Z88⟩,⟨(R u22 Z1081 22),(R Z4988 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2015,Z5825,Z2015,Z2015⟩,⟨(R u63 Z2815 63),Z6446,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3982 u72 72),(R Z7527 u88 88),(R u65 Z440 65)⟩,⟨Z1302,Z5169,Z1302,Z1302⟩,⟨Z2170,Z5988,Z2170,Z2170⟩,⟨(R Z3013 u90 90),Z6578,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4749 u72 72) u76 76),(R Z7799 u104 104),(R Z693 u6 6)⟩,⟨Z1469,(R Z5427 u90 90),Z1469,Z1469⟩,⟨(R u38 Z2363 38),(R Z6178 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3220,Z6711,Z3220,Z3220⟩⟩,⟨⟨Z864,(R Z4881 u72 72),Z864,Z864⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5567 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6308,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z7133,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3737,Z7412,(R Z163 u36 36)⟩,⟨Z1168,(R Z5033 u76 76),Z1168,Z1168⟩,⟨(R u38 Z2045 38),Z5841,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2875,(R Z6483 u116 116),Z2875,Z2875⟩⟩,⟨⟨Z482,(R Z4054 u76 76),(R Z7556 u88 88),Z482⟩,⟨Z1366,(R Z5222 u90 90),Z1366,Z1366⟩,⟨Z2229,(R Z6020 u116 116),Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z6606,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z720,(R Z4776 u72 72),Z720,Z720⟩,⟨(R u22 Z1505 22),Z5461,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2395 u102 102),(R Z6206 u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6794 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z964,(R Z4898 u72 72),Z964,Z964⟩,⟨(R Z1788 u36 36),Z5601,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6356 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,Z7192,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3795,Z7467,(R u65 Z238 65)⟩,⟨(R u22 Z1194 22),(R Z5050 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2121,Z5860,Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z6522 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4544,Z7632,(R u15 Z531 15)⟩,⟨Z1397,Z5262,Z1397,Z1397⟩,⟨(R u44 Z2258 44),Z6120,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3124,(R (R Z6642 u104 104) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z746 79),(R Z4810 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1529,Z5502,Z1529,Z1529⟩,⟨(R u44 Z2466 44),Z6232,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3269 63),Z7040,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z982,(R Z4926 u76 76),Z982,Z982⟩,⟨Z1871,Z5697,Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6380 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,(R Z7213 u88 88),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31064 ok31064)
