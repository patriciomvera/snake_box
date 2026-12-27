import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s18365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963882476215369804) (lf 57349) (lf 57349)) (node (lf 516151) (lf 14093533220) (lf 516151) (lf 516151)) (lf 8929278100447367282850) (lf 3178857)) (node (node (lf 13624500363) (lf 134153237332004) (lf 13624500363) (lf 13624500363)) (node (lf 972888033719779464) (lf 9002983993249698086980) (lf 972888033719779464) (lf 972888033719779464)) (lf 7584211023) (lf 1008916280780783688)) (node (node (lf 10537361555) (lf 8707493781512778776584) (lf 10537361555) (lf 10537361555)) (lf 1089988771729391762) (lf 66528306077753) (lf 123157383184480)) (node (node (lf 129204361715851) (lf 294932) (lf 129204361715851) (lf 129204361715851)) (lf 138003542139083) (lf 3375377) (lf 927851486481334344))) (node (node (node (lf 7158066364012550996100) (lf 105012487553032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1613893) (lf 108862791794726) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 3449251)) (node (node (lf 11745222795) (lf 14966734898) (lf 11745222795) (lf 11745222795)) (node (lf 8634058124478159274122) (lf 120959835799626) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1657395039200723048) (lf 1080987068958376032)) (node (node (lf 120957017759884) (lf 7453286321284087955464) (lf 120957017759884) (lf 120957017759884)) (lf 64327403610181) (lf 16846119099) (lf 981896879422521420)) (node (node (lf 1351139264657915916) (lf 107759119400980) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 6510321749) (lf 3309867) (lf 1117024661063794800))) (node (node (node (lf 2617319431) (lf 105012755857420) (lf 2617319431) (lf 2617319431)) (node (lf 1630279) (lf 1062942977796407338) (lf 1630279) (lf 1630279)) (lf 13282196226605860044872) (lf 136352529055760)) (node (node (lf 5570453523) (lf 1099000917779185732) (lf 5570453523) (lf 5570453523)) (node (lf 112713566560397) (lf 134155183489116) (lf 112713566560397) (lf 112713566560397)) (lf 16846315699) (lf 119858847760400)) (node (node (lf 1564823) (lf 882782497342128140) (lf 1564823) (lf 1564823)) (lf 9076798002144061571270) (lf 2056439) (lf 1008905284255219758)) (node (node (lf 100617462112403) (lf 990910671452045332) (lf 100617462112403) (lf 100617462112403)) (lf 1843423) (lf 3342663) (lf 1080973874617516104))) (node (node (node (lf 13490004103) (lf 1826836) (lf 13490004103) (lf 13490004103)) (node (lf 57729259987013) (lf 1098993765584617528) (lf 57729259987013) (lf 57729259987013)) (lf 7584194667) (lf 13087752276)) (node (node (lf 1237127) (lf 1826920) (lf 1237127) (lf 1237127)) (lf 12322920488879339945998) (lf 2023543) (lf 123151745450000)) (node (node (lf 1400995) (lf 1062926485121597452) (lf 1400995) (lf 1400995)) (lf 123709622509769) (lf 17249018049) (lf 102266796671030)) (node (node (lf 135801968418983) (lf 11945787428) (lf 135801968418983) (lf 135801968418983)) (lf 942183) (lf 3359067) (lf 918844280784126024)))) (node (node (node (node (lf 155659) (lf 8265105227498765598796) (lf 155659) (lf 155659)) (node (lf 1564855) (lf 15838576676) (lf 1564855) (lf 1564855)) (lf 7047258181) (lf 3285391)) (node (node (lf 9887797105876965343236) (lf 14966636582) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 50033081294923) (lf 1098986069003403332) (lf 50033081294923) (lf 50033081294923)) (lf 7449731119) (lf 112163272949836)) (node (node (lf 12550627475) (lf 765686706262540296) (lf 12550627475) (lf 12550627475)) (lf 48933972369477) (lf 136905775554777) (lf 109963646304328)) (node (node (lf 1053944578863022218) (lf 882796790993436692) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 8191345281055680184474) (lf 3178773) (lf 112162266316876))) (node (node (node (lf 2483101701) (lf 1004410478170505224) (lf 2483101701) (lf 2483101701)) (node (lf 97926681079912863791333380) (lf 129753513033766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911047) (lf 3375485)) (node (node (lf 13892968591) (lf 107764957872184) (lf 13892968591) (lf 13892968591)) (node (lf 42336231399437) (lf 1062960569982451786) (lf 42336231399437) (lf 42336231399437)) (lf 140753663541484) (lf 12080873488)) (node (node (lf 221207) (lf 108860778528776) (lf 221207) (lf 221207)) (lf 51132995510293) (lf 958573) (lf 119857237147732)) (node (node (lf 11745452175) (lf 108858631045140) (lf 11745452175) (lf 11745452175)) (lf 123709890977997) (lf 3326259) (lf 113262584086606))) (node (node (node (lf 10134560903) (lf 105012756152332) (lf 10134560903) (lf 10134560903)) (node (lf 118211393167559) (lf 11946229810) (lf 118211393167559) (lf 118211393167559)) (lf 7181262891) (lf 13087506516)) (node (node (lf 14161240211) (lf 108864469794886) (lf 14161240211) (lf 14161240211)) (node (lf 121509793800333) (lf 8117540285406610391122) (lf 121509793800333) (lf 121509793800333)) (lf 66528306159701) (lf 963870381587218448)) (node (node (lf 6509830161) (lf 9395535884) (lf 6509830161) (lf 6509830161)) (lf 9076798001593970114710) (lf 2023647) (lf 102266259013678)) (node (node (lf 8929061901273753084066) (lf 129749620686868) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1843297) (lf 3359055) (lf 113262583251022))) (node (node (node (lf 13490004101) (lf 105015306240036) (lf 13490004101) (lf 13490004101)) (node (lf 57729259986953) (lf 118760409858116) (lf 57729259986953) (lf 57729259986953)) (lf 893005) (lf 113262583898190)) (node (node (lf 14429642899) (lf 1004421478253002834) (lf 14429642899) (lf 14429642899)) (lf 999912930287337614) (lf 16712130803) (lf 98967724720174)) (node (node (lf 10847144912193109418018) (lf 108861046964236) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 16711885015) (lf 1157561459784024256) (lf 119859251150938)) (node (node (lf 1107989974220062870) (lf 107756703383588) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1925349) (lf 3375457) (lf 8855355999663247949896)))) (node (node (node (node (lf 1204357) (lf 1008923970718318676) (lf 1204357) (lf 1204357)) (node (lf 565315) (lf 1098993765584617508) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3482023)) (node (node (lf 112159649513604) (lf 909832139498405930) (lf 112159649513604) (lf 112159649513604)) (node (lf 99740291233316286277107722) (lf 118760544075846) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16040943823) (lf 117660831105108)) (node (node (lf 14698373275) (lf 9127100424) (lf 14698373275) (lf 14698373275)) (lf 64327672045651) (lf 136905708437720) (lf 136352328024184)) (node (node (lf 7315218469) (lf 11408850964) (lf 7315218469) (lf 7315218469)) (lf 1810525) (lf 3326229) (lf 113261777944654))) (node (node (node (lf 4630618117) (lf 14966390792) (lf 4630618117) (lf 4630618117)) (node (lf 112713432342661) (lf 1062940778773151782) (lf 112713432342661) (lf 112713432342661)) (lf 15503777959) (lf 3359103)) (node (node (lf 1224988445433233416) (lf 129755190755384) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 59929625468997) (lf 129756465823826) (lf 59929625468997) (lf 59929625468997)) (lf 7718199347) (lf 98967723819024)) (node (node (lf 1319055) (lf 118756383326216) (lf 1319055) (lf 1319055)) (lf 48934106587207) (lf 1056879) (lf 1008926173768187994)) (node (node (lf 8781505959233624260750) (lf 851988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 123160135155916) (lf 3350935) (lf 131953878499412))) (node (node (node (lf 13355835527) (lf 14966423564) (lf 13355835527) (lf 13355835527)) (node (lf 127007486173319) (lf 1098986069003108408) (lf 127007486173319) (lf 127007486173319)) (lf 15906726059) (lf 107215270035502)) (node (node (lf 151738241949714) (lf 111063493050442) (lf 151738241949714) (lf 151738241949714)) (node (lf 990904631520952460) (lf 9003002015344788996178) (lf 990904631520952460) (lf 990904631520952460)) (lf 13724918087124272316500) (lf 12885590032)) (node (node (lf 1581217) (lf 1098955282677268492) (lf 1581217) (lf 1581217)) (lf 66526426882133) (lf 1056889) (lf 105564793897006)) (node (node (lf 1482930) (lf 93462246801444) (lf 1482930) (lf 1482930)) (lf 12987084341976450695200) (lf 3162451) (lf 131954281152596))) (node (node (node (lf 9597722763) (lf 108864469516324) (lf 9597722763) (lf 9597722763)) (node (lf 57730333745161) (lf 134153572876356) (lf 57730333745161) (lf 57730333745161)) (lf 131957302051044) (lf 119859855229018)) (node (node (lf 14563942537) (lf 129755190755432) (lf 14563942537) (lf 14563942537)) (lf 50033618231379) (lf 16577880279) (lf 95667981287470)) (node (node (lf 15503646887) (lf 120955675049996) (lf 15503646887) (lf 15503646887)) (lf 1117015867454570696) (lf 3285391) (lf 113262584037454)) (node (node (lf 138001260109995) (lf 945863679390810148) (lf 138001260109995) (lf 138001260109995)) (lf 1925351) (lf 3490145) (lf 1008916274136907848)))) (node (node (node (node (lf 1204359) (lf 9150593984532266614870) (lf 1204359) (lf 1204359)) (node (lf 1614019) (lf 107763280150566) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 3309941)) (node (node (lf 1171471) (lf 1062954526829281322) (lf 1171471) (lf 1171471)) (node (lf 129206509461643) (lf 134153707094086) (lf 129206509461643) (lf 129206509461643)) (lf 16040714415) (lf 136352529055828)) (node (node (lf 990879889489084556) (lf 74773770305544) (lf 990879889489084556) (lf 990879889489084556)) (lf 64327135158293) (lf 16846315739) (lf 1080973872201597000)) (node (node (lf 303117) (lf 13153894420) (lf 303117) (lf 303117)) (lf 51133398294605) (lf 3309861) (lf 1080981570393604182))) (node (node (node (lf 9463472261) (lf 105012488110088) (lf 9463472261) (lf 9463472261)) (node (lf 918844288368394372) (lf 118758665027626) (lf 918844288368394372) (lf 918844288368394372)) (lf 66528037642313) (lf 13086916643)) (node (node (lf 1204243) (lf 14966882372) (lf 1204243) (lf 1204243)) (node (lf 12249124504285601153036) (lf 129756868477016) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16443662515) (lf 109963242962960)) (node (node (lf 1269903) (lf 134149546344456) (lf 1269903) (lf 1269903)) (lf 119311441748119) (lf 2105591) (lf 105565197287470)) (node (node (lf 16107700398) (lf 990907372917112852) (lf 16107700398) (lf 16107700398)) (lf 794719) (lf 3260741) (lf 109964048367688))) (node (node (node (lf 1122313) (lf 105014769303572) (lf 1122313) (lf 1122313)) (node (lf 8486466154191170060422) (lf 14764703800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16846250155) (lf 107215270101046)) (node (node (lf 1237015) (lf 14966997074) (lf 1237015) (lf 1237015)) (node (lf 1695823) (lf 9003002018643323879512) (lf 1695823) (lf 1695823)) (lf 136355885498548) (lf 1080973869248479248)) (node (node (lf 319523) (lf 8117333081340843999244) (lf 319523) (lf 319523)) (lf 53332287332425) (lf 8658034785) (lf 1008901980485746734)) (node (node (lf 1499191) (lf 93465468026916) (lf 1499191) (lf 1499191)) (lf 9445746397716005191840) (lf 3359063) (lf 1080983770222166106))) (node (node (node (lf 11476787339) (lf 1826852) (lf 11476787339) (lf 11476787339)) (node (lf 119310502109321) (lf 8707809066472044118084) (lf 119310502109321) (lf 119310502109321)) (lf 131957302001868) (lf 131954483134576)) (node (node (lf 14496743560) (lf 7231754255613330292744) (lf 14496743560) (lf 14496743560)) (lf 102158438020455122562727954) (lf 16577650871) (lf 12886376604)) (node (node (lf 1360008) (lf 8707836057283482812428) (lf 1360008) (lf 1360008)) (lf 104576584825608357357961242) (lf 3211529) (lf 123158188687456)) (node (node (lf 1126004372998078634) (lf 909835981346619428) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1925315) (lf 3228003) (lf 8265123239698251857992))))) (node (node (node (node (node (lf 155653) (lf 981896874993287244) (lf 155653) (lf 155653)) (node (lf 516143) (lf 14496235556) (lf 516143) (lf 516143)) (lf 1876069) (lf 3211625)) (node (node (lf 7453250302387237781643) (lf 134155384815652) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 118760746303624) (lf 8707854102468317904964) (lf 118760746303624) (lf 118760746303624)) (lf 7584210991) (lf 1117002666804314147)) (node (node (lf 10537361547) (lf 74769206771720) (lf 10537361547) (lf 10537361547)) (lf 1089990970752647314) (lf 66528305946681) (lf 131953476206704)) (node (node (lf 837765199679471754) (lf 115454224138260) (lf 837765199679471754) (lf 837765199679471754)) (lf 121510733373595) (lf 3457297) (lf 109963243061320))) (node (node (node (lf 1089541) (lf 860280996443275272) (lf 1089541) (lf 1089541)) (node (lf 46734412161093) (lf 8707755006783841157158) (lf 46734412161093) (lf 46734412161093)) (lf 7047274567) (lf 3506553)) (node (node (lf 13892706443) (lf 945860937054306354) (lf 13892706443) (lf 13892706443)) (node (lf 1679437) (lf 13556842570) (lf 1679437) (lf 1679437)) (lf 1657395039200706664) (lf 1117015865977405536)) (node (node (lf 270363) (lf 97865662087176) (lf 270363) (lf 270363)) (lf 48933972254741) (lf 1130536563082215610) (lf 1008918477186793548)) (node (node (lf 1433647) (lf 1062957271447273492) (lf 1433647) (lf 1433647)) (lf 6510321741) (lf 3391789) (lf 900825490804768822))) (node (node (node (lf 4764803079) (lf 105012755988492) (lf 4764803079) (lf 4764803079)) (node (lf 47834058006599) (lf 107764085456946) (lf 47834058006599) (lf 47834058006599)) (lf 13282196226605860028488) (lf 12080930972)) (node (node (lf 12013723795) (lf 13289119814) (lf 12013723795) (lf 12013723795)) (node (lf 130306960629963) (lf 15838576744) (lf 130306960629963) (lf 130306960629963)) (lf 16309182643) (lf 123157382692880)) (node (node (lf 1826967) (lf 9395404812) (lf 1826967) (lf 1826967)) (lf 8191327264458147414166) (lf 2056431) (lf 1080962878293278766)) (node (node (lf 133602945179827) (lf 1062968266563715092) (lf 133602945179827) (lf 133602945179827)) (lf 1827035) (lf 3162443) (lf 1117002671636545608))) (node (node (node (lf 13490004103) (lf 12818645012) (lf 13490004103) (lf 13490004103)) (node (lf 40136939708425) (lf 108864805060676) (lf 40136939708425) (lf 40136939708425)) (lf 7584194637) (lf 136352529596536)) (node (node (lf 1499287) (lf 15839256684) (lf 1499287) (lf 1499287)) (lf 12322920488879339913230) (lf 8121147479) (lf 131948912214032)) (node (node (lf 1466531) (lf 107761535320076) (lf 1466531) (lf 1466531)) (lf 15101272279) (lf 17248952545) (lf 105565331554358)) (node (node (lf 855784546461073558) (lf 990889780730806308) (lf 855784546461073558) (lf 855784546461073558)) (lf 942187) (lf 3490139) (lf 7896125307828606435400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150548943038434689100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564847) (lf 16375513124) (lf 1564847) (lf 1564847)) (lf 7047258149) (lf 3375473)) (node (node (lf 112710479093899) (lf 1099000915765919782) (lf 112710479093899) (lf 112710479093899)) (node (lf 58829174300683) (lf 9003074065242245660740) (lf 58829174300683) (lf 58829174300683)) (lf 16175194347) (lf 1117004870861127756)) (node (node (lf 14698111123) (lf 882780298319003656) (lf 14698111123) (lf 14698111123)) (lf 64327403610195) (lf 141303956283609) (lf 109964048957512)) (node (node (lf 8633913991695749628042) (lf 945847186716147732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 9224371956933029675162) (lf 3195157) (lf 1008918478797406284))) (node (node (node (lf 4630585349) (lf 891817738707189768) (lf 4630585349) (lf 4630585349)) (node (lf 97926681115941660810297348) (lf 8707809049979369701414) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911015) (lf 3391869)) (node (node (lf 927837190347636870) (lf 122608700391480) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 59929625469003) (lf 118761349382226) (lf 59929625469003) (lf 59929625469003)) (lf 1990771) (lf 109961632350224)) (node (node (lf 188431) (lf 111059801817096) (lf 188431) (lf 188431)) (lf 64327672045589) (lf 958557) (lf 123155772080212)) (node (node (lf 16040452267) (lf 14093533204) (lf 16040452267) (lf 16040452267)) (lf 123709890977949) (lf 3424567) (lf 136352328269944))) (node (node (node (lf 11208302727) (lf 891817738975625228) (lf 11208302727) (lf 11208302727)) (node (lf 127007486189767) (lf 134152364916786) (lf 127007486189767) (lf 127007486189767)) (lf 16040960235) (lf 136352529350776)) (node (node (lf 14161436819) (lf 1098987173548294214) (lf 14161436819) (lf 14161436819)) (node (lf 130305886822541) (lf 8707836095766389784658) (lf 130305886822541) (lf 130305886822541)) (lf 7852679253) (lf 136351925075984)) (node (node (lf 1319069) (lf 972854491231846412) (lf 1319069) (lf 1319069)) (lf 1777753) (lf 2023615) (lf 1008908582790103086)) (node (node (lf 8929043885775664726162) (lf 134148204068884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 12987084341976450695256) (lf 3440975) (lf 1117005970171428942))) (node (node (node (lf 1646729) (lf 12818251812) (lf 1646729) (lf 1646729)) (node (lf 57730333745221) (lf 120959433146436) (lf 57730333745221) (lf 57730333745221)) (lf 132507057873101) (lf 113262785462350)) (node (node (lf 12282159239) (lf 115461539561554) (lf 12282159239) (lf 12282159239)) (lf 1071978770998050958) (lf 16712130791) (lf 102266259603502)) (node (node (lf 10847144907794593103878) (lf 111060070252556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15101272265) (lf 3162371) (lf 123157786034272)) (node (node (lf 171531867463734) (lf 458788) (lf 171531867463734) (lf 171531867463734)) (lf 1990885) (lf 3408225) (lf 9150503904843137646664)))) (node (node (node (node (lf 1335429) (lf 1117010363385823316) (lf 1335429) (lf 1335429)) (node (lf 581699) (lf 1062968266563715108) (lf 581699) (lf 581699)) (lf 7852564549) (lf 3506545)) (node (node (lf 112160656171146) (lf 12819185706) (lf 112160656171146) (lf 112160656171146)) (node (lf 120410416455883) (lf 120959567364166) (lf 120410416455883) (lf 120410416455883)) (lf 16040943791) (lf 119859854393428)) (node (node (lf 121506572230797) (lf 945830694041714696) (lf 121506572230797) (lf 121506572230797)) (lf 51132995624981) (lf 140754200477912) (lf 918844285615964232)) (node (node (lf 352269) (lf 107756703383572) (lf 352269) (lf 352269)) (lf 53332555817045) (lf 3178789) (lf 119858847760468))) (node (node (node (lf 2483200005) (lf 945860934235734024) (lf 2483200005) (lf 2483200005)) (node (lf 125907571875973) (lf 882798990016839722) (lf 125907571875973) (lf 125907571875973)) (lf 1108016365720617126) (lf 3383707)) (node (node (lf 1224996691971784716) (lf 891820491177246788) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 51132458639373) (lf 134154512400466) (lf 51132458639373) (lf 51132458639373)) (lf 16577896691) (lf 95663149137936)) (node (node (lf 1564833) (lf 120955406614536) (lf 1564833) (lf 1564833)) (lf 103367511432038939215151126) (lf 1007727) (lf 1117012564825276506)) (node (node (lf 1581231) (lf 15838576660) (lf 1581231) (lf 1581231)) (lf 1008927827197264028) (lf 3547567) (lf 1117015865373425760))) (node (node (node (lf 11208417415) (lf 105012756545548) (lf 11208417415) (lf 11208417415)) (node (lf 8486466157489772093634) (lf 13288128568) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16040943819) (lf 107214061338670)) (node (node (lf 1243039678052057092) (lf 1062960575552520266) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1062962225558880396) (lf 1062964968028962898) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 136905641320629) (lf 117660629778448)) (node (node (lf 1843361) (lf 91268860657676) (lf 1843361) (lf 1843361)) (lf 53332287348809) (lf 1056881) (lf 1008911881324986414)) (node (node (lf 16376045746) (lf 11408850980) (lf 16376045746) (lf 16376045746)) (lf 12987084341976450662432) (lf 3277139) (lf 136352327729236))) (node (node (node (lf 10403029131) (lf 122608834625572) (lf 10403029131) (lf 10403029131)) (node (lf 119310502125765) (lf 7969939303522319876164) (lf 119310502125765) (lf 119310502125765)) (lf 1080994218402152652) (lf 123158188548192)) (node (node (lf 10738647176) (lf 1099008064269221996) (lf 10738647176) (lf 10738647176)) (lf 47834460741651) (lf 16577880247) (lf 1008901984512376878)) (node (node (lf 15503515783) (lf 9396092940) (lf 15503515783) (lf 15503515783)) (lf 1794139) (lf 3293443) (lf 12886376532)) (node (node (lf 138001260109979) (lf 107759119400996) (lf 138001260109979) (lf 138001260109979)) (lf 1990887) (lf 3514795) (lf 1117002666804412488)))) (node (node (node (node (lf 1204363) (lf 9150666047623862812768) (lf 1204363) (lf 1204363)) (node (lf 1630403) (lf 7748515307749944885286) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 3342709)) (node (node (lf 1140973579) (lf 1098983323848310826) (lf 1140973579) (lf 1140973579)) (node (lf 8634058124478226456770) (lf 990900776652734534) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1974385) (lf 1008923977362178134)) (node (node (lf 120957017759898) (lf 1062924286098178056) (lf 120957017759898) (lf 120957017759898)) (lf 51133264076869) (lf 16846315707) (lf 1117002669220626504)) (node (node (lf 892965) (lf 945863679390810132) (lf 892965) (lf 892965)) (lf 6241869909) (lf 3326245) (lf 1008926175378800730))) (node (node (node (lf 13221568645) (lf 1062954524547579912) (lf 13221568645) (lf 13221568645)) (node (lf 8412634141899923931268) (lf 11409358890) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282196226605860044900) (lf 12886237200)) (node (node (lf 3422724115) (lf 1004418178778546244) (lf 3422724115) (lf 3422724115)) (node (lf 12249124504285601103884) (lf 134154915053656) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16577880275) (lf 112162266251280)) (node (node (lf 1564827) (lf 9002956938666584981512) (lf 1564827) (lf 1564827)) (lf 135804250415303) (lf 2105583) (lf 900818893198131246)) (node (node (lf 11289920813158002606098) (lf 115455700910100) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 778331) (lf 3293509) (lf 963880284305670216))) (node (node (node (lf 9740205138888510980100) (lf 107764957872148) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486466157489704943750) (lf 852024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15772246187) (lf 107214598209590)) (node (node (lf 5838659603) (lf 14967046232) (lf 5838659603) (lf 5838659603)) (node (lf 61028197556295) (lf 1062968266563846232) (lf 61028197556295) (lf 61028197556295)) (lf 1117027414004498612) (lf 1117002666804314128)) (node (node (lf 352291) (lf 97865930522636) (lf 352291) (lf 352291)) (lf 66526963769429) (lf 8657969249) (lf 1080959575597416494)) (node (node (lf 31339772796967) (lf 1098971775351734308) (lf 31339772796967) (lf 31339772796967)) (lf 1153045214564941984) (lf 3424599) (lf 1080987068757049440))) (node (node (node (lf 13624270987) (lf 115461539381284) (lf 13624270987) (lf 13624270987)) (node (lf 118760746303684) (lf 9002956971651933814852) (lf 118760746303684) (lf 118760746303684)) (lf 1957999) (lf 136352529645688)) (node (node (lf 118757994446984) (lf 7305541231908302716936) (lf 118757994446984) (lf 118757994446984)) (lf 133605092909203) (lf 9150697582724241866934) (lf 109963243651144)) (node (node (lf 1400875) (lf 1062926485121990668) (lf 1400875) (lf 1400875)) (lf 104576584825608357357895706) (lf 3293449) (lf 131954281709680)) (node (node (lf 1126004372998078618) (lf 13288128548) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1925283) (lf 3260771) (lf 8855446071655795523656))))) (node (node (node (node (node (lf 286725) (lf 1008918473160163404) (lf 286725) (lf 286725)) (node (lf 1581247) (lf 14764703780) (lf 1581247) (lf 1581247)) (lf 7315726437) (lf 3309929)) (node (node (lf 1155085) (lf 1004410480183771174) (lf 1155085) (lf 1155085)) (node (lf 118760746287240) (lf 9003002007648207601732) (lf 118760746287240) (lf 118760746287240)) (lf 7449960527) (lf 1117002666804314179)) (node (node (lf 12550643867) (lf 909801896485748744) (lf 12550643867) (lf 12550643867)) (lf 8929206034056095482002) (lf 66527500640313) (lf 136351522717816)) (node (node (lf 1053944579064422562) (lf 129749620129812) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 138003407790235) (lf 3490065) (lf 1008916279774150728))) (node (node (node (lf 872488965) (lf 105012487716872) (lf 872488965) (lf 872488965)) (node (lf 55531042086981) (lf 9002902911963730853926) (lf 55531042086981) (lf 55531042086981)) (lf 7047274535) (lf 3187075)) (node (node (lf 11745222791) (lf 1004418177570586674) (lf 11745222791) (lf 11745222791)) (node (lf 51132458688581) (lf 129755928952906) (lf 51132458688581) (lf 51132458688581)) (lf 16175194349) (lf 1117024662070427760)) (node (node (lf 270359) (lf 7305793433487435923464) (lf 270359) (lf 270359)) (lf 64327403610133) (lf 8658002013) (lf 1080976071224852556)) (node (node (lf 11142328850567594852366) (lf 1098986069003108372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 6241820749) (lf 3359023) (lf 105565330767926))) (node (node (node (lf 4765048839) (lf 860280996711710732) (lf 4765048839) (lf 4765048839)) (node (lf 98531217785703672605851654) (lf 108863597101106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315742795) (lf 12886237340)) (node (node (lf 14161207443) (lf 14966898758) (lf 14161207443) (lf 14161207443)) (node (lf 130305886871693) (lf 16375513192) (lf 130305886871693) (lf 130305886871693)) (lf 2007157) (lf 131953475846160)) (node (node (lf 1564815) (lf 76969572335628) (lf 1564815) (lf 1564815)) (lf 9076798002144061571222) (lf 2056383) (lf 1116991675312308270)) (node (node (lf 102816485367955) (lf 1098997064119549972) (lf 102816485367955) (lf 102816485367955)) (lf 1827031) (lf 3244363) (lf 112163071623244))) (node (node (node (lf 1122437) (lf 134155384815636) (lf 1122437) (lf 1122437)) (node (lf 57730333745223) (lf 111063828348996) (lf 57730333745223) (lf 57730333745223)) (lf 925805) (lf 109964250579016)) (node (node (lf 1761431) (lf 15839518828) (lf 1761431) (lf 1761431)) (lf 113813078204559) (lf 8121147447) (lf 1008926169741606928)) (node (node (lf 1315106069256880132) (lf 882782499758440460) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 136903762043081) (lf 17248952513) (lf 12886425780)) (node (node (lf 1107989974220161190) (lf 97863514603556) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 106994141370981130044981282) (lf 3293533) (lf 8043699260418551283784)))) (node (node (node (node (lf 1106053) (lf 9150593979034708475980) (lf 1106053) (lf 1106053)) (node (lf 140750441922720) (lf 115455700910116) (lf 140750441922720) (lf 140750441922720)) (lf 7852630117) (lf 3441009)) (node (node (lf 112710479093893) (lf 860285396771553322) (lf 112710479093893) (lf 112710479093893)) (node (lf 99739700883462732043010058) (lf 111063962566726) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194343) (lf 113262784577614)) (node (node (lf 12550627467) (lf 891787497707962376) (lf 12550627467) (lf 12550627467)) (lf 48933972369429) (lf 1153058410315284696) (lf 112163072213068)) (node (node (lf 352293) (lf 1062940778772611092) (lf 352293) (lf 352293)) (lf 9224371956933029609626) (lf 3277077) (lf 1080976072835465292))) (node (node (node (lf 1409392645) (lf 909832137216704520) (lf 1409392645) (lf 1409392645)) (node (lf 97926681115943859833552900) (lf 9002956955159259398182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577781959) (lf 3416479)) (node (node (lf 10035172900632860393480) (lf 108864469516344) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 51132458688525) (lf 120960372670546) (lf 51132458688525) (lf 51132458688525)) (lf 7852679251) (lf 112160655638544)) (node (node (lf 1319067) (lf 7748542312855034740744) (lf 1319067) (lf 1319067)) (lf 64327135043605) (lf 893021) (lf 131951865233492)) (node (node (lf 11745419407) (lf 14496235540) (lf 11745419407) (lf 11745419407)) (lf 121510733389981) (lf 3211577) (lf 1080973874214862920))) (node (node (node (lf 13355786375) (lf 909832137485139980) (lf 13355786375) (lf 13355786375)) (node (lf 113812943986823) (lf 13153894456) (lf 113812943986823) (lf 113812943986823)) (lf 16846266603) (lf 102266259660846)) (node (node (lf 945853788618670227) (lf 1099000917913403462) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 130306960629901) (lf 9002984000946279481426) (lf 130306960629901) (lf 130306960629901)) (lf 8121131109) (lf 109964048269328)) (node (node (lf 12953329821) (lf 990868890009763852) (lf 12953329821) (lf 12953329821)) (lf 53332287348821) (lf 1958079) (lf 1116994973847191598)) (node (node (lf 8929061900174174208146) (lf 11140382756) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 12986944728738600517664) (lf 3457359) (lf 117660629778516))) (node (node (node (lf 5033271307) (lf 107764957872164) (lf 5033271307) (lf 5033271307)) (node (lf 48933166948361) (lf 13154189380) (lf 48933166948361) (lf 48933166948361)) (lf 132507057823949) (lf 13087801428)) (node (node (lf 14429905047) (lf 1099000918718709842) (lf 14429905047) (lf 14429905047)) (lf 1071978770998018190) (lf 16712130775) (lf 900815593455288366)) (node (node (lf 10847144912192639614982) (lf 115458116829196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 16711950553) (lf 3187075) (lf 109964049154120)) (node (node (lf 20938948665) (lf 129749620293668) (lf 20938948665) (lf 20938948665)) (lf 1876163) (lf 3440993) (lf 963880277192114248)))) (node (node (node (node (lf 1597573) (lf 1080987063388209236) (lf 1597573) (lf 1597573)) (node (lf 614467) (lf 129749620686884) (lf 614467) (lf 614467)) (lf 7852564517) (lf 3539313)) (node (node (lf 918820095354028164) (lf 945860936517435434) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 113813212455051) (lf 13288407110) (lf 113813212455051) (lf 113813212455051)) (lf 16040911055) (lf 123158389325908)) (node (node (lf 121506840682637) (lf 972852292208590856) (lf 121506840682637) (lf 121506840682637)) (lf 64327135158341) (lf 140754200461528) (lf 981894680399265864)) (node (node (lf 892971) (lf 115454224302100) (lf 892971) (lf 892971)) (lf 53332555817037) (lf 3195173) (lf 123157382692948))) (node (node (node (lf 4630683653) (lf 1004418174752014344) (lf 4630683653) (lf 4630683653)) (node (lf 125907840311429) (lf 107763548586026) (lf 125907840311429) (lf 125907840311429)) (lf 66528037642343) (lf 3506559)) (node (node (lf 1224996691971784712) (lf 1004411581708681284) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 59928551661581) (lf 120960775323736) (lf 59928551661581) (lf 59928551661581)) (lf 16846332147) (lf 12483723280)) (node (node (lf 1826977) (lf 9127657480) (lf 1826977) (lf 1826977)) (lf 103367511432038939215052822) (lf 115457138689183988937637950) (lf 1117015863360159840)) (node (node (lf 1974447) (lf 16375513108) (lf 1974447) (lf 1974447)) (lf 123160135155868) (lf 3178821) (lf 918844288031883336))) (node (node (node (lf 13355901063) (lf 12818087956) (lf 13355901063) (lf 13355901063)) (node (lf 7896134315035445444742) (lf 13556596792) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040943787) (lf 1116999921649516590)) (node (node (lf 1243039678052057092) (lf 1099000918181838922) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1062970472097464460) (lf 1098993765584797778) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 136905641205941) (lf 131954281152528)) (node (node (lf 15101075617) (lf 93467883945996) (lf 15101075617) (lf 15101075617)) (lf 66526963769431) (lf 1056865) (lf 900815588623450158)) (node (node (lf 16376045746) (lf 972870983906312228) (lf 16376045746) (lf 16376045746)) (lf 141302345474265) (lf 3293523) (lf 1080981571198910550))) (node (node (node (lf 11476770955) (lf 111063492804644) (lf 11476770955) (lf 11476770955)) (node (lf 110514274869385) (lf 8117513256112264724548) (lf 110514274869385) (lf 110514274869385)) (lf 131957302051020) (lf 123158390112352)) (node (node (lf 118757994446984) (lf 630578715964833800) (lf 118757994446984) (lf 118757994446984)) (lf 63228026183699) (lf 16577781975) (lf 1080959578550435886)) (node (node (lf 8486322024707295297670) (lf 129751768203276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 51133398278219) (lf 3326211) (lf 117660630548566)) (node (node (lf 138001260044443) (lf 1062957271447273508) (lf 138001260044443) (lf 138001260044443)) (lf 1892515) (lf 3162467) (lf 8265105225299742343240)))) (node (node (node (node (lf 1335435) (lf 860264503768612872) (lf 1335435) (lf 1335435)) (node (lf 1663171) (lf 8707745999584586399782) (lf 1663171) (lf 1663171)) (lf 16443547845) (lf 3252619)) (node (node (lf 3154255887) (lf 1004411580500721714) (lf 3154255887) (lf 3154255887)) (node (lf 8634004080183119200394) (lf 1062958370959196230) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1657386792662171752) (lf 1117010368419266646)) (node (node (lf 990879889489084556) (lf 7453250292487068925960) (lf 990879889489084556) (lf 990879889489084556)) (lf 64327672078421) (lf 16846250203) (lf 112160655704140)) (node (node (lf 7315169293) (lf 972885277557686292) (lf 7315169293) (lf 7315169293)) (lf 6241869901) (lf 3162407) (lf 1080987067951743072))) (node (node (node (lf 13221601413) (lf 1098983321566609416) (lf 13221601413) (lf 13221601413)) (node (lf 1026930679425286276) (lf 129753781469226) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13282160193960349040712) (lf 13087801360)) (node (node (lf 5570207763) (lf 107764958167108) (lf 5570207763) (lf 5570207763)) (node (lf 121509793849541) (lf 14764802140) (lf 121509793849541) (lf 121509793849541)) (lf 16577880243) (lf 12080283664)) (node (node (lf 1826971) (lf 1062924286098735112) (lf 1826971) (lf 1826971)) (lf 119311441649815) (lf 2105567) (lf 918833291707645998)) (node (node (lf 1378164161560985618) (lf 1062964968028782612) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 778327) (lf 3342661) (lf 981894682815184968))) (node (node (node (lf 1188989884648439812) (lf 122608834625556) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1646665) (lf 15838576696) (lf 1646665) (lf 1646665)) (lf 9224444023324234301610) (lf 12886425763)) (node (node (lf 5838921751) (lf 14967079004) (lf 5838921751) (lf 5838921751)) (node (lf 61028197556239) (lf 9003074078436385194076) (lf 61028197556239) (lf 61028197556239)) (lf 134706416615604) (lf 112155823800336)) (node (node (lf 417827) (lf 882782497342423052) (lf 417827) (lf 417827)) (lf 66526426865737) (lf 17249018097) (lf 1116988373153251374)) (node (node (lf 93696104730989123407855638) (lf 891810587452260388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1153045214564909216) (lf 3473751) (lf 1117015865776078944))) (node (node (node (lf 11476885643) (lf 122609640030244) (lf 11476885643) (lf 11476885643)) (node (lf 972888033719779464) (lf 8117540277710028996676) (lf 972888033719779464) (lf 972888033719779464)) (lf 7584211051) (lf 109964249694280)) (node (node (lf 14496825480) (lf 7453115184498247565320) (lf 14496825480) (lf 14496825480)) (lf 1089990970954113218) (lf 2039929) (lf 12080873556)) (node (node (lf 10994736874783047434250) (lf 1098955282677825548) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 121510733439179) (lf 3326217) (lf 136352328220792)) (node (node (lf 1126004372998013082) (lf 1062958370958917668) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1990851) (lf 3309923) (lf 9150593976835685220424))))) (node (node (node (node (node (lf 155655) (lf 1080976068271833164) (lf 155655) (lf 155655)) (node (lf 1564859) (lf 852004) (lf 1564859) (lf 1564859)) (lf 7852597349) (lf 3342697)) (node (node (lf 5167521805) (lf 12819152934) (lf 5167521805) (lf 5167521805)) (node (lf 1663051) (lf 1062957271447568452) (lf 1663051) (lf 1663051)) (lf 7449927759) (lf 1117002671837872200)) (node (node (lf 14698127515) (lf 9126969352) (lf 14698127515) (lf 14698127515)) (lf 51133264076883) (lf 113643749955258445950943320) (lf 12886425756)) (node (node (lf 1053937981793255562) (lf 134148203511828) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 9224371956933029675210) (lf 3522833) (lf 1080973873812209736))) (node (node (node (lf 1409359877) (lf 882810539452432392) (lf 1409359877) (lf 1409359877)) (node (lf 97926681115943860034904130) (lf 11140923430) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 6912794663) (lf 3219847)) (node (node (lf 13892706439) (lf 1062954527366152242) (lf 13892706439) (lf 13892706439)) (node (lf 59928551710789) (lf 134153975529546) (lf 59928551710789) (lf 59928551710789)) (lf 17248952557) (lf 95667980976144)) (node (node (lf 270351) (lf 107761266884616) (lf 270351) (lf 270351)) (lf 64327672045637) (lf 7852630109) (lf 1117004868243882060)) (node (node (lf 11745452199) (lf 13288128532) (lf 11745452199) (lf 11745452199)) (lf 12839366271999406669900) (lf 3162419) (lf 1116998272918945846))) (node (node (node (lf 9597689991) (lf 860285394758287372) (lf 9597689991) (lf 9597689991)) (node (lf 98531217821732469624815622) (lf 120958225186866) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315742763) (lf 13087801500)) (node (node (lf 12013756563) (lf 1004418178912763974) (lf 12013756563) (lf 12013756563)) (node (lf 130306960629957) (lf 134156257230956) (lf 130306960629957) (lf 130306960629957)) (lf 8121131123) (lf 136351522422800)) (node (node (lf 8191210140627507527822) (lf 882782497342259212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 9076798002144061472918) (lf 2023663) (lf 819750795330633774)) (node (node (lf 133603213615283) (lf 1098999263142838292) (lf 133603213615283) (lf 133603213615283)) (lf 1827023) (lf 3391821) (lf 1008918479602712652))) (node (node (node (lf 13490004101) (lf 122606686879780) (lf 13490004101) (lf 13490004101)) (node (lf 48933166964745) (lf 115461874925636) (lf 48933166964745) (lf 48933166964745)) (lf 7584194637) (lf 112163273834572)) (node (node (lf 12282159251) (lf 16376389748) (lf 12282159251) (lf 12282159251)) (lf 1071978770998051014) (lf 7986667575) (lf 1117024657037197328)) (node (node (lf 1368103) (lf 9002893890470824935436) (lf 1368103) (lf 1368103)) (lf 14564384969) (lf 17248821441) (lf 12483723348)) (node (node (lf 1107989974220161174) (lf 1062947375842476068) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1892581) (lf 3318163) (lf 8265060189303468556360)))) (node (node (node (node (lf 1138821) (lf 9150666036628746534988) (lf 1138821) (lf 1138821)) (node (lf 1597507) (lf 1062964968028782628) (lf 1597507) (lf 1597507)) (lf 7315693637) (lf 3457393)) (node (node (lf 85771370446980) (lf 882810541734133802) (lf 85771370446980) (lf 85771370446980)) (node (lf 99740291179273090748661770) (lf 115462009143366) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194319) (lf 1117005970372755534)) (node (node (lf 14698111115) (lf 909801896485879816) (lf 14698111115) (lf 14698111115)) (lf 51132995625029) (lf 140754200477940) (lf 12886179924)) (node (node (lf 2885984269) (lf 1098969576328445972) (lf 2885984269) (lf 2885984269)) (lf 9224371956382669815962) (lf 3293461) (lf 1117004869854494796))) (node (node (node (lf 2483134469) (lf 12818907144) (lf 2483134469) (lf 2483134469)) (node (lf 125907840344261) (lf 8707836071577133973542) (lf 125907840344261) (lf 125907840344261)) (lf 16577781927) (lf 3506557)) (node (node (lf 10035172900632860393480) (lf 1564728) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 59928551710733) (lf 14093713490) (lf 59928551710733) (lf 59928551710733)) (lf 7852679219) (lf 136349911810064)) (node (node (lf 1319063) (lf 115457848393736) (lf 1319063) (lf 1319063)) (lf 1761367) (lf 14020102023849557459036) (lf 136349911810132)) (node (node (lf 131403384971407) (lf 14764703764) (lf 131403384971407) (lf 131403384971407)) (lf 123709890863261) (lf 3277113) (lf 112162668970060))) (node (node (node (lf 11208351879) (lf 12818939916) (lf 11208351879) (lf 11208351879)) (node (lf 127008023109831) (lf 945863679390810168) (lf 127008023109831) (lf 127008023109831)) (lf 15906726091) (lf 105564794544174)) (node (node (lf 151734014066692) (lf 14966931530) (lf 151734014066692) (lf 151734014066692)) (node (lf 1062970472097464516) (lf 8707854110164899299410) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8121131093) (lf 113262583201808)) (node (node (lf 15100813469) (lf 76972793561100) (lf 15100813469) (lf 15100813469)) (lf 48934106603593) (lf 9445859000902036996286) (lf 900825490267897902)) (node (node (lf 8929061901273685835922) (lf 1062940778772611108) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 106390194929471084095537184) (lf 3490127) (lf 123158187999316))) (node (node (node (lf 5033517067) (lf 122608700391460) (lf 5033517067) (lf 5033517067)) (node (lf 57729259970569) (lf 129755526299716) (lf 57729259970569) (lf 57729259970569)) (lf 1080994218402152652) (lf 117660831973462)) (node (node (lf 14563860617) (lf 1099000919121363032) (lf 14563860617) (lf 14563860617)) (lf 8781650092016033906830) (lf 16712130743) (lf 918829991964803118)) (node (node (lf 12282355879) (lf 118756651761676) (lf 12282355879) (lf 12282355879)) (lf 16711885001) (lf 3219847) (lf 112163072409676)) (node (node (lf 102816351084699) (lf 13153894436) (lf 102816351084699) (lf 102816351084699)) (lf 1876131) (lf 3473761) (lf 981894675970031688)))) (node (node (node (node (lf 1138823) (lf 1117015860944044116) (lf 1138823) (lf 1138823)) (node (lf 680003) (lf 134148204068900) (lf 680003) (lf 680003)) (lf 6778560549) (lf 3277173)) (node (node (lf 112160656171140) (lf 105014769811498) (lf 112160656171140) (lf 112160656171140)) (node (lf 120410282221707) (lf 129755660517446) (lf 120410282221707) (lf 120410282221707)) (lf 16040911023) (lf 131954482479188)) (node (node (lf 87971467575436) (lf 990866690986508296) (lf 87971467575436) (lf 87971467575436)) (lf 46734814781461) (lf 1007707) (lf 1008916278163537992)) (node (node (lf 7315218445) (lf 134148203675668) (lf 7315218445) (lf 7315218445)) (lf 6510321755) (lf 3260709) (lf 136351522422868))) (node (node (node (lf 4630814725) (lf 972882532000006152) (lf 4630814725) (lf 4630814725)) (node (lf 1026932878649893058) (lf 108863060230186) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 66528037642341) (lf 13087801379)) (node (node (lf 1224996691971768328) (lf 13154902084) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 59929625468941) (lf 14496366680) (lf 59929625468941) (lf 59929625468941)) (lf 16443662547) (lf 12886376464)) (node (node (lf 1269911) (lf 129751499767816) (lf 1269911) (lf 1269911)) (lf 119311441748167) (lf 2105595) (lf 1117024659453182064)) (node (node (lf 1974465) (lf 972892974139195412) (lf 1974465) (lf 1974465)) (lf 123160135041180) (lf 3195205) (lf 927851487286640712))) (node (node (node (lf 13356032135) (lf 122606686879764) (lf 13356032135) (lf 13356032135)) (node (lf 8486430125394151096454) (lf 14496235576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846250187) (lf 12483723427)) (node (node (lf 151738241949700) (lf 14094426194) (lf 151738241949700) (lf 151738241949700)) (node (lf 1062970472097415308) (lf 9003074072938827055186) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 136355885498596) (lf 136352327729168)) (node (node (lf 303139) (lf 7969759128750899150860) (lf 303139) (lf 303139)) (lf 66526426882121) (lf 8658034801) (lf 963865983540953134)) (node (node (lf 1999029) (lf 990885382684229668) (lf 1999029) (lf 1999029)) (lf 1013431976714764448) (lf 3342675) (lf 1117010368217940054))) (node (node (node (lf 13624254603) (lf 1564708) (lf 13624254603) (lf 13624254603)) (node (lf 119310502125705) (lf 945863680867319876) (lf 119310502125705) (lf 119310502125705)) (lf 130307833233612) (lf 131954281570416)) (node (node (lf 14496825494) (lf 630578717038575624) (lf 14496825494) (lf 14496825494)) (lf 102158438002440724053245970) (lf 16577781943) (lf 1116988375569465390)) (node (node (lf 1368201) (lf 134149814779916) (lf 1368201) (lf 1368201)) (lf 104576584825608357357961290) (lf 3178761) (lf 119859653804122)) (node (node (lf 855786745484361882) (lf 1098986069003108388) (lf 855786745484361882) (lf 855786745484361882)) (lf 1990891) (lf 3195235) (lf 9150548940839411433544)))) (node (node (node (node (lf 1597579) (lf 105012487421960) (lf 1597579) (lf 1597579)) (node (lf 1728707) (lf 9002893904764476096550) (lf 1728707) (lf 1728707)) (lf 134156258156740) (lf 3424633)) (node (node (lf 5301739535) (lf 12819251250) (lf 5301739535) (lf 5301739535)) (node (lf 8634058123378647646346) (lf 118760812511306) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1657395039200723052) (lf 1117012567442522202)) (node (node (lf 120956816408716) (lf 8707628889501600137224) (lf 120956816408716) (lf 120956816408716)) (lf 51133264076821) (lf 16846250171) (lf 963882480913006668)) (node (node (lf 892941) (lf 990899676335603732) (lf 892941) (lf 892941)) (lf 53332555767885) (lf 3244331) (lf 1117015864970772576))) (node (node (node (lf 1105927) (lf 1099000913752653832) (lf 1105927) (lf 1105927)) (node (lf 1026932878448541828) (lf 8707836073776157229098) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13282196222757368004680) (lf 13086916624)) (node (node (lf 5570256915) (lf 1098986074036666436) (lf 5570256915) (lf 5570256915)) (node (lf 130305886871749) (lf 129757136912476) (lf 130305886871749) (lf 130305886871749)) (lf 16846315731) (lf 117659824472080)) (node (node (lf 1237135) (lf 76968230027276) (lf 1237135) (lf 1237135)) (lf 135804116164807) (lf 2105535) (lf 98967724130350)) (node (node (lf 102816619602099) (lf 1098993765584617492) (lf 102816619602099) (lf 102816619602099)) (lf 778319) (lf 3162439) (lf 1008916280579457096))) (node (node (node (lf 1122439) (lf 1564692) (lf 1122439) (lf 1122439)) (node (lf 48933166964805) (lf 16375513144) (lf 48933166964805) (lf 48933166964805)) (lf 1941613) (lf 13087801530)) (node (node (lf 1237139) (lf 1564776) (lf 1237139) (lf 1237139)) (node (lf 12322848423038629232654) (lf 1099008059235991656) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 136355885383860) (lf 119852807913488)) (node (node (lf 1368227) (lf 9395699724) (lf 1368227) (lf 1368227)) (lf 66526963769417) (lf 17249018081) (lf 9150666020136072118318)) (node (node (lf 100617327796375) (lf 909824986230177828) (lf 100617327796375) (lf 100617327796375)) (lf 843877) (lf 3490135) (lf 1117024661869101168))) (node (node (node (lf 13624369291) (lf 12818645028) (lf 13624369291) (lf 13624369291)) (node (lf 110514207752328) (lf 8707836088069808390212) (lf 110514207752328) (lf 110514207752328)) (lf 7584211047) (lf 963880284506996808)) (node (node (lf 1269787) (lf 76974940848136) (lf 1269787) (lf 1269787)) (lf 981902380672499858) (lf 66528306077785) (lf 117659825045590)) (node (node (lf 102816082649227) (lf 107756703219732) (lf 102816082649227) (lf 102816082649227)) (lf 138003542139091) (lf 3293453) (lf 918844287226576968)) (node (node (lf 9224227823600260169882) (lf 13556596772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990819) (lf 3342691) (lf 9150666034429723279432))))))
set_option maxRecDepth 524288 in
private def p18365 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x56c0be43bf87720f42123c213048d05b60ac816c82d305640b4416b82b205aa147c215051d05960ab8164837b05740de4229842208a2113c211044d08b6108822c85ef085c17b4245842609121bdc3bb06f50b861df82e086ef0eec1bb45878b66161a2e7c5f30b9d16c62f985e28b0b17cc2c2400b8b62002a2cdc5b10b3515f62d8857c8b5316c42d4456b8bce15aa2f2c5e70bc915fe2f3857e8bab179c2ea46098c22183a2e6c6110b99176e31085da8bff18b431545c78c5a171a2d1c62d0b4517ee31985fa8bc318cc2f045d98c6617622e4c6330b9117f630486168b5f18242d745c58c3a17122d6c6270b5917d631285f4877b18941de45d18c4a174229ac6350a6917ee318853487cb17ec1f245f98bf20f922fbc5f707c917d62fa83e48aeb17fc1f245738bfa0f92005c575001515ae2b9800a877b15ac005437987760de2199c3bd06650cd61de833485bf0efc16f42e3877e0b8a146c21505190a4610a829085f3085c17c43cf87720f3a1e5c3b907950f361dc83cc92070c8c4814b6982c22da2301c2190c0508f610c823c87bb0f041ee423f843208fa5aec16116b92cb60a48b2c8403130c1004b21843a2c82585c21116152c561098b14961300f45844b0184322c020d8c20b03610bbe1e382ee830705840c1418782c2061a0c2c161030908ee10c823a870f0f0c1c34237843208da150c21d05410a6e10e829a85d30f1c17442e7878e0b9a176c3c705d9079610481e483d308240f442fd843e0bf20ffc20703fd07e610381f883ef081c0fb417582be05d20c4c1610311072e0b181ca860b087c18242ff843e0bfa12cc21b04b10d261e28348868f0f141a34345878a0d120f1c20903c5079e10481e6839f058c0e741c982c607220e6c1630399062e0b0818a84b7086c12d42578436095a129c21b04a5095610d8254853b087414e429f843a0a7a181c21f06050d061e2834086870f141a1420d840a08321ecc3c107b12dae24784de871f0f0c1c7438b87860e2a1c4c3c307110e361e1838c95c3087457043d787820f5a1edc3c107b52d9610d8b6496a3087c5a84b4582c22d12090c16302412c361048b0c8bbf17cc2ef45ab8c4216aa30cc4d1045616ec30c49898176263a476c98911d92da60d48079030d2d9e2c78618885f10bc28746038836180a5b2c0570862096a539c0a501420082115c2110455286e10484ef01c6079a4c5c98b136f0c2c19283211335262e4c58319062a26724c5c9b7065a29ca180c21f060126264c4898b065a286a4c4c319062a26225b1c31914e929de196831914ed0f4e1dc83d2847b00ec11e4b61878a0f041b84b5f891a122c2004b398412038c0f1461f8c42187a3eac7d10faa0bc43ec4a2d834e061250fc9c7150a0c5c568498f842200d40698b3904550c06261830091db263c5168317143d219643288ed062e2302180c0cb06012d7610e845b080108fe01e823e83f7081c0fd4b5b825a04dc0794b59826a050c0794b57969e2d560a5813702352d4e0e7802102fe04340fe4b5187860f1417e442b885e10ac2a741bb82ba06ea5a7c14b01e52d3610f83009697108c021843f169301745a3c6050af7179c2bd41fd840e07f208ec10502392d1622d808103112d0e204843e9683125c249840087bb158c1ee4b3f8a8214dc28945bb8bce16ea59ec12d026e03ea59dcb0301a5163e2f3858e967316f42c8c5b10b212cde1f883f30a452cd61f483eb0a451776102856702aa0832092c3bd0b92173431986110b021774059812506692cce2b383da9663120c101809d03492cbe2418465093d2cb61dc855b07a12cae2b38b2a8b4f18942d34b2b878205541ee40fd81fa29bc2098ac681fb10342078a7081f303e409780fc8403032c18241dd84020772594c02b0451169631985a4964f054404bc0e501f5024e049800f012d2c8e5928a6f16462992592cb2505520a9c4ba4b25954a0ad44b5492b926e0a9c4954b23855e0a9c4b142eb878e02a41754b2180ee0a7a15bc927126e0ad447f42b1856229bc159897485630ac415b8962963f25c455f82b514d517c62f985f0963b038c0a880fa9637081c28f848b0a9d2c661e182070a42153a090c4c30196072a08fc11f025a048258bc40b02c92c562138045048d2c4e2ca85798c4e15e228ac04300b9144628a85390a212c4601c8090961f052c07b4b0d89f203b40f34b0b882600d4196822c96130ff41f5823f859208fa583c319160b02f406a4b038b2e1636304858c960300f411d4aff80ea023a57ac3c107b9167610e845b01020a72000c425000210fc57a859c85d712641754afd832a274a57dc3c709320bba11cc21904712be607180f295ef0f1c17545c38a6a128431886330c1516fe31285c28adb086411f40058ada16fa000c005000210940b54af58c4a1802579c2cb14112bc6014802713012bae10c8aea8ba703940a345718ae2174a577c4230489180e163823e8adf15bc3014aed843208f2575c41d047d2ba6312859c8b3f18742cf4ae7816e160e2f784798c22160a23ac47907d211d2075c0eb01ce0082572c0e101be0082571c09d01690ae623480870571137e1e1829305d5136626f83eb09b12b860818107053d014e0278053028d240e184831b137123d657088f5004a00a449f48f595c2240c01788f495c3009c016803311ed) (ReplayFast.packedGroup 6 0xdc4198164904b20f4280882490a714041b0484d80662f4a421c2691077010c5e948398a0222a241bcb97087520ce2ca856f17d520b65d18164903f0c5c4c7445d88ba22cc13485f688bb3074130826f106d111e22e88bd10fe23c40bb8839183a23241318037088e23441538b830421062e03a818a888f111c0c8889688bb207c22e88328bef05dc413445d88ba05dc41d445d88ba17dc0bb882c8bef111c0bb85f688bb0a1c22e4823983a08241058421084605d4025882a88bb1514103854d0412082c41183f108ba05d400b8182906f05dc4154823840e082c0c8818502ee208a419c81f104305dc410481f903e3074461481f8b6621da400c3f102e916ce014844987a209a4021881c888f081c105845b0102062a02dc887183a081c104820b00b60f9c20183e907d6107420d8175007e005c00c804b031620042248447110223cc0c8889a888f081c10481cf0416062c2238869111a064445344479186237c10984af02ba0974103820b0316108c40f80050bea111c2d9889905b2111414e8890903f164c43b802907a1111e2118213088d1126443805b041608241f38175001a08e2223c0050bea16cc224844705b20a744694801907620842fbc191104505062fb843e82672e5c21e405b910e016c42181330a9630740a0834b068e0824105856d001a004401d8175103e20ac1f98b4d10660cc418688008267221c4218837028204cc11b827901e5212e224828e906f05dc41b4845802215b2421c05917f5016e02d88869083102c5cc83d0903b2c4c02e456b81762fca02dcc1d040e15340a28209041615b411b800d001e0044011803b007a05d41f883f30842062c02d82ed0539016e1038209039e15ac40e821500da217c41788c304ba21dc02182070412073c0ab805b000a0ef412380bd01760cbc5a688a280b715dc043805a903b22440c788748ad7214c420884b108e213440e8843108a084c0ae80bb008601bc1e8856b0b313076104820b183710c402b8174983300cc5f94c1787e2005c0ba4c1584ea08f2609c59b02c9304619b8c0f809a0962606c4ff064a1342605c41d047d3026165856c980f12dc26b4c05840e0824601c0cb0986073a600c44f08dd08ee01d823a97ff00f42b64bfd859608ea5fdc141026603ca5fcc20704162fd25b3c0d316ce13425fbc4b709b92fd603a818297e7034c58183d097e3106c163823697df107411e4bed80662f925f5c26108462d0a102c4a9041608140dc4be9883a2f9e13c823c97cb2cec0b24be38b062f2a17dc2fb069112f626084bc97c310745804bdf89c60d5c2834bdd890612825edc3bd17b3162406942e18292027c17083d297af09ac5a14bd5805210545e9c05d162605922f1c1110a420e2a0aac1550bc52f462aa8397077d0e561ca8bcf85122a825d2c14917492f3620d8470979705241e94bc981da0d22064c101022d031606480c5028d2f1e0828116978b081c082814697870eac1ed424d814e123c1264bc1820a07f25dfc16f03611df60c384910ef92ef624c80a905d92eee03a8bb8971f2e3c1144bb988a2061a5dbc13916d207f25dac583016518562ad81490c292ece01c808e8b0f02742c385f285c30b842e6c5cd0bdd2ec610f821d07112e76082811a970f0a4c5ce45cb970e172a5d7c10b028d2e7629b853b071a04e457b45f78ade17da5c7c43f0b6f15bc2db47a1829e2e3a3cfc03d0c051e5e1038b9c8f1f00ec11c477d88b62bda3a2c563163d1c161b58b2a89b70fa41fb84da8d8f052c08d461d8bb617b2126c24d05d905ee0bd81fc86c31df4382814d0d8e18743cf856716560f6c1d783ab0f1e1e5c26c84690e8a26cc563832d063229bc558803d161208e41b082fc8d8f1c140a686c70c3a1e7c2b383db075e1e3c043846912ea1d160db84748c3b1e84363861d0e892eb62a184a8975704b410647a1836e1e825d4c58317252e9e0a783af171d2e9604f80b297472e0411546158902027c30a4ba181ca0d225cfc1010206008230ec55b02922e6c30e8b2c9737120c04e85e90bde169423c860916622e6c0594b9d8a3607ec25ec4bd0a9d04760a6811c9737065c24f4b99887e2e5e2b785948a3f147c0fe4b95813a120c30a4b93813a02ca5c8c1e90a8e06c25c7c56307b52e3622881849717088c5324b89883a2bb22e9c3c50ba52e1e2ed8334962f2c5c24f474583661d125c2c03d04712e0e0b28b818b3616f25bfc58307a516062d2858096fb04fc0794b7b81d607a25bcc521071d2dde1db838c96eb038c0f34b73833a25525b8c099015918ce098863296df038c0f44b6d883608da5a9c14f075e0f6a5a5c10707192cce218825886f7145c1bd4b2f85260baa298c149013e120424f86130be216142e783d3016a0b8c1a58059048209f2251c1110a420e3224ec4a30a621272594c48104860b8a58fc15306d62bd258bcae707a52bbe1df8ae78be2184a2c3c587016928b628b83788c6b0aa44f74633827e03ea318c583016918b62fd85e88c5701e40408af68c4f05240438ae7077d01260238049028d1856059849f0b0f161c30a4625891e0bb230cc4130c3118862fe83e48c3b0e843cb4617891e12a2308c16316a5183e1348b4a8be7154c59742b185622c7a2f3c15f1459178e1e08b328423084459445b384262bba1e8c157162d069610181a482fb)) (q (ReplayFast.packedGroup 6 0x3064003884c8b1700cc0b240d3817a0c3406944d1863213420a1c143026a03ea2bcc5790b1516e601b826b105916360a1813501ee2d6444e88990846228c46388571116217405e83df01a616342dc88c3110a219c11548c384f214f42a48be91185222e2118425062e0c644428be91115227642b889d10bb00cc42e489d90ae1524211853d16b2228c44e806b10ba15ac5b0850f11362fa446383171109238e01b882c90bb0f141e3885c91bf01d40c34803861e0a9440148d780d609fa258c41b007a2ff20dec03d15d9030606084b1037916de2db8b4291a709ac5eb85b704512346012860e919b12b426848a78832229a465c26f04212326212843c90e711440c4486784de098413588c51062228c46d485d884a108c4338b6510e50bd61de82f50be9215e1e283c7084a108c42b8b6510b9230e2878b6091470f141e388a2916b027c0a48b7f016922161e283c7084a108c4428b651169222e1e283c711162d9446648bf88a211c245ecae7093d22de01e841b181122ce1e283c7116511761f3845c9167013413a825491630aa411648af80220bfa456c08108b60a82454c017011d22661e283c31131229e25c84dc914709dc449489f95ce128244dc4b716a1226610f8200912f113c14d489587820f0c1d84893809a0952394c3970e512246290811103f9223e02b8b32910f157428948818b6e10f243fc407181905ae022816a8a7f01b4156853e87c70f8c17c487b833a2442436c5470951200e1ba88028a97114423b4235889e0a72119c45b053d016e01e803b083a106c11a823300b6152c436831912ed21b62a583191416152c18c819d158d21ae1d88107076d20861d883b70c37041c1c745d7800e017202dc86b00b6152e2a589428b131094020816a8a9726cc0ce8980851f01b4222828e80b70fa420183e70046003c006886d00b6244425680bd042e055c2c489010a960bdc17c832f06e6096414f88fb11fa108c22283e50b1a2c1a2a5c54b0bad16260ce893680b702f4201861b17ca0fa41f3805a848b108c13480430489016e58285890ba212b405e82f705f20cbc1b98259053e034c2c585791042016c4fe4821904209a44fd48218fc2145415789f88c3702f45f28821095a186c26885011289208605e882090db21b405e8c1912a121b6563819d14150a3e157828e90d726c44358adf142e06744be486b87d2100c1f3802310d6285449e897b10f612b405e8023001e003417b82f9065e0dcc12c829f153a2aa4021806d10d921ae435897290f7304c2eb486d82ae02f410b8bda90d70674503486381ca0d0a42cc4f917912126129825b009a0a12423c02f005223e2415c4170ecf00dc0b24447883213720c5c4470316211c0e8803f1056076c42447618176033a0c5c877088e062c0c68bf9111d062e0e8818a8aeb113c23b418b840e1d9c44f803f040e08240c68575062e0cb40c581db0ec1062e0c5819b1161062e0c5889b112a16a620c8bf68aeb2fe442c41bd837a16a42ba485f87d2216e1fb84d69057081c104876090431644069444790ee111c415882110c630144758855862e02f401b8be4909f004441cc01b012120be00b80909057208445e4827863202f459d482587d62242411c26f00b9208642f88b7006e0f4460288d70b32163c05e831701a9062e103820b08a2062a2a5c59b07a114fe1ba829080b709a428a403f90ee221c02d803f109e063c449403f90ee14fc443805b007e0b2c4718191112514fe44381770a7e22dc443887711be102c01f82a3183a152c11485bd0b3614fc43b83d111bd14fe443817710ee00a441742058a9a14fc1024801884610f2302c4b7169917de0b28b810451152e130826f105511761f8847680b7081c104820b030a305c0c1403f80b600fc223c447081610244364447917a105c43f403f91be221c02d8605088e307429f82090a96082c01f84fd0a1e106422e88b310f6200413483f1104e012c0ba445d806e059441985950ade1174137886b0885117660e82090416208c415843b0096126c42a403f910e016c302844708ba17dc01b81650b2a15bc410826f0412082c412842102ea00fc5ea482584de2d0c28088ae9043111c302803702ca16542b78c1d0412082c4118821009605d41f383f1104a126c2394825887610f42808261115920862628c1d1056209441945f7910e016c41085f702c920864438c1d00b622cc21185950ade208441c843a904316542b78887183a016c45984230412082c24d8839087e09a4413804b104205d2400cc1d1166108c400846f0b2a126c2b7843a88bb221c02d8c1d08ba216a43dc887183a016c4598423100216542b7843d10d7126c23a48018412082c0b28029104e11dc025880090b7221c02d860510d6181c2cd8165006e00cc42d486b910e016c60e886b1166108c21e888700b6111c45f849b10e3106426b83f708dd17de01485f690d7221c02d8447183a21ac44b88ca90430f9c410486b910e016c302803702ca16642bd851502ee20ba42ac17510430fc42374605888e21b4410887f0c0a3074438886b112e22042808bea8c0b3074438887f04c218142dd887b10a9225e20c84d711230fdc23b487b806a08ac18b832d10f6220425b888d8832135a410c4fd183a21c443f88210056183a43ac37d05f921a629f854b0a1d20f619689889067) (q (ReplayFast.packedGroup 6 0x87410c83f907da11c416749f187ce227e44f82e6824b090c09249cb93062a2249ec3af110904960928b2891df138c1ab88ee8c1b0f9c1f884708943183425048a3953e223c129888304aa0fc40288bc5031206c244fc25900a22bda14dc4570535215622684708fef155c44f47f582ee03ca0a1c14311c1035e0a9836d0abe2bd2068c41710a9000e06b800301a113e64cc8261134d103e01388a285f7105c20741c389e6070a0e3c51b038d0bd627c893c81d303a417d4217842e0bd23f6c7ed0fea1ff41a687f68feb1fb41ad87f48fdb1fc43f983550fd9065e0cb8c2084bf097c531826514d921e6026887884bf097c1358a94930f2d1416842a5854a25aa2fbc417006e17da4c1cad5062e272a06ac0d513e2261a06ac315065a260a044c0d500120222528c035006e26024fecaaf151e09a449748bd8ab622f44fe484b8ab62bbc24f4197832e06445b941979292065c4e9406f80de212a50bc30d063e2b424cbc325063a0c2c4dc49958826285a4c9c993132e0c544ca481f817a207a207c40f08122852208c40b0822105c5434a4f94120a9c4ff4a1194220cb418b8a609423294418c8a4e93e30c5c508497f93e225fc18c89f68feb0d443fa461997420dc207dcae501f5130e01a832d0c31032e26180ca984b102c426409786ce025a611c0f301f203941b84c2192ea064c51e4c1f818a0bfa44fca9d0872227a60ec9b9062a267a60cc9fd15cf2b9c24e4c1782be05e258bc55b162d304e21288408b730c842dc427d8436086413e4a5585522952606c3ab1695297e1b180f694b7296c27f8a5e9813295c55d8501156d30162ff852e8197032c181426394e22a641318938978706fc5e181fa97fb155c36a4bfb829e2bd2364c4e30d912fde1308800926324c45488269156d2fce4988a6904de2ada54fc42904a5200e54f8a691556200c55a47a786be0d543dd40dd8f861f5c3e580dd0f4d2f96229829c97b701cc0388146931f138c121898f06692f5e22a818697ab09fc142836704b52f4603e81469793052c5ab811b00ca017c08081030042058c0e84bc3826e079a552c4cf0df9061622a81848c3f0a2455241c7838e187a424c84904f503060ae80c0975f112c23841e582be058c0f24843892a210a4dec22314d10c264de83091345025600a801f01290d0610f821b0681070e0e18b7497470d743e74b99820e04625c1c0ab028d2dfe03c818696c32d341c742e3956e29a41308a9081bb0374171473f86c2133c39f42e38486139c1714a5394b6294c1308a4c968715641e94b3b81ba0cca599c53b0a8e143a582c9730a0225da56fc8ff12e609bc4b145cb8aaa0e841e742e38b960b8a437c86f140d28de51b8261146921964328a7090df21bc4f74aa9871a0e1c0858b4c953b156c1e949fd8ab60f2a4fccb6504fd263e09582e2931324444f7826f140d25f6211884092f700dc116493d81da07a2492c937158609a454b442782920d7c1e980af8b0602ba0b5c42702d5099e1338a94921f285448d826f13e92406164823891fb119440348fb940627bc136891091f304440ff48f1922223c44f7433d80aa0cf412c47d98fa20e6c3ec48a9801a22a2479c2a7121d23c613189fa91df090c19a48eb8036023a474c16f03d123560b78b6e8c3f04140fd460d8c3e1832469c0750121232e02682569103220411448c782020332060c2170181230e20488d28b7310242dc456b806615aa419c409106522c620c8470908f00c445844f1806e211a17dc4f105f523060a78bc29177108c2128a209157102446548a384da0c8c115489d86fa0a7a3b3c4090ecd077627281dc91170eac3d04889820e0e2a442c14f07ad220e02a825490fb04dc097811890f7114c15048798852095a429c051028d211643c884510a609a45364845908a249a43cc879108a249243cc85314c521be13089fa90cb2a641308ac490bb23fc43d893690af02ec5f6485384de098c54a4845926a098449448438922100241fc3a905262e1c1ed812d02620e342a18af6907711942a9849e906b027c24082e2906312e426b438380fe0e0c14f482980ea0622394c3c3175d14fe0a6820c88932b94079428b82922f4211fc2ff07d62112100c279047d06ee25781ba8287050c0bb88888287050c14588b910ae11241348861040220b443c444997d220c21f1c7290e550a2e42b826108120a2c4308035045616f42cd816510f10f1e03a81a703050a2e1008860848b0dd41f1853e847f0f141e18b5105fe0fac0088aec840308042248033081608fc42b82450516210c414428b913600cc205831704c220ec41a42458402226c224840b10ae0f041e2828b06460c5c474883309fa0912145c23f117109160358370840308fc1e283c3048a230418c88bb043e0804460853d0a9207542878853115509162248033081608fc42b858d07820f141e183c7065a0c8c43288ef05fe2d4405c801b09560fdc15088d5106613f41b8824500d620fa122c40b02ae084c02181650b2600141de85f505160912224c23f089221bc19688828893112444d887c889308fc18b886e847f08fc1f58b51083a236418c88e6847f08fc5f388db064a0c3446c889b11cd08fe42b885d047e20c447a844910f12176442885d11b9221644d88dd0656239a42ec31311b1215e1e383c511122d94462482d8816) (ReplayFast.packedGroup 6 0x19662ab85590d41036e0d980da8c6f120458b45cd8436087c27284e30cb221643374531976219c2179c3ad0ce219b426787d481b706d406d427d974e007c10c8015043a023c16840db81b6199c13e866505e6088c336427d84fa0a0610c821b00d60dac14043bd87562ec2179c6670cf20fb41fc821908e6119c537427d81b6199c31e82ef0cd619e410c86750ab609f4233853084fb18f40a484810cca09f433d82e186be1fda13ec63d0cca1734337821f1651036e33c82ef0cd618f410c821b18c6016463480db108a199206dc05901b60dbc13e40db84ba19d42ad8149090218dc107867b18da19bc271835507a60b842f685e90bde176c2e48479106a2e94021806d004a01742bb866d077a036c179833298db086c10f80e506ce0d0a635c15307b1318e177866b0cf218f4631867518d303743234c67875a2ec2177c49905dd319632f85170a3a19c2631c09f029202d423c85ef165a0a2c1c886711762191a177c21b043a02a41774c61843e0d641ae834f0d462ca434d4bb1820e2ec262fc48f05cd2bee0548afa98bb07f429b853e8cb7196c42c869098b706d40c34c59970a046262bc14b17892e660a58b9897470d7c1ac87d28fbb2e8c3ee4c5581ca0da407b4c5385862bda628c3631655313e5388c4d936a0c5c5594c4b891e21e2624c44b089a153a5c1cbdb1705157e2af8bfa988f0c8c4714c458a8e14ec289429981460a62208c41105f627d420289f2863b269418e899e988710b4276825a95972b2c4b9483190620742114c03504512d0e204842511010a6614c8af691c7105c471405b8472016c11b4b2981ca13b41b483448b9b027c1a98b290b9a1b4a455c149168516de13785b7115531060a88af888b710c458681748703115c1c0829e8103020422d8186987f12dc61ec37d060530ee1b78a7e987313bc5b74c378ac230a226ec3e907ee13725b3c4bd039d049e25680bd16cd02de13a8bee816302c409380b6986b0f9c1f984dc8c2b021430a4ae795ce2cb25e8c18300f22f42508c55b17361b4a4c9ca11132530ce13c878e8c6b18d44ff4acb94da0ad45614a55889e0a7a2efc95f14aa293216bc2d10bbe0b5a4cac19f128911be204899483c70fe41f6846e835b05840d641c18382078a53fc06b01f10c2618489c314fe0c5c565430986120c8c1868a7890cf219c47042f9895a0be2600c41b1801125e10584970a9d30860878c20986305dc13f4c2f81ca03d60a580f4985b14645d0838c985710642374111822214840fd4c2982a208325efcbdf04f50ffe1f783ff09ad309e20e82369743087420c8ba097bf2f7c2b64c218216008260bc13905ca0e3a1eec15307b90d2617382e90a8e04fc1a44b798a8214dc287451d82222de228cc5190a3a1002608c48f15ed2ff619b837d113a0fdc17e4bdf80760a0a1c3c44d089e0e1a5d0c44f08012e46252854e96e709dc6084af5891e2bbe2ae84a895ab09d411c4ad180322d32557c07100ee2bda54ec5630c2d2a6e2828271088526e622282908c3b2a7430e83348c57123c3158bb893530824277854e8467020411947df80ae1f7a1ebc15307ad263e276850e9147158c24783db02620bb241fc013003a0242029c05302e91f7e21882568fb31e0c25fc4cf06c112ee25f84bb0a9d1f5e25a84b30a9d1f5628b839b0a5d1f2e0fd80cd0a42146c17e47ab89d613a420047a984822ef236bc45110511b562b0853e8da7156c5e546cf89da0d1a2efc44f054116161298a9f0a0f10b42a744a188362bb21ecc55f06da0f620d6c15f036103761d780dd023d04961f38aec80a3014412a41018872120c2508bde81bb0ebc0aa893d06d60d8c1b6834b01160ebc5d3814f078206e408080dd0daa228c09286d10d9a1b4c36784390486141c4d4832b153504960a7808d011624f41e081ad0dae1b540808085075e2f240928bc501321dc42c280590bbd04961d7893d06960d8c1b5810101ba06b436a8bc90249161624080b10b0a184c41d41258f5202143b681250ee91b5e07785de8dab06b45d381b9127a0dac1b1808b011a053c1e080a909320bac5de888f036205845a28ae51789177e3ea80f2835b03740808ba7127a0dac0dc83630696021410e82eb0cca19bc31e866b024b138c09240dd927a0db433d893d0116023406e80ef0fa9037606e893d06da0dac3e140dd8202053c5d3893d06da0dac1e081b906c60d2c04286d701ba2f143d540dd8fae02640d680a90f96120409280dd09c207a2080cba7127a0db43ef85df0daa04023eacc1715c91b562ef8ba7127a0dac1b1808d075e053c57682c107d610741ed8537181a0bf43ea87d9099e2b422efcba70fa104061e08ba7011624f41b6836b03720d8c1d7814f0202177c36a88a309b21f04267886489f313e44d846d584160f0441f80a9183d177e10f8bc882032e9c04581b9075e177c36a8137027204140808b5b179205dc1fc83fd03a206245c881ce8dab0ebc0a7811a8c4700cc0b28b03019d177e49e836d075e177c31185df0daa266c19584d914f51b56188831309b22692311c99f14ea0c6431145df875e177c36a83150c451b562ef83af13720cb4311c4d9143d177e1938329061e13644df45cf835a05e2092c09f0249141e36786cd0daa1b4c36b848109c62ff421c85070c46177c2e7898e90b7106442d847094c3)))) (q (q (ReplayFast.packedGroup 6 0x39c0e0421f857e300210ec491053107e600a81a3002629ca044c02d011106b61928a168247156c091415f82be058c0b0865d077219120a7c14f075e0f620afc16302be074c61b83fe82bf058c0b0815f0a6e07e432b415f8a7e190a009c21d002606cc31d4013802608740d681b5036619a433b83ef07f60584238819708ca1852009c013043a06cc339408f86b6172a009c163002614dc0b0815f043a14ec0d8813903fe159c32e4013843a087c58f8153035a2d4c0da83ef003a0fec00983db07522bb415083ef003a0fec009808e843f087441f81b507de0fec0b08473032d06b6054849903590876327864d02c6058429841fb8a8214e45d581fa84370cdc44742198a12142c2a7420f89d610ca101c3b7071104a609f80f6824705245ca40ff89ce03fa00ac015186e048a037c5bf00dd036e2d68594803f15842ae81b8802b007c00a40bf80d605e204ac333025228b200ac095043a087c06d86610a3a154434983bb0a2e080c00a868d05de1a8413e86530d2e1a5424185c30872083a00ac0bf002a083e140867c802b086410e821b002a2a341308aa2802b087c10e86610a3a1a4c05f80150d12086c1078a8f06ea2a4c1d78648843302fc10c821b14c60a0433e820f84860d0c34840bf843a08641168a65045a0d3404a821f043a198428e86930d2a0e5c14585e90bc20dec28b8377017e0eec2a880db040617ec24384850c7200541078289099a131c2fa85730b6a175411382df05ed0a261fe83ed09ae0a22116c695069a025410f821d0cc21474349839705160eec2a885e90a2e036c10185fb090e12141fe83ed09ae086c16d82dd05ae2a6404a8551002a18e410784cd098e17d42da8227045a211c01584270c7d0b5e10c821b14c5080e101847a851715641e54289843a2a9a00fc09507fa0fb426b84cf0432087c6274015843a0a8c00f8219002a0a240488b2285130fb41fc847684fb0d3417786a10ca618fc34b86d3090618b2047c471011e0b4a06dc0950436087c06d422392c6118c4b641e3829222ac0438ba881ff0bc459d40db89c6139432d40958c82025435180db0d161a641cf834d02920f342f78479010e2e4c32a82ef174a1a3a06dc09501fe036c32c86a5068217bc304849f01b6119435240ff812a1a8c34c80ff0d3e0e4c06d8659069a0f2a07fcc670c95036e10e821f01b6147433140db8d42007c10c821d01fe036c09182d7059e2eec3258663020a317207fc0950d321a7c1fe83ed09ae0ed407f869d05e2088c10c821f14ce0cb455940ff843e145c04a86a30d320e4c1a68641051617a42f081e306f203fc33182f31566081c04a869907f2086c10f84cb04fa18640a585d30a822eda13ec219043e09744d584c314cd078e34c821903c60c6418b8a7083c71a6410c89b5062a266204ac1e3012a1a2c2d8827c8447087c4d5409583c61a6411182890d3e0ef404a428983c61a843478219043a0a24532422384461d143434463862a25da0f1c5570d161a9434c83fd07da086410f846309ae078c5638a6f062a2ac22abc5570b630a8c2d8455794c20ff41f684d70d161a9434c8219043e078c1d28463159e2a0c18a8adc85bf17a42e485ed0bb623bc121812b05bd04062ab81008b6f05245084535829218c204ac2a307da0fe410c821d08ee0252298c1f703f204b429b820c8a5f30142f5430d861a29d2183c307133513860a5811706a304dc07b434d86a20d2c10c821b069a09ec2978680869b13841a9834d0a6114be630869486a30d2c29784e106a20d3c1ab853486a319f41a880d70d0d13861a584e10b6e1a6c348834b0a5e19fc1ae80d70d3916de348834b06b214bc33f45b18c960ebc34545318a6219f229ac0d70d3114c61a5852f8432086c13d44e18436087c4314489827a153a23dc0db0ca50ee608281f6872b02f43114349884616da1a0c48309021a3c177865485e7086410f898b1502271418b8acc81670524059412382460d2433a864707220e5c2984123869219d42aa80db0ca218f404e8149077e17bc23c8123010a02ca091c12308be086410e82d308d2199a091c66d069219d432382f3176219c41cb847b0aaa0ee424480db0ca2080c1a085350bf617c42d88629077e0f2c297812306160de21a0c3490cea191c1798bb10ce20e5c33286790aaa122427085cd068219ec1e585eb0bfe14bc262866a85e70e5423d86650cf20d2433a85550772191c24480db0ca2080c1c8862f05e614bc33d84c50cbe17a42fd866b89c21574287465f872212241a486750aaa18bc297866d0432087c4db83ca8c5f19b41c8847b069219d42aa83b90912036c32882030c5e18a42f885fb079613841a0c34b069a0d043374395869219d433386650cf2191c32f8bb10ce2087435083950cd5197e1a4865f06e60ec23fbc1490fab2ed41df465f8ce2087410f851d0cbd19961a486750faa0e4433247d5869219d43238bb10ce20e5c332c0db0ca2120c31e861f8292212a1a4c647077a19c406e86670cda0d24350866b05121d1433243498c8e03743368667077a19c410d821d043e19e40f184630c3e19ac1a4866f05e22ac21a1c0e50685122610e821f18c911ee06d86510436087423d848905ce19aa04ac09516451a8610d821d18bd19963338219043a2e2c33243438436087c1b183428cb31964351855b0d49) (ReplayFast.packedGroup 6 0x1f2a214c4250851146e1448432864320bc395431b86360c8218ec51b0c8e0c7228dca7d15020cac4ce43218642146a32acaa112e20aa453542df8626195453d41e583ca0b7a40bc0c7028d10062008816906f07140fb483597461f0c1ad87b88ca7287c3298b63061d20be1d1882e82870d641af8142905f0e8438e452f8aaa14bc1df481d926629ac1378abc86ff0dfc1d84393807e0e4a2bac2bf0ae9204e134891087130bdc1c44811929a064c4eb47eb833206344ac424586260912075c1f11719020e09b808301d506fe0df81f68fd31fa44ab818d12951fa60c9819913a91f9e13b820e8faf106438a47ab906e0f423cdca3b031e25ca3cbc963031e28d23bec62b17721c8600b825a8e2b118c26b46a38fc61a8c3f546df806a24fa27ac4f5086518d631a89488d4b28cc4ae818f13d11a8e1aa87e68d43081c0a3469783361a5a34fc69f123516362c687168d3f063448f469d8a7221b234dc50f17d2144a34cc19b032a242234bc19513b11a564ba8199141116c62d8894a8d27066c4a4469187ce0fcc26b468f952e29bc1308ac28d1b0fa4576468b804e049a344c18d147d1a1e0c68a3c8d0328d44f7819114dd19fe13e80f68cfb06744b4467b895e282a33cc459061516b62d68a128cef06644b0444996f2263c2244675801e0a720fac1f5027519ce22684768ce311740ba466f889e2bda336c64516e919ae22685228cd301f40c4451b8c8e271a198c3310a35199e526850114e1199620c8663897611c2217c42f0a1e13bc0ba46618a4223e232fc50113b50a5614a8af6899b1584266465d80aa096232dc39300a5196655482fc8caf0d9c617465586520c3a329c30f065a287a328c44d0a37146c12143ff872e0ffa327cac70a022b0a326c9670a022592062c0c51699192e1d087348c930cb41958a7c8c8f0c8c192831f1509191627b84f30485190e17b838c8c8306241fb81ce88af115c185463f92d2258c13089728927114412141c789260a640e381888c7b01e4055463b8296045a31cc0310b9918c651b8a3a8c5f021c355462d960a257a314c4bb08ed18860b3803f084e078425d82428767080c1d94619827204c408d4615822a044c0a3461196320ec2301c41908ed17fe19688e28ba7052c2e945fb884617322eac27d093d174601e82cb0121173620488808b9703bc078814680df01bc3004485890a02422e4c8870a22106417745c3929e14044a842f385e6051a2e0c27d161d15c660181d48a5b14b42958ac6881b10542c542a188ae0a821f2c1f503110dd6504852d1409091605e802d048a2f6217cc40d088a08541ba84ad0bf20f942e2857105f116c60cd85ad833225e214bc297071116361cb8714821b043408480208b0b0d4c3ba42e380fe0a7a12fc25f05c515ce0988b7c8aaf082407181468a9f2244065420b841603940a585d301e60194179454996ba1144169453d84e6086a298c15301ca297a28cc1f90361145e13788e28a1b010c13483428a0f0bd4180430f8a0e0c3c4df832713350c3e18783111349141e60e89c689cf01f40a344cd89de143a263c14d178d130e23284690fd1034e20c844709ba12cc25a83ed08e1015606980548683034c1a043ed81a60fb210cc0d3043112f60698b828977034c624449f81a6315a24bc0d317a112460698b668913034c24b448781a6307a242c0d317b511ee06984ba88c7034c3eb444981a61612029c0d300a510ae06989a8884f034c25e43c581a62f12062c0d301890f0606987968093034c024439381a610aa198c0d316350c2e069854e828f034c0a34201829621f407b413d85d61df209ac3a30725034e09a886701a504d606988e10812118a069cb59026a237445c803b0c0622e409a88dd08920af418580d311ce239446788db081a1114100813d11b10c2e45c80d316b214f41e083c50a9209e4213420181a622e44738b5911662314198830b11c20d2c06988e70a7a0f142a484ff0a1a204a09ecb591166231410988990402218409e88a111b60574470858d0c4221fa224c135112a23720a1c3531025034e45c889b16b22fa446c88db16b222cc4628b59026a2374605803b083a2bb44288861005a050c12e84490b8216440694473800e188a231c861103e236444d889911ce118c450446f80522102231c4131079116e00d8188848b16fc2e8824488930cc458a42f99372002417c43c39056105c5c0897a826b04d4224839b07860f041d08730889304d41e083c307c5110e1d0839b0f3511062058622885300cc42044278a1e0dc2200c357102104f625584ad095e2d444524135872204d409e811a87ff0e8436f43fd8e460e4e39083930e390fee006882e87f3139c59d43ed894e2e421efc46b08da090a1ecc1210a390f3629f81b887972704481899e877b159c5a9405580aa214a1ddc36f110d0ee61798118875f14dc5d643a982962d6c08b437b814e00821bcc077007a0b040484377806e2074415434d88860f7c2204343804e01721a0c4290a0d005600a8c2c8667005428c42f7802a3082179c015173d0bbe00a87aa85bf00545bd40fb802a03ea16ec01508910b6e00a8bc885af00544214299802a2d02144c01516bd0a0600a861081d70054075427d802a2b92010c0150041090e00a8400827704ec244422d80ae116a113c41708dd0706205858a81cf)) (q (ReplayFast.packedGroup 6 0x153e344819e893f06744f544018b0602c21a7c2e705da04fc45c414388021fb40a1834e84fb058413e8189030e07e424f45078a0e153a027cc1b009e05d2023c0470155033609c80cc91fb247c55a43858c1a22fc1c248f392722b141348a9891d7240448148e994162b1c0ce897691cb11a447e48c3957e25c40ce8a04913709a44b4433988d2119440740c5867203120b6c42502d921c60ce8a2890db014c0bc464787ce014a1a0c34104b1190652789ee853f0714323413b80fe0a7c09d412584aa094c0068124870b057c4a6405382ce00fc57c8b5b00a50a7e1c2829e853b0bd461c837083df0fdc14e407d80fa030c0f786408e571cac1b0486981ca03da423c8f31235210e44781b109322a7a332c5410a6e1992418c88f02f116162c2876c8d93139436440cd827e03341bd47978126045424244f78f2e27ba244c4f709111cc639883608cbf197c4724393872605d2408c27305d11e56212850511851e2e4a887788e631b0c1aa86be8cdb140c1b0465f8a5619b2310c6210f2a0e943c5462187460e843c445d79062075a125c24b108515ee2bd85d68b3b21c4615850b0a1212ea221c4430e61071e0b081c685f30aac17c431b86960c6a14dc59d05350c1e1a5830689eb125427a4181814206020d7c455035d124e0b08492889321a422441c7838e2f5a17cc31105f114ae0b18620802b106400a4193832611d416582cd05460974326852b0cbd064e0c9841b0fd722fc4aa43e387c60e844754193832606cc3f5806b12951fae0358c40832711d403582a304ba06e40bc81a703ae064c1b047318e621e52399c86d08b51a9639a83970e6519463288bc08cbf29c42fb8a0a8c9b29ac2fb8a048327064c2fb864d0d4919163f5881081071914041464d833219320c9c1931135170e474813f177d07260e588470391020e04181e68327170c0c9865f13b1116e22d830a92af05bc0dc495592aa255a4aec0870d5106be0d78b7e91730b8c45c8a5492b305bc17a4955833206344aa49579292064c4e9406782ee27e2030c06700c200824a8c1490d6d140e6048a5b0a061414562494f88360a124a6c65103f9199e3338a6c929709fc2a6cc1b02f105160a2854d15ed25161348a929283092c24a82e6927f2bdc174849504b12406480832b062226aa48fcac109fe2af2484c909005b00b40198948921326040178942920724045568319135d24064da8ab306262b02370c9c115b20c6456443ff87fe1b82456cab515760c4455547ef961613e2113c7ef044e27dc20389f2914b0dec17642f785ee2292435c161115a0a56010837b05291e664cc89b104de241a1ecc3d903911cae1aa87988dcb14cc42546e18dc20e6c372464b8c961cba1ccc86b0c760eda09ac13507321caa47cc33716c9206609c8131022d18de5f9863704d609c4493463794da09b449a437b81460dea027c04f05d90d760a48636869f0d741a7881889eb093c27a48ef87fe1b0a0f9c14703e607323f7c227082a102c5444731872e1e4a395c1350e550ff61cb87ee87330ff41cc873091d70e6c398440188021fb22d8c5b113dd0b8e22782e288af115c0e54401828610022a7c54f180508d611a82a491cf045408984bc8923272c53b89bb062a26821f2c07d07c9116e22c81f108b61242452c333071d20be0208425114920364178722901318141c74357901a0d5c40445ad889e16b2472c64516dd147e13e8b4e89cf01e42734191832226421e0c3c10a3d238600888ea8e430234045827c8c5f18bc389468b8a02101c345421d843a1c8246ec0770559236e5588317136523664b6831712850a1e15c828715f5233e57b83cb014e096234fc11107611a6634c869e918b2fe433c8828810704fc04148b980f6051a14dcbc111220a6a459c5f7141e0c5c4c248a5969210f223dc47b05f907b6006825881b707b406d816483d31f7c0f448a1859a024a44ec1510aca08320c0c181036107a617a8253110610b40f4468997721fa224cc499113906560ca819b0d1106560ca8a12913b02a40d8451f8a3e090a44ac507180519de44a867713d9226e4a2819313a1226606181ce912b066c4ca48818c12218a436c1ab17ad06560ca89d490cf13b4443486388ca1272423c0c703f9073606181cc87970b5c173431f92e609844b4430d8002304a183c903061a0c7c183430d92060c341e5431b86360c7241fca451486098452447bd87ee211a159c2b304b119563df83970f7916c61358a068b5b0b0c1c1419f8b5a067c2d842ad8952185c5f240d581aa25fa152c655054a0ab240bca0712e606745614695885226ca349c695033e1a4a157c9ff055e282233dc67b13c10ace59b8340854b0acc1524653826e20fa061c0c3102d10ce1ef830f891a10ca16fc653061e0cac16f46a1913a0fdc61e4457818e030c35081c888a7114c22b486186fa0bfa156c963055a2992154ca6d05522a8a104c20909de12ea429c8530101214601b885085530aa44b9485988b208622a4c3f107d20fdc2a44853977a167236fc0310dbd214601780331281211e1f5847090870b5c176483f825e045a345c3190d1519260988128864b0c943244297807a2402087c10f052d20f60718b4e87bf057c1ef47cb86fa0af41f4829f003601a61f5830280c701a4031815f00410e4e0b38392824f0c6409346478212) (q (ReplayFast.packedGroup 6 0x16b625e85ad18210e0e4498c0f07e201bc1c182e509791c564c2881f141d00fe01f87968d3f00fc34f4181807e060233cc03f113101fe01f807e8ccb00fc47344e7807e139a319c03f0c65198e01f89788cb700fc4b3434f807e0d3a1a0c03f068101f601f807c818b00fc0624629807e1f5a30ac03f0e6511ee01f847a8ba700fc30a4485807e1212159c03f0565073601f81cc818700fc06145cb807e198a26ec03f0cc9114e01f845289ab00fc38a44bd807e172a25dc03f0cb5125e01f85d2890f00fc31440d3807e034a1f6c03f07d9086601f821888c700fc25e445b807e12ea22ac03f092d109e01f8486861700fc231427d807e1ca2133c03f084d012601f8048838f00fc1854147807e051a0e1c27104cd062601f8900830f01d40e18bb310c213740c4885f03f2061a0e1c86109ba062442f882900ea023413e81c503a1062601f807502c213540e1814b0e4201540e380f710b206220e1c1c300ea2ecc07c850b0a1200fc22d84550cf1116e01f84d509a601d40b081870532116c0e844dd80ea136426e8829030e01545d981f890c3024c43084d909ba0154414486180ea024c048803901f2218402a850b0a1213540e388c490c301d404880390126052c34881f910d9210e4d189f5072a29e21fac32907e91fbe21c87828a5714ac0e18c370ec914ae61b81c300aa1be20e1c0e31872070c0a887f4838730e40b88a1b0fde30e40eb855d02be070c26a82890a5612a241bc14b0fe9204e09887f48fdf255c61c47e784d6311a198c54106611cf60d9873c8cff00fc273867e85e700fc0a582f28f9703e4032867e8b3b038c58741af977a02040d743f5864e26d214fc29f1835081601f83f48317017c079416780be019408641118b3a00fe0c58111007e059c0bc803b09420812256c5970bfa12b23b3c06b0505198615e86608dc3017c03280208d4310245c7418b8316066443b469f88321724144821887730cdc302434384e20d0a189c33710c2006c5fe41ad877206b4195831315990c9618e832506360ca456c46878d0e28220c8c9b303222602347cbe707ce2dca330c7cb0ada003c00886a08af700cc2068bed0af6166232ec19b140d060608a80c50c29007600e81808a8b10245fb41f38a8a07ca2bac0df118d14862288b688a3708843f742d785ae233a24ac86b04650ad615a88da885b0ad446c43c182be0f020f9c4c103e50fd62738186879b281c40989fa87331b5c4c342cf964e06e2128c41b0ae9093e08f870e828b1f0c2ac87be80df0b3c1f883e708e2125457b80a3059e01bc175862b17662552037c49505ce094416783cd0a3613f457b80a3085a0514175842107ea0f9c16c860d09360fb431582d30ce60a8c1278039004202e403742d385a6281c20489ee85a7102c20b8a6c80df01bc31189b1133210ec168cb970ecd01be50389d313fe01bc21d424f892a0b9c1278251094e25041e6814507e20f9c23b82d1075a015415942cf8a36125457b80a3027e04c4173824f04a225040a282eb05a603dc5888903059e2ecc02a83ad003e0aca169c94105a6125428d894107ce2bdc098823b02720e6408c80d716462034461439981ae0e62059cbe301650b4e1f3823d05a5146e24a8af7026204fc07b849505ce250412783710a361a440eb451b892a0b9c216814507ce146c2b184a90c52037428ec1b70df1146e17585dd0371115e30c82cd10310f361f38c14877306b4370437f91fe226c4b9437d87461c5a1bdc13915c224fa174c3d1081616542b7843d10021094512429f961a14ac17a4051911e12640288842840f11b428d83de822300fc0b380be81930dcc06540a5829603dc05280f880c3052c0af863b0192018459e40558296015407b80f9167e2f04052c4e102be00e439088d280ab02941b6829f0d3e02941b6829f0296044410383b106de0da402a851d10a62242103c29f014a0db41d8811106d204140a5820706de197424a83f3111e30e41b680a500aa148460b821903ae115a14fc14b17390a6e4b0817880ab0414103830100aa0ee417f8b4d0a4219845a583f30cba214a02ac301040e0dfc1d8837d03fe0bac0d7865d00aa0fc45bf893e835f0b9c0d782e8822302941b4836f02960a6c0888301020a04641dc83fb05fe0954290866110a62d2a088c29b022204fc1b48301014a0db4082820702960dfc0ff84e7169e06a4023411186d20c04103814b0222121a14dc0a506da04140a5811b053614741d841f9834e05e2052c15f029602941e28721178d029605280a9003e07e405280a9079907e6052857302be157424780a9020a081c30b850f0c560194069883706f502960a58105014a046a08bc197035206e2052c36f0296041408b8297059a0da43f380a504aa023409f81f9053e25ec347819b10dd25ee1b78c370ed91f9e0a58105022e022c02385728303090c14c818089a3150c3f38b3e895b12b42684979859a259e30188250896223420c8673043118ce09f8485007218ca4b2c25f119618da473c3fb11ce024a4b0c88f177a013a0bfc01b001e05fc28c4951883a06f24a6c41b17cd247e5a3851492372c0c0014903847a0f9c6078b73165101fe03f85ca8773057c0088019109e0ee20f6c23704720f9c0f64901818a051a45ccc0f10611fb60a48ae28d132f7c11b450f8a1e12a427484eb07bd) (ReplayFast.packedGroup 6 0x1c4049803d15d62c2446981d703021e7c30d83af02aa1a1a038c093020e00f45ff8aeb07d60fbc1bc809107f6128c1c48071031205340eb876483db09a44d8405b84e62db40f68463156209cc02d41ed84e60cdc0f6446384e62e1402d823707ce08e40068259066e25b40ce8a00885f08ec1f38c0e883f01ac14283dd08ea0b1c1eb43f991c22bfc28c43e186d22d321eac4a5094e18a21e2c14d173900c6018802b006e23da1d5cabf0a522b0204bc70d075613f404b43ab8e4e14ac1ea87270e1a15840a881b3078a0d2c1f083ab0e250f8603580bf167a2cfc25d43db884a0aca1eac72701ae1c8a04bc09707b61c8a04bc72707aa054403580970e3e0d541e2c1b70e4a1ab42db83c487b71c9c38283d58e26177439186ad0ab20d7c5e585ef0c1206dc392843917ba0f160d986ee87570d6438e4351825a0d421c1c4070af50dee27f8033081a21042cb83e10bfa21fa188c31111990cce1c58c3506650dde232878686af06d44364353880222aa174c42b05d10d3e2ac80b2864b1a8c1ab835306be202a18ec14b18450c6e16a8081032d0c26019882708190c1e0f081c6860b1be45e0876485ff01d45d9401d891200720c1c1a903050b5e21b8b4e853321bc31184f88513057c14442338346004c14c418583560612103c0bd088103765ab8b5501b905ce18d831d064a0fd44e04171846610640af8171110e2cfc2e48c4509d213ac276844f08d6024c4278173060a081c45b82ff155e0b5c588828485ff1b5442489650f720c1c401420782e2221c27684e902be1724235884f04662cfc227809302e60c142af882082e7041c4044171846610642ae815f0a12116c23b82ff040e05dc18481710116147a0b8c309046610642ae850908b611dc16282ff07be22dc0af820702e6198c34f81b502e210c40bb894b108a0da4470860507120a8c1b6858d0c990c262ae82330832057c284845b116e11dc16282ff07be1a7c0da81b702e2081c218817712962114046870a840f057c2ae82330a12116c34f83df058a05e410384d100de0da4449417187be057c0b882f502f2081c268872911250bfe1198509047f12d41f64233894a08cc0da855d085e143c1fd423396f20fb427484eb07be14440bc81f380e62c420f7c273171101ce03880730979079e5d7821910b501fe10c888c8087010c426407b80f601fa0e6c54103e6079a0aac46508d21e3209bc3c5039904a60eb86f8822f08fc17e41038cba2b0a07ec36f0a21037630c8436809304a407e80dd01de052c184804901ba03f423a812901de10dc2ee811681fb0124081812906c6037407e83ab020e23045cc81550a6e30341c58077109e06e45a68bbd03dd03f609483630296012409b80fd0ae6109a09bc0dd08e903f606e823302520db407e885f164217741b1836b0206012417f834f0822130c3dc88430e2a22cc495837700862a5a07ec0dd02520db41b1836b0206012417f841f069e130c2eb80fd0fb204dc56b881f151508ce06e837b0466065a1bdc0dd02520d8c1b5810300920bfc1a78b230fc21f8c3f282f106f50bfe1a7823900b62db400882ff06f7130c558434f908a0aa445782388553211402d89fc8093158c3d0812901ba052c0248617036a12a4154848b01de1994102c205032d0aa60a581b500920aa2174c39302f10aa62b184a9091a21b2024c04901ba222c0a58103094a0d3c44b845d104a04a432d836b16da06d40db82a902ee014a154c403111604a41b1856308f61e841b682a909f6071c59a8179025203740a580ef0cca2f1a154c7a10936040c094836b01ba076407186650551012609483630ac6037422e882506da052c24384fb01c6012409c843715f1012606e882502520db41b1845d0ac6121c27d814b05d2012457c42e981ba1174412812906da0d8c2b184a5090e13ec071814b0aae204c0db81d91116040c1a7889708f6196c1b58b6d093606d4231822705530aa447684911326035421288510566219417442b38a021eaa154c2270f722194529886f10a205942cc85970b1e16ec2d7800303d61404154851b134104de4da87990fb1040e094836306d6040c09b813f01ba0e0c5a7413782520dac1b18137111e12f40bc41378252040c1b1836b0756052c1ea8137020a0acc02680f2820704a41b5836301ba052c08180ef009a303c44983f106f60464184c0390909040e0a583db0a6e04a41b5836301ba03cc2b98b5b01c20cf443e888307e20fcc49f80c507162c82030c63b02060182094ca7f029604a4442853101f2125444983ab0296109c1fc80dd07ba11d4595825f06121ee224ac0f900ca0f740a588850a6603dc06f83ab0a622cac5fd893f0a7612543cb82ec8613130c184453382be003400b85c0886f057c032843580be0bca1fcc0f901ba1e3a060c0c10de201543a441dd81ca2c3a060c85903721d44382875b0eb21acc0a481510ea21d7403580970eae0d5436985ed0bde176c2d5860910c620ec2328435086e14cc23e86f1107a2d3c5ad811b0e8e03641c883f90a5e030428081dc8ea31d443ae875510960d2c1af8b2b0eb1212e42588590eb61d743aa875908721acc2ac8bcb110217ba42cc1b70ea1212e2ee87509053119442542a18542137416a41ad915a06b44cb89b48faf003449f479780a206e2399c17716dd1ca60378c0f18bd))))) (q (q (q (ReplayFast.packedGroup 6 0x2e40038003062e0a643b0857d0442098c16b88f10772244c1378a0c85af00d402e8919122e244c2048c3f0c0a0ee4197890d0846091c00285b50c0208a421e82a3108e126c0884263862e0cb401a8a4b04c6260c411893a84c700d41108301066e098c02e893885330ca400141af85c21b4414c806b00b206bc3e887d3106a07040da80c0853306bc3e886d102921f4c2ac8179036a030460d8299010a2e4c23c85ef07a60d2c3b3883485330ea438741af835e1f3c14c80c109060b5a14cc29905ae0b86033870e85af11943e986d102920b8458b87b9069629fa14cc7a50fa6139436884810f9202a40d787cf02921c3c16b80d901ca1f341aa82058f5218720d7c0490e1d045e1f483f7089e0f2a074c845063e2ef41ab848f18be08140af8065114a05dc1ee80e9153a01242278603025103a608b831f177a0d5c12f884502ee09740d7829906e2065c18f848f02be211403288a501d213d443780b909f2317c5d083e4822f0c7c5de8357108a123c0af8065114a05dc43780b909f2317c2ae80a715de045c1f2c2270c450f7618f848f18be057c1f283dd0aba029c0dd811715dd0f9654e82c311450f7618f886f0172097c12e84f906e213d407483df0822188a18fc3b3036a097c422831f079f057c07780f100ca017c22a810d0c7a12f211ac2a304690ece03e8357840a06e203ec84502ee21bc18f81a30532097c42281a914a60b4c01881650b262ba41ab8a95144222ec0b481d903b620fc03e84bc86af05ac513826114310d4e14c863e863f21bc14c831e840b294c14c820509fa21bc169803101b5081627c81b3036e294c1698299006221bc06d820510ca199c196850106a5081614c884504be03c4077885f10b608121a9ca6d07860a8c23a8aca8533211412f80730072057c02f802101720b4c14c431f8c6213dc0c7831e866311641f242e78ac2263a0dfc707037e1be2129c25304aa0fcc56842a580b20d4a112c06b164d079615180930549061e46b841b043e2ebc173407983ca2032033c0490ef20b6c1d28067044a01240358bef0f7e01e419887cf06ae0b340c3830286af1efc3e381f31379089602481d70ef1019e0248067074a1de40c381d680cf15cc02480790296019c611412f95f206d44a54067874a012407c815f169e1c8401f87c70f9e097403387db08ea119c3408191126e282411280a588e62132033c3a501f2057c5a78721007e195c0a5817906ae04bc033407981ba0ecc1d28079059a11d203cc0dd022606e402a830303f201e425e80a4876701541d28171036a2fd418143a58ca6206416b40f596aa186421b80f4843b0fc410e41bb966606ea1cec4b90cf10e2624d882e86cb2b1c5618975126e2a5c20388d0866320d43ee40af815e0f3a192c50114150c3e29b8330831704fc40940e181c2062a09dc453027504be1f3812e8497003c187418384ea10ba03cc079030501f609c807c818b04fc062423f8a2219b211bc1310c65083e12e89648407057c328412f87e6092a03ec12d00f9031609780c4838322ac2c187ec82a712cc11f4135841e0da412a41338266070208ec7bd09ba01fa08bc30b174103f624181230c3e02141c8811c80a7014c049849b007e07740a9836501fa1d9c5808be1064a100c5018ab715222aec4d68a570066108c159405380a60c8411c8237001e0fa462d819680a70e2413c8b5b06420e241d78153036a0d9408b814b04f205e41b38573169e047c029862501be0ec41f383f107e615b433a8b60822f0d9408b88530642065a08bc38906ce054c190811704060ecc09a88c2822f0ebc5bb811687130d943b3878f01f1054e0da83dd186605e43a281530c8e08da1b2c36502ee016c07c436582f200ec56a40fd81fa0dbc1b240fd81fa10741b280f904ea2f7a07ec0fd06cb0d946198365184e016c11b823907d600441c483e105510e260eb877e86cb309c288432188ea106c0da856d17fe003c5dc895483db07b44d3430f803601d428c43038d0e066c57e4295986e0d82134c08b0b8107961d283208063214401840a789d60c3a018c6df13dd009601884f1121600944a3406f814e0b9403782588377157428741a58a12142c2e5419584ae0d9412d416d89de07920b3c4ad0819050e2d38ae903b606ec003816c81f7050c0d2889d02a2057c07d80f7014a1c8423a819481f705440af80fb001e1f2a07dc89d052a059c0a8815f01f609a20b3c4e102cd0a5623a869281f7005c02f80fa84d309a4346889d179a1a4a134c15102be255412f854916d206cc33f808101ca24fc44141a582ce0544106853b113a057c0d281b300ca017c134854f033e1fa400d8475117e183414a841b12c909a657f8a03031a28e20d2c167164e20c4498414382a221a42ee8c370285059e0a8820d0a6e22742ee815f03661c2407c805902ce05ec37687190d561c5c0a48483013a2b8c2c081a483eb03e40af84e1007217020d5c50112f9062647c8337183621d4175414788b62da42738873035607d40a3418183c20e4a0aac95d012d02464998945157900fe01e8aeb03ae00fa038c9af14b22ab44998abd0d162b0201fc03f17fe0fac01e807110720c0a038c03f17fe0fa45908b8500e2024c30c881111d61e243c98791179e1e4c1ce878880e32e1401f836b076100fe038803d012204fc01f409186f2) (ReplayFast.packedGroup 6 0x9f4554810b01560b040d981190df1043e0638aed07d62e2400283e111d630dc3b940c79712075202dc12500b60da4180800518d613f40b38c3316f206f4063838b07c6049a063c00518d6057c27e80c7024e0f8c08786e0837b016c0b38be707d604941b4830100aa06f409c852b0cf106f65bc800511120dbc1b4834b18d613f425e8119013202144758127037a0a641ff85530165059e02d836f000a057c0798b5b02ce04643908c5882cf15cc57c800500b60da41808b5b02ce081c09284fd024d081e0028c6b07c5059e1c585e3098219e2093c9af15822814556841502cd049602d836906020dbc0028c6b171212e44a88be901e62be4008887d039e178c1f189af157a28141038aac80b7144407c803b18762e22002cc3b000a144420e823d01f100161b48005024a15cc09382d305da0af402d41279666309c5c482bd0fad04965f48b33056d00165f88297102e0a5c5f8890906d2049427e8127141227ec4a484050c1e00144884127852e24242058369024a13f415489690c1e25f447f8be9024d0aa614b890908160da40928bf109fa00140ce82a8800b2fa400242a9952e183c49b412786d22ccc093825d056e0b4c15e866100b60aa2169c57315ed0ade6198be7057a27c2093c25d17e20da414b84fd024a242415b8c3317ce0af42018005128625cc4ba894912d225dc4b5840d024e108c0ab8213088a164c4b685f5060212bc4ad400597ce0fac2018c33057a0a8c14b8bf112120da409284fd05a6281c4c08a0913f6282c4ff8423024e084c036844514020c0417e815d0cf60dcc00285f885a72f9c201829717e2242427e819d01b6297215bc36904ba04945f88297079a24940ce837e837b00f41318b85037a2e2416083eb11d62de432c428d8ae2264a123c319070507c61fa8016833316c4501418592ea088415b8b2305620a8c01a82fb04ba08ac207842d12de0c4c13f417f8dca14ba0a9c41b09ae054c42d41618606234c349413d8a5a0eaa03fc817084619f454b407592722a6450585b31589012e0258057050500a62028a08802f00044f7819b14dd00065368a4d002e1414534866700020a3451a845111621294253830b00fd005e4f780170332258a00bc017051a28d4290816100ea2eec0fc80390baa0bfa00bca6d13de0a3451a852108a21b5c5c68b45030a21cc2f38031036a2bdc50c801718260974074860d04ad0006000828d146a00a4333836103e21b5c0008a6d13de29340148667051a28d4538836103e22e340d982d3027a0fac1f3845100620f442ca856f02fe11d42918399075a1c420f8c1f103a505fe228849b18b606d41a680170c56097412b80e8827b04f4018885502c2126c0da82b3171a1084187413d8662114403a86d718b60e12014c5430a6e18a4000ca6d13de0a3451a82d309fa00a40008b7909ba12d420c849b02e2124c01884210f5500a62528b3308322eba000ca6d13de29341468a350a4211440b08001003e2eec5dc8081038e00c400b8af705de310c20c8a6301d206ac5384001851a28d40b0800114e2106410c831e80030a3451a81a7034614842288a6d13de131428880010dae19a401883d10b262ba425e8246800313142888a4d13de29b41468a35034e286421281a309fa0b4c0bf832914d6000401883d118260acc2c9859701d2126c57485fd0c1a091c1888b7314cd00064f7828d146a069c50c81a309fa29b429081710c1a11d4162813d00020f44609859304ba03a457488cb048d00061468a35034e28640d182d314da27bc0148001124e097446580e8865327bc194803313310ca652689ef14da0a3451a81a7143210940d1852105a60f4460982b30b260974074849b15d2183423a8247058604f4465428d831a27ba129c0731765091633b8505102d01a60348aec83cf137420c81e68113106c5f38088831f1f7c0bc40cb84e6094a044c93906420b1c0448907065624ca044c32112220ca416382bf0112032c4838933048a24ba065c905061224b2044c3210596244420a8329058e0afc151834b0112241442b8921031e032c48e84a308a2179c44a40899266241c03688f5082a05942cc85e50afe163c2c985bf0112215c49180cb06e60a341d3852511690ca619082cb11fd0c7e22885c9117d0b8e1c98021007605e2170cc0709ae12cc1a24299986e1f3a131c72d0fa2098c14c84c70f610a6602488150aaa0a62153c3a30c4d0a66045808d010a1b8c0af82690a3e0d2c02c84011795098e3718097010e06cc060809d009220540a482618aaa0e8c3ea4253866e094a0aec15702ba2782123ca6d14321624493410d821a07f20fbc4250d41058e1b5841e822301341a040fd91220b8c0fb40c583661cea04bc7c5012e06dc40340978f8a06cc06086dd093623943d7809701fa0124402405d8a0a1a92002c5c51371000e2c880030b3620ac002832d141500162cd882b000a1644001831714010016131859b105600d42c880cf0172001c14c87610c0a0ee4197805d13ca278c4ee8409187e0984211824713be00142da86010452151415182a7093604444f3405d84c6164401a80cf017212dc062805d02c605dc28382d781e2139c37042638b22000c191859b1056280a02ec59b105600d42c880cf000e000c191857d04c60b5c02e891485af088447d42638b3620ac01a8591019e)) (q (ReplayFast.packedGroup 6 0x18bc4b84025801e012c5de862b0096003c62f849b004a011e15182bf058a03a400b803100dd00960078955091e042c0bc4023809609745b680e8801f012c0af80470046106403c85c908d62f7c03c8171008e057c0118419063e012c01284fd0b9211ac227800f047600c400b849b00f6281c4fd86350bf501ee00b879b05a20d3203cc3d50047011c025802304f6011c28880250a0606dc3e14023808e14442818025036e0c8401187c2808f003c4a680470062005c012804b0936129c252817700f201bc151807b0106075c0aa408392be25a44b98949035625da03dc047074901e6025865b061622342848432808f011c00782cd03e5011e0078079008e07cc08f8078808f003c0da811f02be00e4045804701de10d203cc00f04a6003c4a68031002e0094025849b00de08d403d81e480df17dc0378a06804b003c025802500b7253407440258096097c20d825d047a003e012825d009621145f8804b011224c412e88450122003c479808300f20f32007c05b001d02260e1892904ca24d202dc4a7094a099c258832100b60f7a041c1ed120d01e6195891b0819016e02586290432016c0534025804a01e401182c7059606dc08f870a80f30c84012c0170096126c01282a3005717dc4888a07005601ba012c04b04fe00940b8809300e3012418e4025809609fc0da801702f2126c01280710c5e052c57c80e10ce101c64b488ff12e6247c2a2406f8bee17ec4fd404b80de008c041804b08ba09dc139817900ae2f52037c04b0fbe05e403781d70096232c04187df10f2013409a869080df034c025808300de05e40268277094e06dc0da825508920d8c02c834b06c21adc39c81c10ef101be02580830fbe0d9c5b2404b809605dc041804b009a09dc247815f094e01c4226807901560964394806f08ee0fcc03d8b6b0cd61b8408484bc80f301e4025815f012e022460840978106012c03c815f00f61b82044c0a30dc101e6041804b09ea0bd419b848f094e01c42a081b704ee057c24d801101720d8c1b486290942089c03c85ad05ca033413383df03e60ec4308803107b202240d7849101aa23b43118425056626d2044c28d011101e6041804b04ee004424784a709420da431482f5066e06dc16f81ae80e309dc0e3833b0221012e0bc808300e2223c19d81b5094e06dc02583ed0c56306c2368419111e0cec218833d091e075c0c58c11039a04ec0a581be80e3129c01181b50c5601c4049874500f20edc32240898bbe025a038c071182204fc5a74071891e008c0388673083205e40da8c1b011211342a081b70eca2c6459083a48113074c0ef8b4e80e305e40da8c1b091e18ac0db8023104a09340e382e903c2022420c80c701fa01c43b240c7982204e40ff81d50ec902260bc81b51836008c23b844f182204c457c4083818e020c01184a501d60224030810b955e2c42044c08301d6031c0448023129e0a1423b8251043a30442e8881881d7020c011845d011203aa063c0890106008c22e80c701d72d9412d804d02f1031e041802308ba129425380c7129e0a140db854b04a2304409c83c10e0d031e04180230112060c20f80c708320edc0b981b70e1d031e0418023094e1174252854b08ee113c608813902620f0410687068107057c25284a7011202ac063846b0b92020a06fc1d7047d031e044845d117102ae1f388b8811302242368419015606dc1d28128815707740494089894a129c433808389aa175c11f407588161eaa038c88d03a5008e01181b5094e1294235846d02be01ac0bc827f129610c432f402382be11ac236802305de0eea02dc00d12aa069c075402380b609e43a2802280b711ac0af841f0b9201ac011c023058e094425181b700b61c1a011c02300b70b2c163811e80470f8c0a984a7094a008c163807106ce11ea011c251046211b40af82cb08d6008c0bc404b8862129425381b5053d008e25384a500960a0c21881b5048605d41338b0d0efa020a006c023001a006e13c8a7e801b006c011800d03aa106c02d828302f210c40db81b5045a1df409482030ec9016e1908273058e0b2c0dd81b700ea12fc1274023801a006c0ea84b117e2008c43e851c8047006c006802303aa022402c81b7169e1be2011c00d03aa08fa00dc47508360b2c3f5400d801e003461d885a801b003c006836f02a50036006815f08d617240a9400d836a129c252800f08361a242b68275001a11740a9817902ea19cc215400f8036074425284a7001d006e20d823d09ba2ebc42d821901f1003e1858446800b30ec02d8005003600340078011004600f401d80f90ae603cc5ad836910fa02ac0ea88310df601d45bc8369000a13f404883cd082a05942cb85fd062227f4213838d043e149c1b240ab943603e42b98b5b01560da430280c710620bb2063c0f90432309c20e8b5b000a057c15081d1066502ae1b480050a8e14ec2a18b33068210746138605071602ac43d85cb05a902ae2a1853b02be2ef4171401b80b6001400d8aed09422e241f3840307d614441b480ab003209640ae8abd14b22b045028a93148e26bc55f840d0426108c25780330b260acc23085f48157144400284fd07c2049a00dc05b000a31ac576823917120f9c1f58b330a222de41b480c7021e006c44f829305fa15d41f1401b81be006400d8aed07d608e40028c6b0886) (q (ReplayFast.packedGroup 6 0xcc018893717d205dc56383db145100c6016800f13660084205803b006e28a2010c00f1572102c24d8031126e29740108a9a8063003c55c840b093605dc52e8a290a0a109421d80218c0e166c0224007801e001c55c826b188e26ca003c043000e057c007803102f200e40268073004202e422089b28063003c018826f02ee24da018c0310087003c54b842304422824003808506a600a424d807a8063003c01882771366003c49b8a0900520292020c00f005228240208ac700d2010c54b406984e625440164041801e126c20685ff0b2a005c2b78801152e091c29e8ab08077016412e892504de086c00b8ab112a20c245634037801e0164013849b084a00bc12e892504de005c4a88ac7061201d455884fd01960cdc54e8370805f009c1c4400b807e03e2003c007033a002c0078ac3126e09bc01789b30442001c47185f7056a0c8c1518b2505620c4c55c402f801e001c0ce8ac3005e06d424d807f032e01bc2e64031801e06dc3ef8af50049006e5a189cc8017003c24d80070036097401b8017007605dc40b803100821094014800b189612a42b18069012210ea034c1b5001e065c04080070c02181c2df859b008a067415789ff00a601b414789b906360b641b98893079e07741da400b801e205c01480070062025c0054029881600a2005c425001e242424d843b0c02181c2cd800b008b28242c589b2801716fc2128159036a003c0cb808104ba001c0ce82af13f627fc109804500da11144dc800b06e6085c05c80691401025e007881704ba02462808b8911d100de00d822101d2003c12e8c4b095215942b18aef0d3a205c0bb826b006e280c4c08b6f0107020c0d740378442003c0da819701022c8c003819d006e0f0a041c31706e20cdc5004037801e2ae41b889b3066e0c5c558401b803606d40078007032e205c04081770082109404182ae8037003c34e81b50936001c01b8817010205dc0208159084a18e400b8053010628244ff8405042a111446486010bea12ac0db809115de006c01240918a760a2434d822f0049020e007849b0816067403dc1331365010643889cc806f003c0cb4031893e2972003c007005b003c349400792be001c4a48417044200c4020897702ca16542b785970b5e00dc4b9862d0b722fac0f5896f12d207642a6895f129225cc316802c80831a4c020895f12e6001c11080311162112c23a8177054604744a9879512dd010602081e70d2501be0408b24808325bc4b98091000e23fc4b7826d04420a14041803700de01044a98c1b111e14ac0ee871a80df001c1368949082e08840188bd2806f00dc4b78949000e25cc3f38942806f00dc27e81a3000e252420b8221006201bc4b4897317d6183c30088ff15d205dc0b5895280df00dc0d1806f000e088456f817903f2015c218816f032a0bac0cb8949000e0884227847107d610644bb88e3064e088c0c48970806f00dc0d1806f0366001c110897315be05e40b78023128623fc0038949082e162c41685f70b320cb415185bb12ee196c0c2406f800e252420b817712be25cc4a989430b161094068859312da2ba419b816903b601ea01bc1a3000e08840d9803701d2012e009804b00dd020e4b98969129216cc47f4037800e088446b402d800e25dc209803707a220cc2c9859712d217f413b802d04360cdc4a9814300f70c044ad402d92ee001c110896d04462332003c94912e6102c4a1802d000e25bc4af850501b5001e4a1807b12e6252420580070c4501ee4a4897312ee020c03d89428107250c2068963005a16642c78b0712da020c04b833706fe066c4a68974812f0c042b5895a810709744a18963065625c45f8819b12e901ee4bb896306f625bc0418319065625b44b8807b12ea0b1c1904083805a020c4bb837b12de258c01683d10b32163c2058b0712da1a3c2bd88fe80f7258c01683d10b26102c0ab832b12e219844b58215088a025c4b4853d12a6109403d8428812f0f442c9840b02ae108c4be807b899217d2003c02d000e02f403d896d012e23fc04f896f066e25cc1bf8c24813f23fc4b983d116260d0a04bc96317d202dc5f7896f12d209744b9897d012314144af407b817202f4302896c80f3003c23a404f802600940dc40138346004c027406f8f0a019e02486fa8097004c3a7804f0df6013c01183c911aa13cc0b78b3901c625640a581370132012c366404f804605bc07180e70e162d3c21b80a10dc1009601281b50e9d0096366802b0046038c012809d009705143e187bb0f7e0d540a483d30bde11e405a8059169e1c2a015c0490e150096011870b05ea03b441b402380461d3c015870b00461d3c3e187a309ca1b340af8067029600940a480e1013204ac04f820b0f6e1eec3d38204805706d43e040258d9a0f243e1855100561ed401283ad01b900ae0a4804680471f0c366809d0e16019c01581490ab2008c3da8047810e0982011c3ad1732008c1d081ae80571b3404e87c300ce01242ac80258caa0e94011c14b0d9a05240af808504c21ed4046808b05ba09a402c834b015d003e012800f0096317c01182511861008e007804b18be126c0238023001e012c62f848f094e00945de815f022e126c23b825108ba106400b81b702ee013c015876d091e0bb40518c5f00de074c1c0830680df123c17681310272228c08d837d0126) (ReplayFast.packedGroup 6 0xd2c3bc86b7010a0114045808d054a0082022c085004a1db41b7836106961de435b82a50ef200943b6836f06c215641a5878b07a617bc23c85eb0b8e17b42ed87730ede0e7c04283670eea138c0a586b701e6036419a824117262e9439c82870ee100963bc8045004a0164026404584ba052c1a588690b090096003877b008a1de42aa878b0d6e0f4c02d85ed0bde02642ed847901620214012820106a216741d684970ec61ddc3b980ff0ee9009600386b70ef21dec02d8099004a013612e807100aa1d92022c6b70ede00bc3bc4043800e06e201ac0ef00b900be2aa82a680470234029401d86ce089200dc1630001006600788be802f003c306401596560002009c41b0002253420f823c80230d7c1a7400d8086174a005c41f0003002c000807503ad002e00580e514fe002c00886cf068e14e42a38629005e005400640118016005c008841905c1004600b802f00020194008841b0c6e006460d81b300250066007802f00bd004601787df0016003c167800f08e22ebc017800b00f2173c0d98c530ad2172c19f81ad002a0e1c00840178a22002c276802f0002134c289856102f2015c3ef8431010205d402082ea802b000403c83a5059a0b6a000c00b0002003c0168249030d002e007800b005a0134000818704ee00542b9806e802b002c20c8034801b140c00d85110e35002e006801500ea003c005401594fe0032008c51107c623f4397400d801a004461b8370802300bc07c400d801e06e4007801d005e006427e817912ae07e4017807905460144006801700fa17dc4fd8a0706922442006c00f0f7a005403c82cb08360b1c0068aed002221540e7864517820f8a00ecc3b0033003c2b4802300321ef4306841909ba08cc45f85cb09f605bc0738bbf003a018c2e74023801e15a4032888f0f7a18344ab84fb0b96106c1d980228033003c0c94015803200540eb8019001e18343de84dd00822aa200ac00f0c1a1ef403c8001165e06e45c3820d006a04b400a4019808a0064180806703a216a2033c1d500690116022807500cd011603c800f0f7a2d34161804d06a20e3c26e81d6803301e4161800f0c1a004400c80450832019e0eb8035805a003c0c9804d06de00b6026801f801e019c026801f06da00bc0bc800100f2003c00f8b330c1a00d40548c53005a106c037402d801e007c00080790c1a00d40d380a9005e2ccc1518af709be005c162807f005a191201ac02f1666003c0dc84cd05ce0a6a00fc01f006a0d8437c85dd001e1c0c2a8804d0696117c21c849d0c2617c43808bcb0d5100d637d86b9001e00d403c804d06961db41de87850b6e0312033c419034a136200fc049029600bc611400181120134007800100170dbc0c94001803e106c00b800f0f7a1834044800100ce04840e5800b0032095c074878280cf007c20d81e901d2019c036401f801e1ef40448001175e11c442a88bf0392007c04884b112a9007e0078193041213bc2e1801e8123003c3de800110aa22fc0e481e901d201b42ee83048113229c000c0890002012437c40898bba0006044800100c9022600087df001a03a4036c04d0696003c22f80350d721e141ae8780800301341b780790546034c12e836100da17dc00680008107003c3de4065805e05e202fcb1d12ad0136069823e805f00bc324800f00be10645d788bf005e05dc0d8804c80bf00bc06f404d81f606e2017c07501e203bc0bb894d001e183402681b3005e303c465833b06d212642b48146805f01e4151807d000229442fb806d005d01360eb804c80b714d4369404d8696003c02680350e761ae42db8784809b0194077805f00f2016c22b804c80b7003c306894d00b6303c5b9836906c21bf424884390e050206007895680ff262440e81f1078501ee17581b880ef232c0c74075801e079a037c00f08e22ebc337406d940e0c944f5406995b6284c4e18429145d01760af82d680a7057c134404d82be0bca022c15f05ed010e0af8720802b057c00a404182be2e8201dc465006f001c01a402d805a1fe41cd87f0806b1c6401a80550f5900d638c826300921fec36c81490ffe023c2f784790296308c02c8035004603ec07783a5086e02145b840358092052c07180f70fea0a72017c9cd03ee281a016c3a107f900a60af803915fe0432012c0ef086d002e6268315065a26aa003c007001e040a003c00b0336001a010c15f0a3d006e0448930801700b44c0802f0016005c1648c0b007e037a005c00b0042126c01a80250546006a012c039001e0582005c00f0016005c0148025054619042b288dc801700bc164800a804b0084007802f044200a41518641012601dc15681150aba04bc01240298042003c01482290063000c2de401b82ee006a017c00f06e90086003825d005e262414b8951004100be017825d001e1a7462581b70e6612a457785630062005c0cc8083130100c612e802f02ee27342128159001e312c254856315de0a5c1bc89ff13d6013401c8007001e0ebc0af8a050c860aac0298031140609a402e403197d21a3c50582f9140100be12e8085000e0d4c1e689fb04ca280c5f482970043282c2938a04800f003c504800f1366003c01b8937006200840038017081601040178a28806f00c40078a5d0042001c00b8be902ee193c34a8a288063003c52e8021000e005c205849b1366)))) (q (q (ReplayFast.packedGroup 5 0x217c008400f986e004400785371851005626c801183ae002a007c1b3115200a4008800f02f214e40c081fa802322a40148b5b03f9003e45488df02f20fc426d8bc302e9002e0058049000e002c0128b2b01ae0d841b58c51001e1bfc0368aa502020062007c00b01ae13643ec8071158d002e012800b00ca003c0d98067013a30dc1b08015009a021c0f1801100de007401b4015986e0d840d9800f001601940a48015011e01ea00ac06500ce02740a485ef08f201b41d280850116023405680590041002e007855b08ca002c00a8149004a1884596861f15ce05fc2f58b9b08fe11f420385a30b8e1cf4043802f008e0ae415d809b15e208541378017034211bc2678516802f056c0be85a10b3e16ec2fc84cb04550056012800f00161aec00a834b0d5203d461b83610e620d7c00b811300c21ae200bc63b046e125a00ac3a308ca22f42418016801711940078001004e009400f86a90d6a041400d8ab900d630ec1b080150d8e0d9c620828b075a1b2435f86bd0bd21b04178800a8037003c61b801a804f003c01386a90d72005401683590d7900b62328c1908720a540124015872200544774017802e1ac200fc01f0daa000400784650ab6052426c852d158e2cb45cd81b30e7d009e00f8465004a003c61b802707220e5c36383c5020e1da2013c361001e05240bf8ae7097e1fba00fc00f003e0e8437e401f8ab605245968b9b00321be200dc36106b61af200cc1b30dd1003e012800f00c61b0c2f9860b0ed61c042d2853f020a2cc429b817a802f06cc012400f83661d02005c5d90bc20252003c01b001e0004003893d00f1001e00384190016228400b4007801e001a005c00b001f003c45b841b002f00644aa400f8002177400f800f00f203a4027814f0e15003e00b802d00ee005c04180010bba010c175804103ad002e1eb800080130024007803d03de2fa445b80268013003c503803f15e60b044ff8445007a07bc4fd8be9122226044a8825d054614340058577001202ec05e85bf052227840648a00804f066c56189370b662a5a007c03f059222dc09e400b804e033c2bc8514800f002c0074005800e001203dc00704c501d6003833880e3001c1bb406f800e1caa036c0070e05019e003874280cb001c3624063800e1e7202fc0070ebd017600386e680b7001c37a4057800e206a02ac0070e6d014e003880e809b001c3c64015820e1b1a009c85d04e2067a007c00f002603e2007c0790002003c16183d6801f00540168017001e013403d820e809b14440274045800201e4166807507ad009637c8049004a1db453f80250eda011403583a8808b00943b6836f06c2) (ReplayFast.packedGroup 4 0x1402180190072003400fc01d002212e401c801511c222a41fc85470a862dbc140400d800a010c00380dd060605840d4800c8033001c34940058366001435780050bba007c37b87350ab605245cd864b077d00162ee8019003e0094010874d013a1ecc2ad8123000a01d2012c6cb0043003c263401f80ae017402f8149013a01542aa804700a6001400cc0850749001605987f706960e4401182008007000c00285670a7e000c06b871a800b00ac001c019003e1b5400a81790086068c01d80070006052c62a80050822008418689c9150e188c1ca85ff01722b4c3028ac68043001c20880151462263450e8033072a20cc62388411456288c034842116e5000e00f8019002a00ec00389cf142a26142128a150296001420889f5087e000c303401f8036016401b870b0d5606cc38b86ed0292161a00dc01502f100663f987fd0db605243428683006e00ec1d08ae7105205fc23f847d080e132c0a04015800e005200bc5dd00850056349801b001e0f1c00d8177002e177400084110d02064400a82a30d3200640188210803b07440054015803600440bb8093029a003c2b98c41002a0e740e8401b8022010c0d380450605006634c868104de1a5c520818d121d005e004817701f1005636a8014801f003c0d981050a7e14dc0fe88df0daa)) (q (ReplayFast.packedGroup 3 0xc006874b00921baa001c4fd002a02fc001400d801a010c00486a6801b010c00486f700b6052406084cf074211940bf4009874a06cc0078bf5001900160218005000f01ac00d40058012000c0028013003e00e400380108027001c122819e8023008c0b040098012001431b8009000a00444a88007102e001c0094011800a140c0014005800a00360038302801306cc00184fd0346012a002c01b035212f409681a9003a030c01a4003800a000c00c801b00720074008802504a601cc004850b0a121b54074800d00860da402840258032006c0028015188a30dc021801f049607d2006c01502da1852002c01502f2) (q (ReplayFast.packedGroup 1 0x544004801b04a603bc005800d032d002e002800904a600740cb800b006900360d184548017071400540038366005c001800d0ea6003c01086f2801f) (ReplayFast.packedGroup 0 0x50bba001c00080fb0009000600280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18365 : (runProg 6 (evenMask 217) (s18365,get4 s18365 0) p18365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h62 h72 h74 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u30 (R u22 Z1509 22) 30) 62)
  have u32 := (R u62 (R u30 (R u22 Z1515 22) 30) 62)
  have u26 := (R u62 (R u30 (R u22 Z1518 22) 30) 62)
  have u14 := (R u62 (R u30 (R u22 Z1520 22) 30) 62)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5796 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2540 113),Z3793⟩,⟨⟨(R u65 Z239 65),(R Z6230 u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1868 u116 116),Z7762,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u63 Z2814 63),Z4576⟩,⟨⟨(R u79 Z645 79),Z6729,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z2133 u106 106),Z3086,(R (R Z5111 u14 14) u26 26)⟩,⟨⟨Z1065,(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),Z1065,Z1065⟩,Z2329,Z3392,(R Z5543 u26 26)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5962 u82 82),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1712,(R (R Z7363 u40 40) u104 104),Z1712,Z1712⟩,Z2594,Z3861⟩,⟨⟨(R u79 Z340 79),(R (R Z6424 u40 40) u104 104),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1923,(R (R Z7799 u40 40) u104 104),Z1923,Z1923⟩,(R (R Z2884 u24 24) u40 40),Z4712⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z6810,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,Z2150,(R u127 Z3166 127),(R Z5160 u14 14)⟩,⟨⟨(R (R u22 Z1099 22) u24 24),(R (R Z7134 u74 74) u116 116),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,(R u62 Z2360 62),Z3524,(R Z5584 u26 26)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6030 u74 74),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1765,(R Z7486 u116 116),Z1765,Z1765⟩,(R Z2672 u20 20),(R Z4044 u72 72)⟩,⟨⟨(R u1 Z426 1),Z6568,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1957,(R (R Z7829 u40 40) u104 104),Z1957,Z1957⟩,(R u113 Z2956 113),(R (R Z4821 u26 26) u72 72)⟩,⟨⟨(R u79 Z752 79),(R Z6891 u74 74),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2236,(R u127 Z3253 127),(R Z5427 u26 26)⟩,⟨⟨Z1264,(R Z7163 u74 74),Z1264,Z1264⟩,(R u127 (R u79 Z2437 79) 127),Z3651,(R Z5714 u32 32)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R Z6144 u40 40) u74 74) u104 104),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1821,(R Z7677 u92 92),Z1821,Z1821⟩,(R u62 Z2755 62),(R (R Z4488 u29 29) u106 106)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R Z2001 u40 40),Z3018,(R (R Z4885 u72 72) u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6980 u92 92),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2273,(R u127 Z3297 127),(R (R Z5509 u26 26) u29 29)⟩,⟨⟨Z1382,(R (R (R Z7220 u40 40) u82 82) u104 104),Z1382,Z1382⟩,(R u49 Z2515 49),Z3733,(R Z5754 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2544 49),Z3823⟩,⟨⟨(R Z269 u14 14),(R (R Z6268 u40 40) u104 104),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1873,(R Z7767 u116 116),Z1873,Z1873⟩,(R u63 Z2826 63),(R Z4596 u106 106)⟩,⟨⟨(R u79 Z656 79),(R Z6749 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2138,Z3100,(R (R Z5128 u14 14) u29 29)⟩,⟨⟨(R Z1074 u86 86),(R Z7058 u74 74),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2343,Z3412,(R (R Z5552 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5992,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1735,(R (R Z7381 u40 40) u104 104),Z1735,Z1735⟩,(R u113 Z2632 113),Z3873⟩,⟨⟨(R u79 Z346 79),(R Z6454 u92 92),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1931,(R Z7815 u116 116),Z1931,Z1931⟩,(R (R Z2906 u104 104) u116 116),(R (R (R Z4754 u14 14) u26 26) u72 72)⟩,⟨⟨(R u15 Z731 15),(R (R Z6849 u40 40) u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2154,(R u62 (R u30 Z3195 30) 62),(R (R Z5173 u14 14) u106 106)⟩,⟨⟨(R u88 Z1158 88),(R (R Z7142 u74 74) u116 116),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2376,Z3561,(R (R Z5655 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6054 u92 92),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1796,(R (R (R Z7615 u40 40) u104 104) u116 116),Z1796,Z1796⟩,(R u49 Z2719 49),(R (R Z4164 u14 14) u106 106)⟩,⟨⟨(R u65 Z450 65),(R Z6590 u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1968,Z7833,Z1968,Z1968⟩,Z2968,(R Z4832 u72 72)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2241,(R u127 Z3258 127),(R (R Z5447 u29 29) u106 106)⟩,⟨⟨Z1283,(R (R Z7170 u74 74) u116 116),Z1283,Z1283⟩,Z2454,Z3680,(R (R Z5725 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z6182 u82 82),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1828,(R (R Z7749 u40 40) u104 104),Z1828,Z1828⟩,(R u62 (R u22 Z2773 22) 62),(R Z4522 u32 32)⟩,⟨⟨(R u79 Z551 79),Z6656,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2025 u104 104),(R u127 Z3045 127),(R (R Z5088 u14 14) u26 26)⟩,⟨⟨(R Z939 u20 20),(R (R Z7002 u40 40) u104 104),(R Z939 u20 20),(R Z939 u20 20)⟩,(R u76 Z2278 76),(R Z3316 u126 126),(R (R Z5527 u26 26) u29 29)⟩,⟨⟨(R Z1392 u92 92),(R (R Z7228 u82 82) u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2526 113),Z3758,Z5758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5839 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7282 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2548 49),Z3830⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z6318,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1896,(R (R Z7777 u40 40) u104 104),Z1896,Z1896⟩,(R u127 Z2846 127),(R Z4652 u106 106)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2142,(R (R Z3121 u92 92) u116 116),(R (R Z5146 u14 14) u32 32)⟩,⟨⟨(R u22 Z1083 22),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u22 Z1083 22),(R u22 Z1083 22)⟩,Z2348,Z3420,(R (R Z5559 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6004 u40 40) u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1751,(R Z7395 u116 116),Z1751,Z1751⟩,(R u113 Z2636 113),Z3880⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z6486 u92 92),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1941,(R (R Z7821 u40 40) u104 104),Z1941,Z1941⟩,(R u49 Z2932 49),(R (R Z4799 u26 26) u72 72)⟩,⟨⟨(R u79 Z744 79),(R (R Z6864 u40 40) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2191,(R u63 Z3234 63),(R Z5183 u14 14)⟩,⟨⟨Z1181,(R (R (R (R Z7155 u40 40) u74 74) u104 104) u116 116),Z1181,Z1181⟩,(R (R Z2395 u106 106) u126 126),Z3613,(R (R Z5690 u29 29) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6076 u40 40) u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1810,(R Z7651 u92 92),Z1810,Z1810⟩,(R u113 Z2733 113),(R Z4328 u32 32)⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),(R Z6618 u116 116),(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨(R Z1972 u104 104),Z7839,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2989 u26 26),(R (R (R Z4852 u32 32) u72 72) u106 106)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z6916 u82 82),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2245,(R u63 (R u62 Z3265 62) 63),(R (R Z5457 u32 32) u106 106)⟩,⟨⟨(R (R (R (R Z1335 u74 74) u82 82) u92 92) u94 94),(R (R Z7190 u82 82) u92 92),(R (R (R (R Z1335 u74 74) u82 82) u92 92) u94 94),(R (R (R (R Z1335 u74 74) u82 82) u92 92) u94 94)⟩,(R Z2478 u40 40),Z3697,(R (R Z5735 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6198 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1838,(R (R Z7753 u40 40) u104 104),Z1838,Z1838⟩,(R (R Z2801 u86 86) u126 126),(R Z4536 u32 32)⟩,⟨⟨(R u76 Z609 76),(R Z6702 u116 116),(R u76 Z609 76),(R u76 Z609 76)⟩,Z2084,(R u127 Z3056 127),(R (R Z5095 u14 14) u106 106)⟩,⟨⟨(R u84 Z952 84),(R (R Z7018 u40 40) u104 104),(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2289 u106 106),Z3324,(R (R Z5534 u26 26) u32 32)⟩,⟨⟨Z1491,(R Z7251 u82 82),Z1491,Z1491⟩,(R u113 Z2530 113),Z3762,(R Z5770 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7355 u40 40) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2572 113),Z3848⟩,⟨⟨Z300,Z6342,Z300,Z300⟩,⟨Z1913,(R (R Z7781 u40 40) u104 104),Z1913,Z1913⟩,(R u127 Z2852 127),(R Z4668 u106 106)⟩,⟨⟨(R Z719 u74 74),(R (R Z6761 u82 82) u116 116),(R Z719 u74 74),(R Z719 u74 74)⟩,Z2146,(R u127 Z3162 127),(R Z5154 u14 14)⟩,⟨⟨(R u30 (R u22 Z1093 22) 30),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,Z2353,Z3495,(R Z5574 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6018 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1760 u106 106),(R (R Z7469 u40 40) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2664,(R Z3946 u106 106)⟩,⟨⟨Z406,(R (R Z6544 u40 40) u104 104),Z406,Z406⟩,⟨(R Z1948 u40 40),(R (R Z7825 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u113 Z2947 113),(R (R Z4816 u26 26) u72 72)⟩,⟨⟨(R u79 Z748 79),(R (R Z6868 u40 40) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2219,(R u127 Z3249 127),(R (R Z5420 u26 26) u32 32)⟩,⟨⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R Z7159 u74 74),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,(R u63 (R u15 Z2411 15) 63),Z3637,(R (R Z5710 u32 32) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z6110 u74 74),Z141,Z141⟩,⟨Z1815,(R (R (R Z7669 u40 40) u92 92) u104 104),Z1815,Z1815⟩,(R u113 Z2744 113),(R Z4428 u32 32)⟩,⟨⟨Z512,(R (R Z6632 u40 40) u104 104),Z512,Z512⟩,⟨Z1977,Z7845,Z1977,Z1977⟩,(R (R Z3014 u106 106) u126 126),(R Z4865 u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6942,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2253,(R u63 Z3270 63),(R Z5490 u106 106)⟩,⟨⟨Z1341,(R (R Z7199 u82 82) u116 116),Z1341,Z1341⟩,Z2503,Z3716,(R Z5744 u32 32)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1859,Z7757,Z1859,Z1859⟩,(R (R Z2805 u86 86) u126 126),(R Z4544 u32 32)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z6721,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,Z2108,(R u127 Z3063 127),(R (R (R Z5104 u14 14) u26 26) u32 32)⟩,⟨⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z7029,(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,Z2318,Z3352,(R (R Z5538 u26 26) u32 32)⟩,⟨⟨(R Z1495 u94 94),(R Z7257 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2535 113),Z3769,Z5779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5797 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2541,Z3794⟩,⟨⟨Z244,(R Z6232 u82 82),Z244,Z244⟩,⟨(R (R Z1869 u104 104) u116 116),Z7764,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u63 Z2815 63),Z4581⟩,⟨⟨(R u79 Z646 79),(R (R Z6731 u74 74) u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2134 u106 106),Z3087,(R (R Z5112 u14 14) u26 26)⟩,⟨⟨(R Z1070 u86 86),(R (R Z7047 u74 74) u82 82),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2330,Z3395,(R (R Z5544 u26 26) u106 106)⟩⟩,⟨⟨⟨Z35,Z5970,Z35,Z35⟩,⟨Z1723,Z7368,Z1723,Z1723⟩,(R u49 Z2597 49),Z3863⟩,⟨⟨(R u79 Z341 79),Z6426,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1924,(R (R (R Z7800 u40 40) u104 104) u116 116),Z1924,Z1924⟩,(R (R Z2885 u24 24) u40 40),Z4716⟩,⟨⟨(R u15 Z726 15),(R (R Z6811 u40 40) u104 104),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2151,(R Z3175 u126 126),(R Z5161 u14 14)⟩,⟨⟨Z1129,(R Z7135 u74 74),Z1129,Z1129⟩,(R u62 Z2362 62),Z3528,(R Z5598 u32 32)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6034 u82 82),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1770,(R (R Z7590 u40 40) u104 104),Z1770,Z1770⟩,(R Z2673 u20 20),(R (R Z4134 u14 14) u26 26)⟩,⟨⟨(R u65 Z446 65),(R (R Z6574 u40 40) u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1958,(R (R (R Z7830 u40 40) u104 104) u116 116),Z1958,Z1958⟩,(R u113 Z2958 113),(R (R Z4822 u26 26) u72 72)⟩,⟨⟨(R u79 Z753 79),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2237,(R u127 Z3254 127),(R Z5428 u26 26)⟩,⟨⟨Z1265,(R Z7165 u74 74),Z1265,Z1265⟩,(R u127 (R u79 Z2443 79) 127),Z3661,(R Z5715 u32 32)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z6158 u74 74) u116 116),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1822,(R (R Z7734 u40 40) u104 104),Z1822,Z1822⟩,(R u62 Z2767 62),(R Z4508 u29 29)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z6646 u40 40) u104 104),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R Z2002 u40 40),(R u63 Z3024 63),(R (R Z4886 u72 72) u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6994 u40 40) u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u76 Z2275 76),(R u127 Z3298 127),(R (R Z5510 u26 26) u32 32)⟩,⟨⟨(R Z1388 u92 92),(R Z7223 u82 82),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2518 49),Z3739,Z5755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5805,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2545 49),Z3826⟩,⟨⟨Z282,Z6292,Z282,Z282⟩,⟨Z1887,Z7768,Z1887,Z1887⟩,(R u127 Z2834 127),Z4616⟩,⟨⟨(R u79 Z657 79),(R Z6754 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2139,Z3109,(R (R Z5138 u14 14) u32 32)⟩,⟨⟨Z1075,(R Z7062 u74 74),Z1075,Z1075⟩,Z2344,Z3413,(R Z5555 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5994,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1736,Z7386,Z1736,Z1736⟩,(R u113 Z2633 113),Z3874⟩,⟨⟨(R Z349 u72 72),(R Z6456 u92 92),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1932,(R (R Z7818 u40 40) u104 104),Z1932,Z1932⟩,Z2912,(R (R Z4758 u14 14) u72 72)⟩,⟨⟨(R u15 Z735 15),(R (R Z6856 u40 40) u104 104),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2155,(R u62 (R u30 Z3196 30) 62),(R (R Z5174 u14 14) u106 106)⟩,⟨⟨(R u88 Z1159 88),(R (R (R Z7152 u40 40) u74 74) u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2378,Z3575,(R (R Z5661 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6066,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1797,(R (R Z7617 u40 40) u104 104),Z1797,Z1797⟩,(R u113 Z2727 113),(R Z4184 u14 14)⟩,⟨⟨(R u65 Z452 65),Z6598,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1969,Z7835,Z1969,Z1969⟩,(R u62 Z2971 62),(R (R Z4847 u29 29) u72 72)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6912 u82 82),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2242,(R u127 Z3259 127),(R Z5450 u29 29)⟩,⟨⟨Z1285,(R (R Z7171 u74 74) u116 116),Z1285,Z1285⟩,(R Z2475 u40 40),Z3683,(R Z5730 u32 32)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z6186 u82 82) u92 92),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1832,(R (R Z7750 u40 40) u104 104),Z1832,Z1832⟩,Z2782,(R Z4524 u32 32)⟩,⟨⟨(R u79 Z555 79),(R Z6662 u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z2027 u104 104),(R u127 Z3049 127),(R (R Z5090 u14 14) u29 29)⟩,⟨⟨(R Z940 u20 20),(R (R Z7009 u40 40) u104 104),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u76 Z2286 76),Z3317,(R (R Z5528 u26 26) u29 29)⟩,⟨⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,(R u113 Z2527 113),Z3759,Z5759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5841 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7285 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2549 49),Z3831⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z6322 u40 40) u104 104),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1899,(R (R Z7778 u40 40) u104 104),Z1899,Z1899⟩,(R u127 Z2847 127),(R Z4656 u106 106)⟩,⟨⟨Z706,(R Z6758 u82 82),Z706,Z706⟩,Z2143,(R (R Z3122 u92 92) u116 116),(R Z5148 u14 14)⟩,⟨⟨(R u30 (R u22 Z1084 22) 30),(R (R Z7108 u74 74) u92 92),(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,Z2349,Z3488,(R (R Z5567 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6006,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1754,(R Z7424 u92 92),Z1754,Z1754⟩,(R Z2645 u116 116),Z3881⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6534,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1942,(R (R Z7822 u40 40) u104 104),Z1942,Z1942⟩,(R u113 Z2940 113),(R (R Z4806 u72 72) u106 106)⟩,⟨⟨(R u79 Z745 79),(R (R Z6865 u40 40) u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2212,(R u63 Z3238 63),(R Z5185 u14 14)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z7156 u40 40) u74 74) u104 104),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,(R Z2396 u106 106),Z3620,(R Z5703 u29 29)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6090 u116 116),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1812,(R (R (R Z7653 u40 40) u92 92) u104 104),Z1812,Z1812⟩,(R u113 Z2738 113),(R Z4344 u106 106)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z6622,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1973 u104 104),(R Z7840 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2995,(R (R Z4853 u32 32) u72 72)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z6925 u40 40) u104 104),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,Z2247,(R u63 (R u62 Z3266 62) 63),(R Z5460 u32 32)⟩,⟨⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z7195 u40 40) u82 82) u104 104),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,(R Z2479 u40 40),Z3703,(R (R Z5736 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6200 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1846,Z7754,Z1846,Z1846⟩,(R Z2802 u86 86),(R Z4538 u32 32)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z6710,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,Z2087,(R u127 Z3057 127),(R Z5098 u14 14)⟩,⟨⟨(R u84 Z953 84),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u84 Z953 84),(R u84 Z953 84)⟩,Z2295,Z3325,(R (R (R Z5535 u26 26) u32 32) u106 106)⟩,⟨⟨Z1492,(R (R Z7254 u82 82) u116 116),Z1492,Z1492⟩,(R u113 Z2531 113),Z3763,(R Z5772 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5869,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7356,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2573 113),Z3849⟩,⟨⟨(R u15 Z302 15),Z6346,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1918,(R Z7791 u116 116),Z1918,Z1918⟩,Z2859,Z4680⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z6762 u82 82),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,Z2147,(R u127 Z3163 127),(R Z5155 u14 14)⟩,⟨⟨(R u30 (R u22 Z1094 22) 30),(R Z7131 u74 74),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,(R u62 Z2354 62),Z3496,(R Z5577 u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6022,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1761,(R (R (R Z7471 u40 40) u104 104) u116 116),Z1761,Z1761⟩,(R Z2669 u20 20),(R (R Z4006 u32 32) u72 72)⟩,⟨⟨(R u1 Z414 1),Z6548,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1950 u40 40),(R (R Z7826 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u113 Z2952 113),(R (R Z4817 u26 26) u72 72)⟩,⟨⟨(R u79 Z749 79),Z6873,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2223,(R u127 Z3250 127),(R Z5421 u26 26)⟩,⟨⟨(R Z1259 u26 26),(R (R Z7160 u74 74) u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u63 (R u15 Z2417 15) 63),Z3639,(R Z5711 u32 32)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6130 u74 74),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1817,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z1817,Z1817⟩,(R u113 Z2745 113),(R Z4444 u106 106)⟩,⟨⟨(R u15 Z525 15),(R (R Z6636 u40 40) u104 104),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1989,(R Z7846 u116 116),Z1989,Z1989⟩,(R Z3015 u106 106),(R Z4866 u72 72)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6964 u40 40) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2254,(R u63 Z3272 63),(R Z5491 u106 106)⟩,⟨⟨Z1343,(R Z7201 u82 82),Z1343,Z1343⟩,(R Z2504 u104 104),Z3719,(R Z5747 u32 32)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6210 u82 82),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1865 u104 104) u116 116),Z7758,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z2806,(R Z4548 u32 32)⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z6722,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,Z2125,Z3068,(R (R Z5105 u14 14) u26 26)⟩,⟨⟨Z1023,(R Z7034 u116 116),Z1023,Z1023⟩,Z2319,Z3357,(R (R Z5539 u26 26) u32 32)⟩,⟨⟨(R Z1496 u94 94),(R (R (R Z7258 u40 40) u82 82) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2536 113),Z3771,Z5783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5798 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2542 49),Z3799⟩,⟨⟨Z247,Z6256,Z247,Z247⟩,⟨(R (R Z1870 u104 104) u116 116),Z7765,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u63 Z2820 63),Z4583⟩,⟨⟨(R u79 Z647 79),(R Z6740 u74 74),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2135,Z3091,(R (R Z5113 u14 14) u26 26)⟩,⟨⟨(R Z1071 u86 86),(R (R Z7051 u74 74) u82 82),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2341,Z3397,(R Z5547 u26 26)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5982 u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1729,Z7369,Z1729,Z1729⟩,(R u49 Z2598 49),Z3866⟩,⟨⟨(R u79 Z343 79),Z6428,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1929,(R (R Z7801 u40 40) u104 104),Z1929,Z1929⟩,(R u88 Z2889 88),Z4724⟩,⟨⟨(R u15 Z727 15),Z6839,(R u15 Z727 15),(R u15 Z727 15)⟩,Z2152,(R u62 Z3189 62),(R Z5162 u14 14)⟩,⟨⟨(R Z1153 u24 24),(R Z7136 u74 74),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u62 Z2365 62),Z3536,(R (R Z5601 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6042,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1788,(R (R Z7598 u40 40) u104 104),Z1788,Z1788⟩,(R u49 Z2706 49),(R (R Z4146 u14 14) u32 32)⟩,⟨⟨(R u65 Z447 65),(R (R Z6576 u40 40) u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1960,(R (R (R Z7831 u40 40) u104 104) u116 116),Z1960,Z1960⟩,Z2965,(R (R Z4823 u26 26) u72 72)⟩,⟨⟨(R u79 Z754 79),(R (R Z6905 u82 82) u92 92),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2238,(R u127 Z3256 127),(R Z5429 u26 26)⟩,⟨⟨Z1267,(R Z7166 u74 74),Z1267,Z1267⟩,(R u127 (R u79 Z2446 79) 127),Z3665,(R (R Z5718 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z6168 u74 74),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1826,(R (R Z7741 u40 40) u104 104),Z1826,Z1826⟩,(R u62 (R u22 Z2768 22) 62),(R Z4516 u32 32)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z6648 u40 40) u104 104),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z2016,(R u63 Z3025 63),(R Z4894 u72 72)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z6998 u116 116),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,Z2276,(R u127 Z3299 127),(R (R (R Z5521 u26 26) u29 29) u32 32)⟩,⟨⟨(R Z1389 u92 92),(R (R Z7224 u82 82) u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u49 Z2524 49),Z3747,Z5756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5812,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1655 u92 92) u94 94),(R (R Z7280 u82 82) u116 116),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,(R u49 Z2546 49),Z3828⟩,⟨⟨Z291,Z6298,Z291,Z291⟩,⟨Z1893,(R (R Z7769 u40 40) u104 104),Z1893,Z1893⟩,(R u127 Z2837 127),(R Z4624 u106 106)⟩,⟨⟨(R u79 Z658 79),(R Z6755 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2140,(R Z3118 u116 116),(R (R Z5139 u14 14) u32 32)⟩,⟨⟨(R u30 (R u22 Z1081 22) 30),(R Z7066 u74 74),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,Z2345,Z3417,(R Z5556 u26 26)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5998,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1737,Z7387,Z1737,Z1737⟩,(R u113 Z2634 113),Z3875⟩,⟨⟨(R Z374 u24 24),(R Z6458 u92 92),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1933,(R (R Z7819 u40 40) u104 104),Z1933,Z1933⟩,(R u49 Z2920 49),(R (R Z4759 u14 14) u72 72)⟩,⟨⟨(R u79 Z742 79),Z6857,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2156,(R u62 (R u30 Z3197 30) 62),(R (R Z5175 u14 14) u106 106)⟩,⟨⟨(R u88 Z1161 88),(R (R (R Z7153 u40 40) u74 74) u104 104),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2383,Z3582,(R Z5669 u29 29)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6070,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1798,(R (R (R Z7645 u40 40) u92 92) u104 104),Z1798,Z1798⟩,(R u113 Z2731 113),(R Z4322 u29 29)⟩,⟨⟨(R Z455 u74 74),Z6600,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1970,Z7836,Z1970,Z1970⟩,(R u62 Z2976 62),(R (R Z4849 u32 32) u72 72)⟩,⟨⟨(R u79 Z787 79),(R Z6913 u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2243,(R u127 Z3261 127),(R Z5452 u29 29)⟩,⟨⟨Z1286,(R (R (R Z7181 u40 40) u82 82) u104 104),Z1286,Z1286⟩,(R Z2476 u40 40),Z3684,(R (R Z5732 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6194 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1833,(R (R (R Z7751 u40 40) u104 104) u116 116),Z1833,Z1833⟩,Z2791,(R (R Z4528 u32 32) u106 106)⟩,⟨⟨(R u79 Z557 79),Z6672,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z2028 u104 104),(R u127 Z3050 127),(R Z5092 u14 14)⟩,⟨⟨(R Z941 u20 20),(R (R Z7016 u40 40) u104 104),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u76 Z2287 76),Z3318,(R (R Z5532 u26 26) u32 32)⟩,⟨⟨(R (R (R (R Z1420 u12 12) u20 20) u26 26) u32 32),(R (R Z7236 u82 82) u92 92),(R (R (R (R Z1420 u12 12) u20 20) u26 26) u32 32),(R (R (R (R Z1420 u12 12) u20 20) u26 26) u32 32)⟩,(R u113 Z2528 113),Z3760,(R Z5768 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5847 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7290 u82 82) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2550 49),Z3832⟩,⟨⟨(R Z298 u86 86),Z6326,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1901,(R (R (R Z7779 u40 40) u104 104) u116 116),Z1901,Z1901⟩,(R u127 Z2849 127),(R Z4660 u106 106)⟩,⟨⟨Z712,(R Z6759 u82 82),Z712,Z712⟩,Z2144,(R (R Z3123 u92 92) u116 116),(R Z5152 u14 14)⟩,⟨⟨(R u30 (R u22 Z1085 22) 30),(R (R Z7112 u74 74) u92 92),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,Z2350,Z3489,(R (R Z5568 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6008,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1757,(R (R Z7446 u40 40) u104 104),Z1757,Z1757⟩,Z2652,Z3885⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6536,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1943,(R (R Z7823 u40 40) u104 104),Z1943,Z1943⟩,(R u113 Z2943 113),(R (R (R Z4814 u26 26) u29 29) u72 72)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2214,(R u63 Z3247 63),(R Z5188 u14 14)⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z7157 u40 40) u74 74) u104 104),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R (R Z2397 u106 106) u126 126),Z3632,(R Z5708 u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6102 u74 74) u82 82),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1813,(R (R (R Z7660 u40 40) u92 92) u104 104),Z1813,Z1813⟩,(R u113 Z2739 113),Z4364⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z6628,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1974 u104 104),(R Z7841 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3006,(R (R Z4856 u32 32) u72 72)⟩,⟨⟨(R u79 Z794 79),(R (R Z6939 u40 40) u104 104),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2248,(R u63 (R u62 Z3267 62) 63),(R Z5466 u106 106)⟩,⟨⟨(R (R (R Z1338 u74 74) u82 82) u92 92),(R Z7197 u82 82),(R (R (R Z1338 u74 74) u82 82) u92 92),(R (R (R Z1338 u74 74) u82 82) u92 92)⟩,Z2492,Z3704,(R Z5740 u32 32)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6202 u82 82),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1848,Z7755,Z1848,Z1848⟩,(R (R Z2803 u86 86) u126 126),(R Z4540 u32 32)⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z6713 u74 74),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,Z2102,(R u127 Z3061 127),(R Z5099 u14 14)⟩,⟨⟨Z969,(R (R Z7020 u40 40) u104 104),Z969,Z969⟩,Z2300,Z3327,(R (R Z5536 u26 26) u32 32)⟩,⟨⟨Z1493,(R Z7255 u82 82),Z1493,Z1493⟩,(R u113 Z2533 113),Z3765,Z5775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5954,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7360,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2575 113),Z3854⟩,⟨⟨(R u15 Z308 15),Z6416,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1920,(R Z7794 u116 116),Z1920,Z1920⟩,(R (R Z2882 u24 24) u40 40),Z4688⟩,⟨⟨(R Z721 u94 94),Z6785,(R Z721 u94 94),(R Z721 u94 94)⟩,Z2148,(R u127 Z3164 127),(R (R Z5158 u14 14) u106 106)⟩,⟨⟨(R u22 Z1095 22),(R Z7132 u74 74),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u62 Z2356 62),Z3498,(R Z5581 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6026,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1762 u106 106),(R (R Z7472 u40 40) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2670 u20 20),(R (R Z4008 u32 32) u72 72)⟩,⟨⟨(R u1 Z415 1),(R Z6558 u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1955,(R (R (R Z7827 u40 40) u104 104) u116 116),Z1955,Z1955⟩,(R u113 Z2953 113),(R (R (R Z4819 u26 26) u72 72) u106 106)⟩,⟨⟨(R u79 Z750 79),(R Z6881 u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2224,(R u127 Z3251 127),(R Z5422 u26 26)⟩,⟨⟨(R (R Z1260 u26 26) u29 29),(R Z7161 u74 74),(R (R Z1260 u26 26) u29 29),(R (R Z1260 u26 26) u29 29)⟩,(R u63 (R u15 Z2420 15) 63),Z3641,(R Z5712 u32 32)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z6136 u74 74),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1818,(R (R (R Z7671 u40 40) u92 92) u104 104),Z1818,Z1818⟩,Z2750,(R (R Z4470 u29 29) u32 32)⟩,⟨⟨(R u15 Z531 15),(R (R Z6640 u40 40) u104 104),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1993,Z7851,Z1993,Z1993⟩,(R (R Z3016 u106 106) u126 126),(R (R Z4869 u72 72) u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6972 u92 92),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2256,(R u127 Z3295 127),(R Z5492 u106 106)⟩,⟨⟨Z1364,(R Z7218 u82 82),Z1364,Z1364⟩,(R Z2505 u104 104),Z3721,(R Z5748 u32 32)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6212 u82 82),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1866 u104 104),Z7759,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u63 Z2808 63),(R Z4564 u106 106)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z6723,(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,(R Z2130 u106 106),Z3071,(R (R (R Z5108 u14 14) u26 26) u106 106)⟩,⟨⟨(R Z1049 u29 29),(R Z7035 u116 116),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2326,Z3359,(R (R Z5540 u26 26) u32 32)⟩,⟨⟨(R Z1497 u94 94),(R Z7263 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2537 113),Z3773,Z5784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5799 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2543 49),Z3800⟩,⟨⟨(R u22 Z263 22),(R (R Z6266 u40 40) u104 104),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1871,(R Z7766 u116 116),Z1871,Z1871⟩,(R u63 Z2823 63),Z4584⟩,⟨⟨(R u79 Z648 79),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2137,Z3092,(R (R (R Z5127 u14 14) u29 29) u32 32)⟩,⟨⟨(R Z1072 u86 86),(R (R Z7052 u74 74) u82 82),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2342,Z3399,(R Z5548 u26 26)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5990,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1733,(R (R (R Z7380 u40 40) u104 104) u116 116),Z1733,Z1733⟩,(R u49 Z2610 49),Z3868⟩,⟨⟨(R u79 Z344 79),Z6442,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1930,(R (R Z7802 u40 40) u104 104),Z1930,Z1930⟩,(R u88 Z2900 88),(R (R Z4753 u14 14) u72 72)⟩,⟨⟨(R u15 Z728 15),(R (R Z6841 u40 40) u104 104),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2153,(R u62 Z3194 62),(R Z5163 u14 14)⟩,⟨⟨(R u88 Z1156 88),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R Z2370 u14 14),Z3553,(R Z5606 u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6050,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1789,(R (R Z7614 u40 40) u104 104),Z1789,Z1789⟩,(R u49 Z2707 49),(R (R Z4148 u14 14) u32 32)⟩,⟨⟨(R u65 Z449 65),Z6580,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1967,(R (R Z7832 u40 40) u104 104),Z1967,Z1967⟩,(R u62 Z2966 62),(R (R Z4824 u26 26) u72 72)⟩,⟨⟨(R u79 Z757 79),(R Z6907 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2240,(R u127 Z3257 127),(R Z5436 u106 106)⟩,⟨⟨Z1268,(R Z7169 u74 74),Z1268,Z1268⟩,(R u127 (R u79 Z2447 79) 127),Z3672,(R Z5721 u32 32)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6172 u82 82),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1827,(R (R Z7748 u40 40) u104 104),Z1827,Z1827⟩,(R u22 Z2769 22),(R Z4520 u32 32)⟩,⟨⟨(R u79 Z550 79),(R (R Z6652 u40 40) u104 104),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z2024 u104 104),(R u63 Z3037 63),(R Z4901 u72 72)⟩,⟨⟨Z917,Z7000,Z917,Z917⟩,(R u76 Z2277 76),(R u127 Z3300 127),(R (R (R Z5525 u26 26) u29 29) u106 106)⟩,⟨⟨(R Z1390 u92 92),(R Z7225 u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2525 113),Z3756,Z5757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5814,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1659,(R Z7281 u82 82),Z1659,Z1659⟩,(R u49 Z2547 49),Z3829⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z6310,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1894,(R (R Z7776 u40 40) u104 104),Z1894,Z1894⟩,(R u127 Z2840 127),Z4644⟩,⟨⟨(R u79 Z659 79),(R Z6756 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2141,(R (R Z3119 u92 92) u116 116),(R (R (R Z5141 u14 14) u32 32) u106 106)⟩,⟨⟨(R u22 Z1082 22),(R Z7067 u74 74),(R u22 Z1082 22),(R u22 Z1082 22)⟩,Z2347,Z3418,(R Z5557 u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6002 u40 40) u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1750,Z7390,Z1750,Z1750⟩,(R u113 Z2635 113),Z3878⟩,⟨⟨(R Z375 u40 40),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1934,(R (R (R Z7820 u40 40) u104 104) u116 116),Z1934,Z1934⟩,(R u49 Z2921 49),(R (R Z4766 u14 14) u72 72)⟩,⟨⟨(R u79 Z743 79),(R (R Z6863 u40 40) u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2189,(R u62 Z3198 62),(R (R Z5176 u14 14) u106 106)⟩,⟨⟨Z1171,(R (R (R Z7154 u40 40) u74 74) u104 104),Z1171,Z1171⟩,Z2389,Z3585,(R (R Z5673 u29 29) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6074 u40 40) u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1808,(R Z7646 u92 92),Z1808,Z1808⟩,(R u113 Z2732 113),(R Z4326 u32 32)⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R (R Z6604 u40 40) u104 104),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R Z1971 u104 104),Z7838,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u62 Z2977 62),(R (R Z4851 u32 32) u72 72)⟩,⟨⟨(R u79 Z788 79),(R (R Z6914 u82 82) u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2244,(R u127 Z3263 127),(R Z5454 u32 32)⟩,⟨⟨Z1287,(R Z7186 u82 82),Z1287,Z1287⟩,Z2477,Z3686,(R (R Z5734 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6196 u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1834,(R (R Z7752 u40 40) u104 104),Z1834,Z1834⟩,(R Z2800 u126 126),(R Z4532 u32 32)⟩,⟨⟨(R u76 Z600 76),Z6688,(R u76 Z600 76),(R u76 Z600 76)⟩,Z2029,(R u127 Z3051 127),(R Z5093 u14 14)⟩,⟨⟨(R u84 Z948 84),(R (R Z7017 u40 40) u104 104),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u76 Z2288 76),Z3320,(R (R Z5533 u26 26) u32 32)⟩,⟨⟨Z1490,(R (R (R Z7250 u40 40) u82 82) u104 104),Z1490,Z1490⟩,(R u113 Z2529 113),Z3761,(R Z5769 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5848 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7291 u82 82) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2551 49),Z3847⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z6338 u116 116),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1906,(R (R Z7780 u40 40) u104 104),Z1906,Z1906⟩,(R u127 Z2850 127),(R Z4664 u106 106)⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z6760 u82 82),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,Z2145,(R u63 (R u62 Z3127 62) 63),(R Z5153 u14 14)⟩,⟨⟨(R u22 Z1086 22),(R (R Z7117 u74 74) u92 92),(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u62 Z2351 62),Z3493,(R (R Z5570 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6010,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1759 u106 106),(R (R Z7454 u40 40) u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2658,(R Z3930 u32 32)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z6542 u40 40) u104 104),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1944,(R (R (R Z7824 u40 40) u104 104) u116 116),Z1944,Z1944⟩,(R u113 Z2946 113),(R (R (R Z4815 u26 26) u32 32) u72 72)⟩,⟨⟨(R u79 Z747 79),(R (R Z6867 u40 40) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2217,(R u127 Z3248 127),(R Z5190 u14 14)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R Z7158 u74 74),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,(R (R Z2400 u106 106) u126 126),Z3633,(R Z5709 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6108 u74 74),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1814,(R (R (R Z7668 u40 40) u92 92) u104 104),Z1814,Z1814⟩,(R u113 Z2743 113),(R (R Z4374 u26 26) u29 29)⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R (R Z6630 u40 40) u104 104),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R Z1976 u104 104),Z7842,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z3012 u106 106) u126 126),(R (R Z4857 u32 32) u72 72)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6941,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2250,(R u63 Z3269 63),(R Z5488 u106 106)⟩,⟨⟨(R (R (R (R Z1340 u74 74) u82 82) u92 92) u94 94),(R Z7198 u82 82),(R (R (R (R Z1340 u74 74) u82 82) u92 92) u94 94),(R (R (R (R Z1340 u74 74) u82 82) u92 92) u94 94)⟩,(R Z2502 u104 104),Z3706,(R Z5741 u32 32)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1853,(R Z7756 u116 116),Z1853,Z1853⟩,(R (R Z2804 u86 86) u126 126),(R Z4542 u32 32)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R Z6714 u82 82),(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,Z2107,(R u127 Z3062 127),(R Z5100 u14 14)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z7021 u40 40) u104 104),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,Z2316,Z3351,(R (R Z5537 u26 26) u32 32)⟩,⟨⟨(R Z1494 u94 94),(R Z7256 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2534 113),Z3767,Z5777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5958 u74 74),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7361,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2593 u82 82) u116 116),Z3860⟩,⟨⟨(R u15 Z309 15),(R (R Z6422 u40 40) u104 104),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1922,(R (R Z7798 u40 40) u104 104),Z1922,Z1922⟩,(R (R Z2883 u24 24) u40 40),Z4704⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z6791,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,Z2149,(R u127 Z3165 127),(R Z5159 u14 14)⟩,⟨⟨(R u30 (R u22 Z1096 22) 30),(R Z7133 u74 74),(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,Z2359,Z3521,(R Z5582 u26 26)⟩⟩,⟨⟨⟨Z88,Z6028,Z88,Z88⟩,⟨(R Z1763 u106 106),Z7481,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2671 u20 20),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R u1 Z424 1),Z6566,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1956,(R (R Z7828 u40 40) u104 104),Z1956,Z1956⟩,(R u113 Z2955 113),(R (R Z4820 u26 26) u72 72)⟩,⟨⟨(R u79 Z751 79),(R (R Z6884 u74 74) u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2229,(R u127 Z3252 127),(R (R Z5424 u26 26) u106 106)⟩,⟨⟨Z1262,(R Z7162 u74 74),Z1262,Z1262⟩,(R u63 (R u15 Z2421 15) 63),Z3642,(R Z5713 u32 32)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R (R (R Z6142 u40 40) u74 74) u104 104),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1820,(R (R (R Z7672 u40 40) u92 92) u104 104),Z1820,Z1820⟩,Z2753,(R (R Z4472 u29 29) u32 32)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1999 u40 40),(R Z7852 u116 116),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R (R Z3017 u106 106) u126 126),(R (R Z4884 u72 72) u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2259,(R u127 Z3296 127),Z5506⟩,⟨⟨Z1381,(R Z7219 u82 82),Z1381,Z1381⟩,(R u49 Z2509 49),Z3722,(R Z5750 u32 32)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6222 u82 82) u116 116),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7761,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u63 Z2811 63),Z4568⟩,⟨⟨Z618,(R (R Z6724 u40 40) u104 104),Z618,Z618⟩,(R Z2131 u106 106),Z3085,(R (R Z5109 u14 14) u26 26)⟩,⟨⟨Z1063,(R (R Z7043 u74 74) u82 82),Z1063,Z1063⟩,Z2327,Z3378,(R Z5542 u26 26)⟩,⟨⟨Z1499,(R (R (R Z7265 u40 40) u82 82) u104 104),Z1499,Z1499⟩,(R u113 Z2538 113),Z3774,Z5786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18365 ok18365)
