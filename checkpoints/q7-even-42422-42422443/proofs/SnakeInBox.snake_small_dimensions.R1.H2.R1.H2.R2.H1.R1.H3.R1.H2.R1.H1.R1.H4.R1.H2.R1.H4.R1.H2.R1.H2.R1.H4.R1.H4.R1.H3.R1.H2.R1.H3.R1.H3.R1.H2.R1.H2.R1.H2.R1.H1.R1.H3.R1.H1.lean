import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293533) (lf 1099008061383475220) (lf 57349)) (node (lf 10847144907794593103878) (lf 963849490866536464) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 1008923976758116410) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 972882534818578482) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 783715955829489692) (lf 6936777503711955402790) (lf 13624270987)) (node (lf 1466419) (lf 1080949679992766492) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1135030265225117774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 134153572704324) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659603) (lf 878307492936286266) (lf 846774593460338738) (lf 5838659603)) (node (lf 94905178124558541550665770) (lf 1135039055815114796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353181) (lf 16375341064) (lf 16980353181) (lf 16980353181)) (node (lf 8658034753) (lf 747678904554258440) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730837) (lf 123159933640794) (lf 1062952873401057340) (lf 121508719730837)) (node (lf 12953559225) (lf 138551887888436) (lf 12953559225) (lf 12953559225)) (node (lf 13282196226605860044900) (lf 90166933577764) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162419) (lf 6789140490831622602772) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335431) (lf 3342701) (lf 801730900605157412) (lf 1335431)) (node (lf 32438747504683) (lf 864776894657429532) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 1116998268757901376) (lf 61028197556295) (lf 61028197556295)) (node (lf 138555110105316) (lf 1004411580903374904) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3154239495) (lf 1134996726765027356) (lf 1098993768940060710) (lf 3154239495)) (node (lf 31339638579221) (lf 5637570604) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622509769) (lf 9150566962934502342742) (lf 123709622509769) (lf 123709622509769)) (node (lf 139105067245805) (lf 1004421477716131914) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12416458901) (lf 105564055699520) (lf 7453331383668640809016) (lf 12416458901)) (node (lf 9224227824150619963546) (lf 109962840408110) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 882810540257738772) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 801731996492808200) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 1135043458626453624) (lf 1099008064604700740) (lf 1319055)) (node (lf 1459212463387459588) (lf 1080983764853276724) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846250155) (lf 1004410480183771174) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 1098969578475929620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1351813) (lf 3391869) (lf 8117414159328276348964) (lf 1351813)) (node (lf 59927477723179) (lf 927827290380206108) (lf 59927477723179) (lf 59927477723179)) (node (lf 47834460741651) (lf 117661166649428) (lf 47834460741651) (lf 47834460741651)) (node (lf 2039929) (lf 1004413780195098684) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 138549404860460) (lf 7453331375972059414570) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 1116994970222805036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104575551798932480008470554) (lf 105015306608690) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513900345000124) (lf 1062972121699680338) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107389979) (lf 117661167542358) (lf 8117513249515194957880) (lf 6107389979)) (node (lf 35738221912093) (lf 1135030263077634094) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925315) (lf 134153237594132) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 97863514603528) (lf 3293461) (lf 3293461))) (node (node (lf 4362346513) (lf 837748699420852240) (lf 1099008065946878040) (lf 4362346513)) (node (lf 118210990497927) (lf 1008911881861595190) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484331) (lf 860290894329774122) (lf 16980484331) (lf 16980484331)) (node (lf 3342663) (lf 7305739396888977145876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 89619861766160) (lf 8117513238520078680100) (lf 13356032135)) (node (lf 11745419407) (lf 864776895999770652) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369477) (lf 136354475868280) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956054201) (lf 891820491177246788) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1220629) (lf 13086916660) (lf 990885383489945642) (lf 1220629)) (node (lf 66524279136309) (lf 123159127375916) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 122608163454984) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 122610311299164) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 1135020366734786638) (lf 8117459208518689669180) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 109964048203828) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443547813) (lf 882795693293994020) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 972880879511109640) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 9150422809263519252496) (lf 1368227) (lf 1368227)) (node (lf 14497161412) (lf 1135030263614505014) (lf 14497161412) (lf 14497161412)) (node (lf 16040911055) (lf 122606955855914) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 1098981673104015380) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548869) (lf 3195235) (lf 8707610890496253411364) (lf 548869)) (node (lf 15503581351) (lf 1116971880478834704) (lf 15503581351) (lf 15503581351)) (node (lf 15906611403) (lf 109964048367680) (lf 15906611403) (lf 15906611403)) (node (lf 16577880243) (lf 105015306682418) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537279627) (lf 864780749122306076) (lf 6936804525309719674918) (lf 10537279627)) (node (lf 92487031301390908245950482) (lf 1008923974744850460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441649815) (lf 1135024762163740756) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 1004418178912763974) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237139) (lf 102265520816186) (lf 1098986073163857970) (lf 1237139)) (node (lf 103916399648939) (lf 1116988373152989230) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 1004392886789505044) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 882786895388639240) (lf 17249050849) (lf 17249050849))) (node (node (lf 270359) (lf 1135026965952036954) (lf 8707755023276515573828) (lf 270359)) (node (lf 17248559289) (lf 123159127375924) (lf 17248559289) (lf 17248559289)) (node (lf 1621361844068098148) (lf 1062939679261450276) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408183) (lf 7748371182666264117268) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3457393) (lf 7231952429390097743908) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 963856087935975452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532684431) (lf 1008926176184057920) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147447) (lf 1004423675531460664) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 100066497314860) (lf 6936777505910978658346) (lf 11745222795)) (node (lf 33538930286629) (lf 138546787024940) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384969) (lf 1135030265761988694) (lf 14564384969) (lf 14564384969)) (node (lf 139105067049149) (lf 122609103339594) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101165808402580) (lf 981891934036115520) (lf 846777891995222072) (lf 101165808402580)) (node (lf 35738222026797) (lf 1117002670428586030) (lf 35738222026797) (lf 35738222026797)) (node (lf 843811) (lf 1004413777510744084) (lf 843811) (lf 843811)) (node (lf 3318163) (lf 828755793682972680) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 900805697044971536) (lf 1098999268645765190) (lf 1269903)) (node (lf 15369576645) (lf 136354475212852) (lf 15369576645) (lf 15369576645)) (node (lf 68726792478765) (lf 1004418176765280294) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522881) (lf 7231889370199221420052) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 7748515306650433257508) (lf 13221798021)) (node (lf 1351139265865949226) (lf 1080949679992504348) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 102158438002440724053245970) (lf 136352864600148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66527500640313) (lf 1004421476776607804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422773267) (lf 864786796906020910) (lf 846770195413827626) (lf 3422773267)) (node (lf 101717107957927) (lf 123158187737132) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 120959097626716) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 134155385585746) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 131954818441328) (lf 1098997068682952760) (lf 14698127515)) (node (lf 68723570810925) (lf 109963377033268) (lf 68723570810925) (lf 68723570810925)) (node (lf 8929278100447367282850) (lf 1004393987374891044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 882806686598234120) (lf 3391773) (lf 3391773))) (node (node (lf 15100813469) (lf 981863889644191760) (lf 134156257165416) (lf 15100813469)) (node (lf 127008023044231) (lf 1080973873946427446) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484325) (lf 882798991828877354) (lf 16980484325) (lf 16980484325)) (node (lf 3342667) (lf 8117396136133673811988) (lf 3342667) (lf 3342667)))) (node (node (node (lf 145136138895364) (lf 109962102702096) (lf 972867686445547556) (lf 145136138895364)) (node (lf 131403384971407) (lf 109961632448540) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 1135043458961997944) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 909834883244310596) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801187861) (lf 15033983028) (lf 134151827947562) (lf 46732801187861)) (node (lf 12953526455) (lf 136347495596076) (lf 12953526455) (lf 12953526455)) (node (lf 1567320846287716380) (lf 122608834625544) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056383) (lf 134155183317084) (lf 2056383) (lf 2056383))) (node (node (lf 10537361557) (lf 119859854393428) (lf 8117477222917199183932) (lf 10537361557)) (node (lf 516151) (lf 981890277923356724) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1004411579561197604) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 134153035546632) (lf 3309863) (lf 3309863))) (node (node (lf 29140078338053) (lf 9150449830861283524624) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979607051) (lf 1008911882130030650) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974385) (lf 1004403883919212594) (lf 1974385) (lf 1974385)) (node (lf 3211609) (lf 1098986071150592020) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 7231889378995314442276) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 1008926172962832400) (lf 127005338427527) (lf 127005338427527)) (node (lf 1810629) (lf 1080973874617516096) (lf 1810629) (lf 1810629)) (node (lf 9224480056519836713138) (lf 1062947375842844722) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187973) (lf 89620667334684) (lf 1098979475288686630) (lf 1187973)) (node (lf 133602945163411) (lf 1135030261869674524) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191327264458147414166) (lf 1135026961187029076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889492573) (lf 122608834904134) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12282159251) (lf 123158390063162) (lf 990889781536456754) (lf 12282159251)) (node (lf 138001394393259) (lf 7084387489496965791790) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 765693306889125908) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 747687700647411720) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 131956429316208) (lf 8707809066472044118084) (lf 221199)) (node (lf 614467) (lf 15033073716) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 134155385208868) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 8707601874500905631764) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3375481) (lf 828752498369429540) (lf 1089541)) (node (lf 129205167055019) (lf 1134992876326191132) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 1135030264285593664) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130775) (lf 134152767397944) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 13423108140) (lf 7305739408983605051434) (lf 13892968591)) (node (lf 93089501971846011145191444) (lf 100061195714604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16711950553) (lf 9298276025712291807322) (lf 16711950553) (lf 16711950553)) (node (lf 141304224653501) (lf 134153975357514) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118759605141654) (lf 1080971125838446656) (lf 7969876246530466807864) (lf 118759605141654)) (node (lf 33539064504349) (lf 963865983540953134) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 990896931314827284) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 1062942977795899400) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 109960826814480) (lf 990902975675990090) (lf 1564823)) (node (lf 12027736550504854511682) (lf 1135043453861691444) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314408036) (lf 122606687420454) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 1098971777499217940) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 8707745998485074772004) (lf 2617319431)) (node (lf 61026049810471) (lf 819740899725983772) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092909203) (lf 1080981571735781462) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872496543862660726840) (lf 105015977771068) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12013707411) (lf 123156980588590) (lf 882798992432857130) (lf 12013707411)) (node (lf 135801968418983) (lf 113263120072748) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 105014366601224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 1062968272133914712) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 134152767471672) (lf 14698111115)) (node (lf 106115557187741) (lf 1135007169977434164) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258149) (lf 860285396368900132) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 972878680487821320) (lf 3359007) (lf 3359007))) (node (node (lf 15100813457) (lf 1134986279256490000) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 123157516812342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 909832139498405930) (lf 7584210991) (lf 7584210991)) (node (lf 3342673) (lf 7231970434992514236436) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2885902347) (lf 981874338628845584) (lf 8707854084876131860516) (lf 2885902347)) (node (lf 1433745) (lf 1080973872201596956) (lf 1433745) (lf 1433745)) (node (lf 51132995510293) (lf 1135020364117213262) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 1004423676336767044) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981059645553156114) (lf 864791194952532022) (lf 7748461271151486107698) (lf 10182981059645553156114)) (node (lf 16711622839) (lf 1117010363385823276) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 122610042732552) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 129757338239080) (lf 1958111) (lf 1958111))) (node (node (lf 14832345243) (lf 136352529055828) (lf 945859282820808764) (lf 14832345243)) (node (lf 1564855) (lf 1135012667535654964) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 945860936114782244) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 111057654333448) (lf 3391789) (lf 3391789))) (node (node (lf 10773348927598900822020) (lf 963880281084444688) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175328519691862294538) (lf 123158725607482) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584194665) (lf 882810542271004722) (lf 7584194665) (lf 7584194665)) (node (lf 3391835) (lf 1098989369685524500) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 8707628904894762926116) (lf 1335429)) (node (lf 1515687) (lf 1135030261064368144) (lf 1515687) (lf 1515687)) (node (lf 1695823) (lf 1008919579114192960) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863588) (lf 860290895269298232) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 123158389817372) (lf 846767996390572070) (lf 1171471)) (node (lf 1089973376418857106) (lf 100059182432300) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777753) (lf 1135039055815114836) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227422780) (lf 134153707708486) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429905047) (lf 109964049014848) (lf 134152364818482) (lf 14429905047)) (node (lf 138001260044443) (lf 1008908582789791790) (lf 138001260044443) (lf 138001260044443)) (node (lf 9445746397716005191840) (lf 1004403881905946644) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9482761497348356702400) (lf 882795691481792520) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 778255) (lf 138553499082876) (lf 8707854102468317904964) (lf 778255)) (node (lf 1663171) (lf 123159664312372) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 1004403883113906214) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 6936723450620822208532) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 7305757420083579682852) (lf 2483200005)) (node (lf 1053944578863022218) (lf 1008901984511967260) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 22549217296) (lf 981897981886939214) (lf 22549217296) (lf 22549217296)) (node (lf 16577781975) (lf 1004410481660166204) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 15032746019) (lf 828755796904312874) (lf 2214731785)) (node (lf 1499191) (lf 109963645501484) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 9298276037806919712880) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 1004423677276291154) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959660571) (lf 1135014321366990912) (lf 7969885253729721565240) (lf 3959660571)) (node (lf 68723570860061) (lf 1135002771931168814) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 122605479460884) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 882803388063301640) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 900815592649768976) (lf 1098999269451071570) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 1008908583326662710) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788191944845590572) (lf 134151559438374) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162439) (lf 8707664924895688933396) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 1098987171735978020) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 837755298235498524) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 1080983770759037018) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775325369) (lf 1062972120223285308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 1116999921649516590) (lf 909820590197129258) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 15034023980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 105014769303560) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 134154915668056) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069845) (lf 123159128072270) (lf 882808888037507132) (lf 51129237069845)) (node (lf 105565801365660) (lf 102260219002932) (lf 105565801365660) (lf 105565801365660)) (node (lf 16443613413) (lf 860290893927120932) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 134152767078408) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 1008906381753237520) (lf 319523) (lf 319523)) (node (lf 118760746303684) (lf 1008923976489680950) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194319) (lf 990896932791222314) (lf 16175194319) (lf 16175194319)) (node (lf 3375445) (lf 7969840197942238478356) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1269899) (lf 1116982327450206224) (lf 1099008062457217060) (lf 1269899)) (node (lf 1974465) (lf 1008919576698273820) (lf 1974465) (lf 1974465)) (node (lf 48934106587207) (lf 1008926177123582030) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 1062957277017636932) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 123157517459510) (lf 1098979476093993010) (lf 10537312403)) (node (lf 16711688377) (lf 131956428636204) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 14966128648) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 134156257845356) (lf 8658067577) (lf 8658067577))) (node (node (lf 12684894365) (lf 123159665205334) (lf 1098997068951388220) (lf 12684894365)) (node (lf 11806492703664705601592) (lf 119860189937716) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 990896932388569124) (lf 16577781927) (lf 16577781927)) (node (lf 3408175) (lf 129749620686856) (lf 3408175) (lf 3408175))) (node (node (lf 30239724199943) (lf 1117002668415320080) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893197963) (lf 1008919578711539770) (lf 13893197963) (lf 13893197963)) (node (lf 140753663541484) (lf 909832140035276850) (lf 140753663541484) (lf 140753663541484)) (node (lf 3539291) (lf 8707854076080038838292) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 6272640672762163413028) (lf 90117)) (node (lf 10847144912192639614982) (lf 981863889644453904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832722117) (lf 1117015865373425722) (lf 14832722117) (lf 14832722117)) (node (lf 16443662547) (lf 1004421476105519154) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 89620667072540) (lf 7231925408891845099558) (lf 11476885643)) (node (lf 32439284441139) (lf 1116978477548601372) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 981902372551442516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 134155385471044) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838659591) (lf 109964250529850) (lf 8707709977384637136946) (lf 5838659591)) (node (lf 94905178124558541550665754) (lf 109962840145966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 16376389640) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 801722100888010760) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832607389) (lf 1080983768276009050) (lf 134153035907132) (lf 14832607389)) (node (lf 12953559201) (lf 113255335444532) (lf 12953559201) (lf 12953559201)) (node (lf 1621357445551800420) (lf 122606553202724) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375413) (lf 6936714443421567451156) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3285391) (lf 8707664933691781955620) (lf 1597575)) (node (lf 58827026571307) (lf 109961632120860) (lf 58827026571307) (lf 58827026571307)) (node (lf 131405532717255) (lf 1135012667535818816) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 909832140437930040) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 1135014318951071772) (lf 1062940778773151782) (lf 5301985295)) (node (lf 33538661834789) (lf 15032811564) (lf 33538661834789) (lf 33538661834789)) (node (lf 136904298930391) (lf 9298140915524447191126) (lf 136904298930391) (lf 136904298930391)) (node (lf 139105067245789) (lf 1004423676739420234) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14563942549) (lf 107215269298240) (lf 7748479288848530505784) (lf 14563942549)) (node (lf 9224227823600260169882) (lf 963880283097710638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1004410478975811604) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 828753594659684360) (lf 3252619) (lf 3252619))) (node (node (lf 1564833) (lf 702640709660016656) (lf 8117477228414757322822) (lf 1564833)) (node (lf 1459221259480481796) (lf 1117012562409111604) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 891817740720455718) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 6567806583544469602324) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1613957) (lf 3416479) (lf 846766896878944292) (lf 1613957)) (node (lf 59927477723173) (lf 963856087936040988) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026200147) (lf 119860189937748) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528440295513) (lf 945860937725395004) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422724115) (lf 95668450787374) (lf 7748479281151949111338) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 1135009369000722476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 105015709261880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 134154512121919) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361555) (lf 119860190797914) (lf 1098993770148020280) (lf 10537361555)) (node (lf 68723839311917) (lf 9298239972726016966702) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925283) (lf 134150351478804) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 1062947375842476040) (lf 3326229) (lf 3326229))) (node (node (lf 1319069) (lf 864770297587728400) (lf 1062970465587101788) (lf 1319069)) (node (lf 127007083520135) (lf 9298023804341949300790) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091621) (lf 846770194809847850) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162443) (lf 7453313349478921994260) (lf 3162443) (lf 3162443)))) (node (node (node (lf 891803995751956615) (lf 837759150552727568) (lf 945846088681275428) (lf 891803995751956615)) (node (lf 16040452263) (lf 1008911880116764700) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 138553499123836) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284696) (lf 891820484734795844) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46732801122323) (lf 119852807651363) (lf 8707854088174666743850) (lf 46732801122323)) (node (lf 66524816023607) (lf 117653516222508) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 107764957872136) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 1062970465587028060) (lf 2056439) (lf 2056439))) (node (node (lf 10478164998020239958042) (lf 1135020368882270286) (lf 1098987173346590780) (lf 10478164998020239958042)) (node (lf 138551351550108) (lf 927847081589604404) (lf 138551351550108) (lf 138551351550108)) (node (lf 15369543845) (lf 1004410480049553444) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 990895278289027080) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 900825488254566416) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 9298276005921082507318) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1062954526829281322) (lf 16040911023) (lf 16040911023)) (node (lf 3490135) (lf 8117450179329202356244) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 90119) (lf 3309923) (lf 1098969579549671460) (lf 90119)) (node (lf 12282290311) (lf 1134986279256752144) (lf 12282290311) (lf 12282290311)) (node (lf 1810635) (lf 963880284305670208) (lf 1810635) (lf 1810635)) (node (lf 16846315731) (lf 97863514972210) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187979) (lf 878307490923020316) (lf 7305739406784581795878) (lf 1187979)) (node (lf 92487031319405306755432466) (lf 1008926173768138780) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 123159932780628) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 1004421477447696454) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237127) (lf 981886984287633466) (lf 1098987172675502130) (lf 1237127)) (node (lf 103916399648923) (lf 1135002771930906670) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 860278798225293332) (lf 778319) (lf 778319)) (node (lf 17249050817) (lf 81370839941128) (lf 17249050817) (lf 17249050817))) (node (node (lf 270351) (lf 131956428636195) (lf 1098987173883461700) (lf 270351)) (node (lf 9445602264933595545760) (lf 1117005965339246644) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 1062972118612672548) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 7969732111551181389844) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3482023) (lf 7305739405685070168100) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 123155771654172) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998051014) (lf 9298140903429819285568) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 122607895380024) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 102265520603180) (lf 1098976177022189610) (lf 13892706443)) (node (lf 33538930286613) (lf 837769590141796396) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711885015) (lf 1080987070501879898) (lf 16711885015) (lf 16711885015)) (node (lf 141304224719085) (lf 1062960575552520266) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118757994446996) (lf 123158188548160) (lf 8707709980683172020280) (lf 118757994446996)) (node (lf 35738222026781) (lf 1135017068938100782) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 945860935041040404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 846770192460890120) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 702640712344371216) (lf 1062958370959196230) (lf 1564827)) (node (lf 13490495621) (lf 138553498501172) (lf 13490495621) (lf 13490495621)) (node (lf 62129722662957) (lf 1004421475300212774) (lf 62129722662957) (lf 62129722662957)) (node (lf 3547567) (lf 8117333085738890510356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3539325) (lf 7969876235535350530084) (lf 1105927)) (node (lf 1351139265865949220) (lf 1116978477548339228) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 102158438020455122562727954) (lf 138551887888468) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417176) (lf 990896933999181884) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 5570453523) (lf 878307492130979886) (lf 8707709972986590625834) (lf 5570453523)) (node (lf 101717107957911) (lf 1080969471201902636) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 14966128703) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 990910678095855704) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 136352865214584) (lf 8707854095871248138296) (lf 12550627475)) (node (lf 68723570810909) (lf 100061195714612) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 860280998322323492) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 891813885987192840) (lf 3440925) (lf 3440925))) (node (node (lf 1319057) (lf 123154966413328) (lf 1319057) (lf 1319057)) (node (lf 8486466157489772093634) (lf 1117002670965456950) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399416036) (lf 1004410480452206634) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178833) (lf 828743702276407316) (lf 3178833) (lf 3178833)))) (node (node (node (lf 145136608681990) (lf 109964250185744) (lf 8707836070477622345764) (lf 145136608681990)) (node (lf 131403384938639) (lf 963880281889751068) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076869) (lf 963883575726997582) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315055288) (lf 1004413780731969604) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46732801122309) (lf 131952334995508) (lf 6936804531906789441586) (lf 46732801122309)) (node (lf 12953526455) (lf 138546787287084) (lf 12953526455) (lf 12953526455)) (node (lf 12839492372788973043740) (lf 111063492804616) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023663) (lf 134155385667676) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 15033720916) (lf 909830485801779260) (lf 103914386186389)) (node (lf 516143) (lf 123158187737140) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 909832139095752740) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 909834881834975240) (lf 3326247) (lf 3326247))) (node (node (lf 55528894341157) (lf 9298023783451228373008) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328519692063694914) (lf 9298023806540972556346) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946281) (lf 860290894866645042) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277145) (lf 8707754996888236507156) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1106053) (lf 3260777) (lf 7453250307880231714852) (lf 1106053)) (node (lf 8486322024707295297670) (lf 9150566924451595370512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1941701) (lf 1117002671636545600) (lf 1941701) (lf 1941701)) (node (lf 139104933028083) (lf 1062972119552196658) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1286289) (lf 981874339434151964) (lf 7231970444888118886438) (lf 1286289)) (node (lf 837769598262853778) (lf 837765192095219756) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571222) (lf 131956428636244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 1062958376529264710) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642899) (lf 1080966176089964602) (lf 8707854092572713254962) (lf 14429642899)) (node (lf 102816351084699) (lf 900822191732899886) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 1004396185324437524) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 765702099425329160) (lf 17248952545) (lf 17248952545))) (node (node (lf 778267) (lf 136354475565176) (lf 1098993770953326660) (lf 778267)) (node (lf 680003) (lf 136347495596084) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1004396186532397094) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 1098968478964285460) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 8707691955289546227748) (lf 1409359877)) (node (lf 837765199679471754) (lf 6862972507520915324956) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092016033906830) (lf 9298276011418640646208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 134155385372728) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 13423370284) (lf 7453313361573549899818) (lf 7600842263877932630150)) (node (lf 11363464596172608782372) (lf 123157516566572) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16711885001) (lf 1117024664016584816) (lf 16711885001) (lf 16711885001)) (node (lf 141304224522429) (lf 134155385520202) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 118759605141652) (lf 1116998271643877440) (lf 8117450199120411656248) (lf 118759605141652)) (node (lf 68723570860085) (lf 123156979941422) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 1004423673115541524) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 134151827439624) (lf 3260681) (lf 3260681))) (node (node (lf 1826967) (lf 123154966347792) (lf 1098999268914200650) (lf 1826967)) (node (lf 12027664488512300269574) (lf 7084387493895012302902) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110016824881924623630630956) (lf 1062954526560845862) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260741) (lf 7231925398996240449556) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 1098986072224333860) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 1008906382558543900) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 133605361344659) (lf 1117010368754810966) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445145505848) (lf 122608163815484) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161191059) (lf 123158389964846) (lf 8707746001783609655338) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 13422460972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 122606552645640) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 1062968266563772504) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 981897979403911246) (lf 1099008063799394360) (lf 14698373275)) (node (lf 139101174472891) (lf 864793387331960884) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 1004400584444756004) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 990893079265738760) (lf 3408159) (lf 3408159))) (node (node (lf 15101075617) (lf 7084369458605781860368) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 1116992771199762486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 1004413778987139114) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 7305757411287486660628) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5033385995) (lf 123156242235408) (lf 1098999266364063780) (lf 5033385995)) (node (lf 1974447) (lf 1117002669220626460) (lf 1974447) (lf 1974447)) (node (lf 12544200349672429731908) (lf 8043744299713359953998) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8389615675) (lf 107764958167108) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981059645083369476) (lf 878307492667850806) (lf 7969822200036403380274) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 123159932780588) (lf 16711622839) (lf 16711622839)) (node (lf 123709890977949) (lf 120959097602056) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 16376127592) (lf 1958079) (lf 1958079))) (node (node (lf 10805813397) (lf 138549404860500) (lf 8707809062073997606972) (lf 10805813397)) (node (lf 1564847) (lf 113263120072756) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 1004418176631062564) (lf 16040911047) (lf 16040911047)) (node (lf 3457325) (lf 134154512121864) (lf 3457325) (lf 3457325))) (node (node (lf 88255274414894044026257412) (lf 981894679593959440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99740291233317385788735498) (lf 1080973874214862906) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 1004410480989077554) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440987) (lf 1098993767732101140) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 6789203550022498926628) (lf 1597573)) (node (lf 1515685) (lf 85765396987932) (lf 1515685) (lf 1515685)) (node (lf 5302214727) (lf 981890277923520576) (lf 5302214727) (lf 5302214727)) (node (lf 138555110105330) (lf 1004406083345154104) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3154255887) (lf 1080953531236483100) (lf 8707709970787567370278) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 102258474123308) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882133) (lf 1135043453861691476) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672121417788) (lf 134155385487430) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416376981) (lf 109964250579008) (lf 1099008063396741170) (lf 12416376981)) (node (lf 7010609527555859234970) (lf 9297996778346138517550) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 860290892853379092) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 90166933094408) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 1117024662070427760) (lf 1098999268511547460) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 1117010363385823284) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 860290894061338662) (lf 16040943819) (lf 16040943819)) (node (lf 3277117) (lf 7231871355800711905300) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 7453331372673524531236) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 837755296490618908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 123159128375374) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 891817742196850748) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971784712) (lf 15033720876) (lf 8707691958588081111082) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 102260219002924) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 105013293342740) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104127525053) (lf 122609640210514) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107144219) (lf 113263120769102) (lf 8707755016679445807160) (lf 6107144219)) (node (lf 35738221977645) (lf 9150548926545760272430) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892547) (lf 1062954525352886292) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 945853783786012680) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 783705505637187600) (lf 134154512302162) (lf 1318945)) (node (lf 127007486189767) (lf 9297996782744185028662) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314358828) (lf 134155385225254) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3211591) (lf 1098976175545794580) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 10939293740) (lf 909817291662245924) (lf 13355835527)) (node (lf 11745452199) (lf 1008908581581832220) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970752647314) (lf 1117012567778066522) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283609) (lf 134153237921852) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161240211) (lf 1135002774548742190) (lf 1098989371161919530) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 131954818023468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 122607492284424) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 134154914881624) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 123159127375939) (lf 8707746011679214305340) (lf 51131384569877)) (node (lf 138551351550138) (lf 123157785034804) (lf 138551351550138) (lf 138551351550138)) (node (lf 15906676933) (lf 846766896274964516) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 882808885621522440) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 9150404794865009737744) (lf 352291) (lf 352291)) (node (lf 13490503876) (lf 9298140897932261146678) (lf 13490503876) (lf 13490503876)) (node (lf 16175194287) (lf 990885382885965866) (lf 16175194287) (lf 16175194287)) (node (lf 3424597) (lf 8117414150532183326740) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1400971) (lf 1116999919636250640) (lf 6936741474914936373286) (lf 1400971)) (node (lf 1974417) (lf 963856087936303132) (lf 1974417) (lf 1974417)) (node (lf 65426781003847) (lf 8855419053356566134862) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 1062957271447494724) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 123158390030390) (lf 7231970451485188653106) (lf 10537312389)) (node (lf 2039993) (lf 136354475212844) (lf 2039993) (lf 2039993)) (node (lf 16980386013) (lf 129755190755336) (lf 16980386013) (lf 16980386013)) (node (lf 8658067569) (lf 134156257165407) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832378013) (lf 1117010368419266646) (lf 990895279094595644) (lf 14832378013)) (node (lf 96718788228421268288241696) (lf 15034023988) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 990882084351082532) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 134156257165320) (lf 3457327) (lf 3457327))) (node (node (lf 56628540203047) (lf 1135017066924834832) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772377291) (lf 963872580610719802) (lf 15772377291) (lf 15772377291)) (node (lf 1990771) (lf 1004413779524010034) (lf 1990771) (lf 1990771)) (node (lf 3195229) (lf 1098999265290321940) (lf 3195229) (lf 3195229)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 6936723459416915230756) (lf 155653)) (node (lf 12282355879) (lf 123154966675472) (lf 12282355879) (lf 12282355879)) (node (lf 15906463941) (lf 1135030263882940474) (lf 15906463941) (lf 15906463941)) (node (lf 16443662515) (lf 990896933328093234) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 819744752848519196) (lf 801732000116785190) (lf 13624369291)) (node (lf 63225610018867) (lf 1134992876326518812) (lf 63225610018867) (lf 63225610018867)) (node (lf 119311441748167) (lf 123159664312404) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 909835989198389318) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 927843788759089210) (lf 1098981675117281330) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 95663149187118) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 860277698713649172) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 828743699054886920) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939732) (lf 1117012567442522202) (lf 1099008064067829820) (lf 8117414157133615939732)) (node (lf 17248559293) (lf 963883575726948404) (lf 17248559293) (lf 17248559293)) (node (lf 1621361843598311524) (lf 1062939679261188132) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424565) (lf 7231862348601457147924) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3375473) (lf 1098976176619536420) (lf 1204363)) (node (lf 58827831877675) (lf 927827290380140572) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813078204559) (lf 8043744292016778559552) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147495) (lf 1004413779926663224) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956871) (lf 95668450738220) (lf 1099008062591434790) (lf 9731956871)) (node (lf 33538661834773) (lf 131948911951916) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101272279) (lf 1080987070233444438) (lf 15101272279) (lf 15101272279)) (node (lf 139105067245757) (lf 111063493050442) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14564139157) (lf 963877535526600768) (lf 7969840217733447778360) (lf 14564139157)) (node (lf 1548349) (lf 981894681607225390) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1004411578487455764) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 846767993437601800) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 702640710196887568) (lf 1098993771087544390) (lf 1826977)) (node (lf 11953940565910645915652) (lf 1135026961187029044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224444023324234301610) (lf 1004411579695415334) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 6789167512429386874900) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 8707709969688055742500) (lf 11074183301)) (node (lf 1351112876580225060) (lf 981870486713958428) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 63228026216531) (lf 15034024020) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440295481) (lf 1004418178241675324) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570207763) (lf 819750800632234030) (lf 7969840210036866383914) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 109964048203820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 105015977697340) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9335178535360133824700) (lf 134154513014866) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537361547) (lf 15034024099) (lf 972878681561825336) (lf 10537361547)) (node (lf 68723839311901) (lf 837769590141796404) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 134155385077780) (lf 1990851) (lf 1990851)) (node (lf 3227927) (lf 134152364376072) (lf 3227927) (lf 3227927))) (node (node (lf 10805813393) (lf 109960826880016) (lf 134155183390812) (lf 10805813393)) (node (lf 127008023109831) (lf 109963377279030) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 1004406082405629994) (lf 16175177957) (lf 16175177957)) (node (lf 3195211) (lf 7748461254658811691028) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188959098322862084) (lf 864780748316999696) (lf 1098993768805842980) (lf 1188959098322862084)) (node (lf 16040452239) (lf 9298023790048298139676) (lf 16040452239) (lf 16040452239)) (node (lf 51132995625029) (lf 1117024662405972080) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284664) (lf 1004411581708681284) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004465157) (lf 119857706909748) (lf 1098999266766716970) (lf 29139004465157)) (node (lf 66524816023605) (lf 15033073708) (lf 66524816023605) (lf 66524816023605)) (node (lf 1567320846287716436) (lf 122608700391432) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2056431) (lf 1062972122370768988) (lf 2056431) (lf 2056431))) (node (node (lf 10478164998020038606868) (lf 117660831105108) (lf 7748542341442337062972) (lf 10478164998020038606868)) (node (lf 532543) (lf 105558753935412) (lf 532543) (lf 532543)) (node (lf 1099008066820014244) (lf 891817740586237988) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162407) (lf 103361072824328) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 864770298930003984) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 900825491073138746) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 134153237774378) (lf 16040714415) (lf 16040714415)) (node (lf 3539287) (lf 882786897804951572) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 6789167521225479897124) (lf 155655)) (node (lf 15503646887) (lf 1008923973939544080) (lf 15503646887) (lf 15503646887)) (node (lf 1941707) (lf 981894682815184960) (lf 1941707) (lf 1941707)) (node (lf 16846315699) (lf 122607492726834) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286283) (lf 109964250284060) (lf 7969822193439333613606) (lf 1286283)) (node (lf 102816619585683) (lf 1080987066341130268) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 1080983764853276756) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 1004423676470984774) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1499287) (lf 981891933633462330) (lf 1098989371698790450) (lf 1499287)) (node (lf 138001394393267) (lf 819750795330633774) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 1004393986301149204) (lf 1843423) (lf 1843423)) (node (lf 17249018097) (lf 1062930883167813640) (lf 17249018097) (lf 17249018097))) (node (node (lf 778273) (lf 131956429054064) (lf 909834883848290372) (lf 778273)) (node (lf 565315) (lf 1135020364117164084) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 134153237725220) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 8117306064141126238228) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597587) (lf 3539313) (lf 7969822192339821985828) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1080949679992438812) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 999912930287337614) (lf 1080987068757049408) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130803) (lf 1062954527768805432) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 105564055535660) (lf 6936804527508742930474) (lf 11745222791)) (node (lf 31339638464533) (lf 864791188308672556) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930377) (lf 1117015867520909402) (lf 136904298930377) (lf 136904298930377)) (node (lf 141304224719069) (lf 1062972121162809418) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 972878685320429716) (lf 123158390112320) (lf 1098981675519934520) (lf 972878685320429716)) (node (lf 68723839311931) (lf 927837186387722286) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 1004418175557320724) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 882798990016725000) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 1008892088101863440) (lf 1098993771355979850) (lf 1826971)) (node (lf 1026930679425286276) (lf 1117024657037197364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930605) (lf 1004423674323501094) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 765693307493105684) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 8117450188125295378468) (lf 1006706695)) (node (lf 1433647) (lf 1134992876326256668) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 981902379933450326) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259417144) (lf 990895278490615868) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10134659219) (lf 95668451049518) (lf 1098981674580410410) (lf 10134659219)) (node (lf 135802102669491) (lf 1116998268757737516) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 16376127583) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 1004423677678944344) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 138551888470140) (lf 1098999267706241080) (lf 14698111123)) (node (lf 68723570745373) (lf 963870381587218484) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 765702102982148132) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 909828284765110280) (lf 3490077) (lf 3490077))) (node (node (lf 1581217) (lf 1080943082922737680) (lf 1581217) (lf 1581217)) (node (lf 7896134315035445444742) (lf 927841584434233398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 891817740988891178) (lf 1957999) (lf 1957999)) (node (lf 3211601) (lf 8707691946493453205524) (lf 3211601) (lf 3211601)))) (node (node (node (lf 145136608681988) (lf 89619862028304) (lf 1098997067340775460) (lf 145136608681988)) (node (lf 8781505959233624260750) (lf 981894680399265820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076821) (lf 981897974504915022) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410180837560) (lf 1004418178778546244) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10182836931262867980292) (lf 136352529055796) (lf 7231952437086679138354) (lf 10182836931262867980292)) (node (lf 136902151184567) (lf 123159664312364) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567320846287667228) (lf 122609103093768) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2023647) (lf 129755190755432) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 15033983060) (lf 8707773033276978577468) (lf 121506572230805)) (node (lf 1581247) (lf 1080969471201902644) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 909817291058266148) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 1062957271447273480) (lf 3162411) (lf 3162411))) (node (node (lf 10773348927599370608674) (lf 927851484065415184) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12175256455500754599946) (lf 109963645714490) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211053) (lf 846774592856358962) (lf 7584211053) (lf 7584211053)) (node (lf 3293529) (lf 1098987170662236180) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 8117333094534983532580) (lf 1138821)) (node (lf 1368229) (lf 1080987065535823888) (lf 1368229) (lf 1368229)) (node (lf 1941725) (lf 1135017070146060352) (lf 1941725) (lf 1941725)) (node (lf 139104933028069) (lf 134153237839922) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1286277) (lf 981891931620196380) (lf 7305757421183091310630) (lf 1286277)) (node (lf 1089973376620322978) (lf 109962840096812) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061472918) (lf 136354475212884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025499227553884) (lf 1062958370959122502) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159239) (lf 1135009371618508858) (lf 1098999267303587890) (lf 12282159239)) (node (lf 138001260109995) (lf 837765193840148526) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564942040) (lf 860285395295158292) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952513) (lf 828752495148040200) (lf 17248952513) (lf 17248952513))) (node (node (lf 188431) (lf 136354475827320) (lf 8707836088069808390212) (lf 188431)) (node (lf 1614019) (lf 138546787287092) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 860285396503117862) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 6567788569145960087572) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 1098979475154468900) (lf 2483101701)) (node (lf 1053944579064422562) (lf 900815593455075356) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583948817) (lf 113263120121934) (lf 7583948817) (lf 7583948817)) (node (lf 16577880279) (lf 882810542942093372) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 10939433004) (lf 7969822195638356869162) (lf 1187857)) (node (lf 11363464596172608782356) (lf 1116992771199516716) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1117015867454570696) (lf 1135039062526099568) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664527069) (lf 972892981051457618) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 1116999922857476160) (lf 8707746009480191049784) (lf 1269787)) (node (lf 33539064438813) (lf 1080959575597416494) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876131) (lf 105013293416468) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 828760191729549320) (lf 3293449) (lf 3293449))) (node (node (lf 1564815) (lf 1080943082922672144) (lf 1062960569982451786) (lf 1564815)) (node (lf 12027736546106338197510) (lf 900822192269770806) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429734148749317144620) (lf 1062972118746890278) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293509) (lf 7305712375291212873748) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 3473791) (lf 8117459195324550135844) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 7084387479601361141788) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970954113218) (lf 1135024767264325718) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554777) (lf 1062954528037240892) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013723795) (lf 1080959579020197934) (lf 1098986072626987050) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 117661166649388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 105014500835336) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 1062972122102333528) (lf 974943) (lf 974943))) (node (node (lf 8043618171440365453450) (lf 981897981551394894) (lf 7748515319844572790844) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 109963645501492) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 860288694903832612) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 101162049536008) (lf 3440927) (lf 3440927))) (node (node (lf 1335331) (lf 900819990696345616) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 1135007169977679926) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194347) (lf 945860936517435434) (lf 16175194347) (lf 16175194347)) (node (lf 3227987) (lf 7453331363877431509012) (lf 3227987) (lf 3227987)))) (node (node (node (lf 5033517067) (lf 123158389719056) (lf 1062939679261524004) (lf 5033517067)) (node (lf 12953444497) (lf 1135017067730141212) (lf 12953444497) (lf 12953444497)) (node (lf 12544200349672429731860) (lf 1008923978100293710) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8255332411) (lf 107759119622212) (lf 8255332411) (lf 8255332411))) (node (node (lf 83418980840616371454885892) (lf 107214598209590) (lf 828760194950823986) (lf 83418980840616371454885892)) (node (lf 1581241) (lf 1080983764853276716) (lf 1581241) (lf 1581241)) (node (lf 16980353243) (lf 122610311200776) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 16375414879) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914654638229) (lf 981902379597906006) (lf 1098993770416455740) (lf 103914654638229)) (node (lf 1581121) (lf 13422460980) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 972882533879054372) (lf 16040911015) (lf 16040911015)) (node (lf 3506477) (lf 120953259130888) (lf 3506477) (lf 3506477))) (node (node (lf 125355399856260) (lf 123158725263376) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698537163) (lf 1117002671233892410) (lf 14698537163) (lf 14698537163)) (node (lf 16175194349) (lf 891817741525762098) (lf 16175194349) (lf 16175194349)) (node (lf 3473755) (lf 1098997066267033620) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 6936777502612443775012) (lf 1138823)) (node (lf 12349391012) (lf 819740897712635932) (lf 12349391012) (lf 12349391012)) (node (lf 7449731147) (lf 123158187900992) (lf 7449731147) (lf 7449731147)) (node (lf 136355885498596) (lf 882810542673657912) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301739535) (lf 1116982328255512604) (lf 1098981674311974950) (lf 5301739535)) (node (lf 33538930286643) (lf 105557411659820) (lf 33538930286643) (lf 33538930286643)) (node (lf 189124053770326) (lf 1008926177660452950) (lf 189124053770326) (lf 189124053770326)) (node (lf 14020088513050138345532) (lf 1004418179181199434) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14563860629) (lf 927847087293972544) (lf 7231970454783723536440) (lf 14563860629)) (node (lf 9224227824150620029098) (lf 864786791604420654) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909216) (lf 846758100181942292) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3187075) (lf 1062939679260966920) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 1135039058432458864) (lf 1062957271447568452) (lf 1319067)) (node (lf 1613893) (lf 1135024762163740724) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 1004406082137194534) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 747678908983590932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 7748479277853414228004) (lf 4630814725)) (node (lf 33538124898341) (lf 864776894657495068) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033618231379) (lf 1117005970708299854) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 1004411581171810364) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187983) (lf 15033983020) (lf 1098979475557122090) (lf 1187983)) (node (lf 65424633258023) (lf 123157785034796) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398212635) (lf 122606687084582) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131228) (lf 1062964973599031378) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959644179) (lf 113263121031246) (lf 1098987173078155320) (lf 3959644179)) (node (lf 35738221977629) (lf 1080987067549089838) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 1062930883168428052) (lf 1892515) (lf 1892515)) (node (lf 3195157) (lf 972875381952888840) (lf 3195157) (lf 3195157))) (node (node (lf 2214830097) (lf 1008901983706660880) (lf 1099008065544224850) (lf 2214830097)) (node (lf 113812943986823) (lf 900825490804703286) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091627) (lf 860285396771553322) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227975) (lf 6936804515414115024916) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 15033720899) (lf 8707773020082839044132) (lf 11208417415)) (node (lf 11745452175) (lf 9297996768450533867548) (lf 11745452175) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 1135026966287581274) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 134153035833404) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161436819) (lf 102265520603188) (lf 1098993769208496170) (lf 14161436819)) (node (lf 1515577) (lf 136352864600108) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 122607894986760) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 134155385634904) (lf 2105583) (lf 2105583))) (node (node (lf 10478020867438799962132) (lf 123159128334414) (lf 1098986073834946620) (lf 10478020867438799962132)) (node (lf 1135012671898730652) (lf 1116994970222805044) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906676901) (lf 1004406082002976804) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 891816085010481160) (lf 3227941) (lf 3227941))) (node (node (lf 417827) (lf 900822189719633936) (lf 417827) (lf 417827)) (node (lf 118760746303684) (lf 1080987068085960758) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943823) (lf 1004423674591936554) (lf 16040943823) (lf 16040943823)) (node (lf 3539285) (lf 846758100785922068) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1663115) (lf 1134996725959720976) (lf 8707628905994274553894) (lf 1663115)) (node (lf 16174817425) (lf 981870486714220572) (lf 16174817425) (lf 16174817425)) (node (lf 47834326425623) (lf 1080987069696573518) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 1062972120760156228) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771907383428) (lf 1135007172595253302) (lf 7969840214434912895026) (lf 85771907383428)) (node (lf 1531963) (lf 138553498501164) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 129757338238984) (lf 15101304989) (lf 15101304989)) (node (lf 8658067521) (lf 134156258107500) (lf 8658067521) (lf 8658067521))) (node (node (lf 12684861589) (lf 1135024766928781398) (lf 8707854098070271393852) (lf 12684861589)) (node (lf 11806492703664705601568) (lf 131954818023476) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1108016365720617126) (lf 1004423674189283364) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506479) (lf 6272631656766815633428) (lf 3506479) (lf 3506479))) (node (node (lf 10846928735012479320070) (lf 927820693713305616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698504331) (lf 123157785247802) (lf 14698504331) (lf 14698504331)) (node (lf 7718199347) (lf 945860937054306354) (lf 7718199347) (lf 7718199347)) (node (lf 3244381) (lf 1062930883168501780) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 747687705076613156) (lf 286725)) (node (lf 11745419399) (lf 1080943082922999824) (lf 11745419399) (lf 11745419399)) (node (lf 1663173) (lf 927851487286640704) (lf 1663173) (lf 1663173)) (node (lf 16577880275) (lf 1004423675128807474) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 837759151358033948) (lf 1098976176753754150) (lf 13624500363)) (node (lf 32439284424723) (lf 8043744272225569259548) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804250415303) (lf 1080981565829988436) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 1004413780866187334) (lf 16846250203) (lf 16846250203))) (node (node (lf 10256777044238822162438) (lf 927848738104918074) (lf 882803390479368242) (lf 10256777044238822162438)) (node (lf 94905178124557991190806554) (lf 123156979679278) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778331) (lf 738671709124853780) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 846758097832804360) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 1135026963804553306) (lf 7453376426261984362564) (lf 270363)) (node (lf 12953526433) (lf 981897974504865844) (lf 12953526433) (lf 12953526433)) (node (lf 1621361844068098150) (lf 1062954526426628132) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359031) (lf 7453223277486374420500) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3441009) (lf 6936804524210208047140) (lf 1335435)) (node (lf 58827831894059) (lf 85767544471580) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717199) (lf 1008923977160769600) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147479) (lf 1004418177973239864) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 10939170860) (lf 6789203553321033809962) (lf 13892722831)) (node (lf 29140480991253) (lf 136347495333932) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043081) (lf 1117015867252473942) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105067180221) (lf 111057654505546) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14564139169) (lf 981890282822516800) (lf 8117414170323392626744) (lf 14564139169)) (node (lf 35738222026805) (lf 123158725509166) (lf 35738222026805) (lf 35738222026805)) (node (lf 843843) (lf 909832138022010900) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 1062940778772611080) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 7084252365015470014480) (lf 8707854103567829532742) (lf 1269911)) (node (lf 11953940565910645915652) (lf 131956428636212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 1004413778718703654) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 6936741465019331723284) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 1098981674177757220) (lf 13221666949)) (node (lf 11068532865973856059428) (lf 123155771719708) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 50033618214931) (lf 131954818023508) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621024345) (lf 972882535489667132) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5570224147) (lf 837765199141748782) (lf 8117414162626811232298) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 105558753935404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 122608834625599) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 134154512228434) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12550643867) (lf 15034024131) (lf 8707836081472738623544) (lf 12550643867)) (node (lf 33538661785629) (lf 864791188308672564) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990819) (lf 860278799299035172) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 846777889042399240) (lf 3375389) (lf 3375389))) (node (node (lf 12953329821) (lf 79170474770448) (lf 1099008066215313500) (lf 12953329821)) (node (lf 118211393151111) (lf 123158725574710) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517101) (lf 882810541734133802) (lf 16980517101) (lf 16980517101)) (node (lf 3244363) (lf 7969822183543728963604) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188959098322862084) (lf 878307490117713936) (lf 8117540260117842952228) (lf 1188959098322862084)) (node (lf 96218744414351) (lf 927851484870721564) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 1135039060915486832) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854497302812229816) (lf 909834889686761540) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46731190509573) (lf 15033720884) (lf 1062942977796407338) (lf 46731190509573)) (node (lf 1405189058262908980) (lf 131948912214060) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1567303803656110108) (lf 108864469516296) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2056415) (lf 134155183292479) (lf 2056415) (lf 2056415))) (node (node (lf 10478164998020239958036) (lf 119857706909780) (lf 7969903270327254335548) (lf 10478164998020239958036)) (node (lf 516155) (lf 963875879145439284) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 891802892548751396) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 1062952873400696840) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 1008911879311458320) (lf 1351717) (lf 1351717)) (node (lf 58829174300683) (lf 864793388674187322) (lf 58829174300683) (lf 58829174300683)) (node (lf 8855513644349823500462) (lf 134155385258026) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178841) (lf 8707745989688981749780) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286727) (lf 3211625) (lf 6936741473815424745508) (lf 286727)) (node (lf 15503515783) (lf 9150548910053085855760) (lf 15503515783) (lf 15503515783)) (node (lf 15906611397) (lf 123158725656640) (lf 15906611397) (lf 15906611397)) (node (lf 16309182643) (lf 1062954527366152242) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279621) (lf 927831143905607708) (lf 8707691956389057855526) (lf 10537279621)) (node (lf 133603213631667) (lf 1117015863360159772) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 1117012562409111636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 108864469794886) (lf 2072701) (lf 2072701))) (node (node (lf 1761431) (lf 123157785894970) (lf 1098997068280299570) (lf 1761431)) (node (lf 103916399583387) (lf 1008906383766503470) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 860280997248581652) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 134150350864392) (lf 17249018081) (lf 17249018081))) (node (node (lf 221207) (lf 131956428636227) (lf 1098989372906750020) (lf 221207)) (node (lf 581699) (lf 119852807913524) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 134151425220644) (lf 7315742763) (lf 7315742763)) (node (lf 3277113) (lf 738671709728833556) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 8117396144929766834212) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 1116978477548273692) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 1117015865776078912) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130791) (lf 1062972119954849848) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 107215269134380) (lf 7231952432688632627242) (lf 13892706439)) (node (lf 33538661720085) (lf 109963377033260) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272265) (lf 1135030266030424154) (lf 15101272265) (lf 15101272265)) (node (lf 141304224719037) (lf 134153976143946) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118759605059732) (lf 1080969474624847936) (lf 7748515317645549535288) (lf 118759605059732)) (node (lf 33539064504365) (lf 1008919577906233390) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925349) (lf 972882532805312532) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 93465468026888) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 9297861653864642740240) (lf 1098997069890912330) (lf 1237135)) (node (lf 1630279) (lf 1135039055815114804) (lf 1630279) (lf 1630279)) (node (lf 68726792429613) (lf 105014501376038) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195205) (lf 8707628896098669903892) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 882795693897973796) (lf 1543577607)) (node (lf 25841409253391) (lf 900819991501651996) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953375891) (lf 123159665246294) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259286072) (lf 1004423675799896124) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10403094675) (lf 981880387217866798) (lf 8117450191423830261802) (lf 10403094675)) (node (lf 100617327796375) (lf 1135012667535654956) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 122605478772744) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 122610042863704) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 113255335444515) (lf 1062950674377801784) (lf 12550627467)) (node (lf 95509714816837451367415836) (lf 123157516566580) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047258181) (lf 1004396186398179364) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 945857082320945160) (lf 3522845) (lf 3522845))) (node (node (lf 1843361) (lf 1116971880478572560) (lf 1843361) (lf 1843361)) (node (lf 8486430125394151096454) (lf 1008919578443104310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211023) (lf 1004411579963850794) (lf 7584211023) (lf 7584211023)) (node (lf 3244369) (lf 1098979474080727060) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138699) (lf 963859940119330832) (lf 990882084955062308) (lf 1138699)) (node (lf 1581231) (lf 123158725361692) (lf 1581231) (lf 1581231)) (node (lf 48933972254741) (lf 123159127425102) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056315) (lf 1004421477313478724) (lf 2056315) (lf 2056315))) (node (node (lf 10182981046450943836164) (lf 138549404860468) (lf 7305739413381651562546) (lf 10182981046450943836164)) (node (lf 1515703) (lf 1080981565829988396) (lf 1515703) (lf 1515703)) (node (lf 15101305051) (lf 122609640030216) (lf 15101305051) (lf 15101305051)) (node (lf 2023615) (lf 129749620686943) (lf 2023615) (lf 2023615))) (node (node (lf 12684861595) (lf 131952334995540) (lf 8117513251714218213436) (lf 12684861595)) (node (lf 1564859) (lf 1116998268757737524) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1004413778584485924) (lf 7047274535) (lf 7047274535)) (node (lf 3375405) (lf 134153572483080) (lf 3375405) (lf 3375405))) (node (node (lf 10773348923200854310916) (lf 109960827142160) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328513094792527882) (lf 963880283903017018) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211049) (lf 1004406082942500914) (lf 7584211049) (lf 7584211049)) (node (lf 3359067) (lf 909808495569223700) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 765702103586127908) (lf 1204357)) (node (lf 12416508069) (lf 1117015862554853392) (lf 12416508069) (lf 12416508069)) (node (lf 129757137682628) (lf 927847081992372288) (lf 129757137682628) (lf 129757137682628)) (node (lf 1135043461982863588) (lf 134155385323570) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85771571773572) (lf 123156242333724) (lf 8117414160427787976742) (lf 85771571773572)) (node (lf 1089971177395601554) (lf 123156979630124) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 138553498501204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227553852) (lf 1062972120894373958) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14429642887) (lf 1135014320964337722) (lf 1062947375842918450) (lf 14429642887)) (node (lf 138001260109979) (lf 8043618181331607306286) (lf 138001260109979) (lf 138001260109979)) (node (lf 1013431976714764448) (lf 1004400583371014164) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248821441) (lf 846766893925957640) (lf 17248821441) (lf 17248821441))) (node (node (lf 516111) (lf 138553498820732) (lf 1098997069488259140) (lf 516111)) (node (lf 1630403) (lf 981902372551442484) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 1004400584578973734) (lf 15906726091) (lf 15906726091)) (node (lf 3473723) (lf 6789149498030877360148) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 7231970443788607258660) (lf 4630585349)) (node (lf 1053937981793255562) (lf 783712102706954268) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 22549495886) (lf 963883583377424462) (lf 22549495886) (lf 22549495886)) (node (lf 16577880247) (lf 882808887433527356) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973577) (lf 119857706909740) (lf 8117396148228301717546) (lf 1140973577)) (node (lf 11363464596172608667668) (lf 864793387331960876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1794139) (lf 1135043460572610680) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 1004421478253002834) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1946378251) (lf 1135012670153392192) (lf 1098986073566511160) (lf 1946378251)) (node (lf 68723570860077) (lf 1116988373153251374) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925351) (lf 81370840555540) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 846774590507466760) (lf 3326217) (lf 3326217))) (node (node (lf 1826959) (lf 6862972500923845558288) (lf 1098997070427783250) (lf 1826959)) (node (lf 12027736550504384708614) (lf 837769591886659638) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314407980) (lf 134153237741606) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342661) (lf 801722104512135188) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 891802893152731172) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 900822190524940316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 123159933681754) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554745) (lf 1062952873400983612) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161207443) (lf 1116988376039227438) (lf 8117459198623085019178) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 119860189937708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 122606686879752) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 134154914824255) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 123159127375907) (lf 8117450201319434911804) (lf 1286173)) (node (lf 139101174472861) (lf 927843783054671924) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778560549) (lf 1004403882979688484) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 1062950674377408520) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 7896026197850478526480) (lf 303139) (lf 303139)) (node (lf 118760746303684) (lf 8043744286519220420662) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194343) (lf 972882534281707562) (lf 16175194343) (lf 16175194343)) (node (lf 3277139) (lf 7748479269057321205780) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1171595) (lf 1080953530431176720) (lf 134151425294372) (lf 1171595)) (node (lf 1581201) (lf 927827290783072284) (lf 1581201) (lf 1581201)) (node (lf 12544182333624451366932) (lf 8855401038958056620110) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8255266875) (lf 122608700686404) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182981059645553156100) (lf 981884785264377910) (lf 8707691962986127622194) (lf 10182981059645553156100)) (node (lf 16711688377) (lf 1117012562409111596) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 12818645000) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 16376389736) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682645) (lf 123159664943190) (lf 8707836083671761879100) (lf 121506840682645)) (node (lf 11806208975238779568160) (lf 117661166649396) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 1004421475165995044) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 134155183292424) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 1080973871396290576) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 1135017069743407162) (lf 15772278987) (lf 15772278987)) (node (lf 17248952557) (lf 1004411580500721714) (lf 17248952557) (lf 17248952557)) (node (lf 3490139) (lf 990873288862040084) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 7231925407792333471780) (lf 1204359)) (node (lf 1400875) (lf 837755296490553372) (lf 1400875) (lf 1400875)) (node (lf 5302214671) (lf 1080969471202066496) (lf 5302214671) (lf 5302214671)) (node (lf 138554908754148) (lf 1004410481391730744) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3154239499) (lf 1116999920441557020) (lf 1098986072358551590) (lf 3154239499)) (node (lf 31339638579237) (lf 13422198828) (lf 31339638579237) (lf 31339638579237)) (node (lf 189124053770324) (lf 8855419057754612645974) (lf 189124053770324) (lf 189124053770324)) (node (lf 14020102025498287898684) (lf 972888583004946506) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14564139159) (lf 927848738507571264) (lf 7305757431078695960632) (lf 14564139159)) (node (lf 9224227824150620029082) (lf 927851486078681134) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 1004406080929234964) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 134151424737288) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 1135043456478969976) (lf 134153572778052) (lf 1319063)) (node (lf 1459221260487139394) (lf 123159932780596) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846250187) (lf 882810541465698342) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 8707610881700160389140) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1220741) (lf 3375485) (lf 7969840206738331500580) (lf 1220741)) (node (lf 59926403964965) (lf 109961632186396) (lf 59926403964965) (lf 59926403964965)) (node (lf 63227757764691) (lf 1135020369217814606) (lf 63227757764691) (lf 63227757764691)) (node (lf 9150697582724241866934) (lf 909832140706365500) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319057) (lf 136352529055788) (lf 7231970447087142141994) (lf 1319057)) (node (lf 65424633159703) (lf 1080966172666970156) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072694859) (lf 105014769737770) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131196) (lf 1062964968028889170) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959644171) (lf 13423370324) (lf 7969903268128231079992) (lf 3959644171)) (node (lf 68723839311925) (lf 1117015864568119342) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 1062972117538930708) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 990889780730806280) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 819734300642934800) (lf 1098999269853724760) (lf 4362346525)) (node (lf 127008023060679) (lf 864791189650931766) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177963) (lf 1004403883382341674) (lf 16175177963) (lf 16175177963)) (node (lf 3293511) (lf 7231952420594004721684) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 734172510832263184) (lf 1098989370759266340) (lf 13355901063)) (node (lf 16040452267) (lf 900825489059872796) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076883) (lf 131956429357168) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905641107641) (lf 134155385405500) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7748434236364146507923) (lf 105564055535668) (lf 972870984980430890) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 138551887888428) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 105015977410568) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 120953259155548) (lf 2105567) (lf 2105567))) (node (node (lf 10478164982626875818004) (lf 1117005970372755534) (lf 7748524327043827548220) (lf 10478164982626875818004)) (node (lf 1135012671898730652) (lf 1135009369000722484) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443547845) (lf 882810541331480612) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 945859281344233480) (lf 3260709) (lf 3260709))) (node (node (lf 1351843) (lf 1008908580776525840) (lf 1351843) (lf 1351843)) (node (lf 14497161414) (lf 1117015865104990262) (lf 14497161414) (lf 14497161414)) (node (lf 16040943791) (lf 105014769811498) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 8707709960891962720276) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11476787339) (lf 89620667007004) (lf 1098971778707177510) (lf 11476787339)) (node (lf 131954281660560) (lf 123155771981852) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151174) (lf 1117015866715603022) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599003) (lf 134153573490756) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 864793393975787578) (lf 8117414167024857743410) (lf 1237015)) (node (lf 33539064487979) (lf 1117024657037197356) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 16376127496) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 738671705165299720) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832345237) (lf 123159933378650) (lf 1098999267974676540) (lf 14832345237)) (node (lf 11806492703664705568800) (lf 136352864600116) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642341) (lf 105014367158308) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 6567779561946705330196) (lf 3522863) (lf 3522863))) (node (node (lf 10847144912193109418018) (lf 1008919575892967440) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129207314800843) (lf 8043744288718243676218) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 1004418177570586674) (lf 16577896691) (lf 16577896691)) (node (lf 3277149) (lf 134150351552532) (lf 3277149) (lf 3277149)))))))
set_option maxRecDepth 524288 in
private def p35861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115e1cd845687a30e5c1e844978a22125a24ac5110929124e288849285af0dc416b429b83ca0a6a14ac1e505290a660f282988477078c11d43d3872e0f4a1e7c397079d0f2e1cb83ca879b0e5c1e6445b8736116a247c511091d1246288849087170db41c545198a1a1462975c5d923c9136628784d889ab143c26a44d38a1e134a26bc50f09ad145e28685168a2b143428a451b8a1a146a969c39725a54b4617992d0a59f12a496752a587364a92948c1e3252148ce0f292328f870dc43e147538ea6066a974c4af17514b9e0b581b8a5cb00ec1d25271a4e20e92971c0c5257d4b8629c8618a5bf1e343f1c8050fc51e2e41b878aa5bb01640dc52db8d162e8a96cc0c3257d4b5e12e807f046d4b562de85c30a9109ae37a826b03714b4e030857b07a502a605680a9005d0e961c683a4a5a30dc4319810d05ad11661cd8458a59f043c95e474f8f561d3a966c1410cf210f426152cb839604a2824c68106393e267c490491f0a119c82652c98936309a963c5110a1a12d2962c5d70baa1522169c371021a0b4a41ac83710694b0e7fd919b08d246e2960c6db0dc61af295fc38d007603cc93883a488b3183c22c52bd8a2218e41df8494a5773e848508469213d4ae66a28ec908d23a0a95bcfe122ea11a48ae445981ba116295ac4df1959130609d843d09814ace01f85baa563143425781cf0e12146218fc36f063d4abe0ce81a702514ab60d281b302514aae57b92a98386069c0c252a781a6116a952c50f0a2211522bcc5790aea1bd2144c1dd05112bde0e1812895e32bc421e8af6a5470e6c0698458a5431a0418f4f89a0c23e242328f8ca0c311c42349060a46f1c1c91b529f8e160e2a94ec39b08b14a6e2b680530b0a4a660349297902a1cd64018734a317462c20d918ea52b026c12c432186de0c82949c36f0d020c82948c5a3010e08e2947c6f90d3107d60ef856103e94a362a785848bbf178c2ef854887430e341d0451d8e261472945c54f07494a2637186d90cd54a1e37d8698a50b043c249528386de18043028322a50306740d3812aa4ff0dbc3008605063949f60ed8075045549de0ef9276874f154c1d347b590061ed293dc19d034e04c293cd20b01e51d064018740a4ef01040fa52758ab21adc30c52738d72186a938c7b70e871e743a1526f83921b9c36c84fd0a3549b67bb84671ee549ae074816084231ba4372821104d949a61b6871703a60e2a933c7170a35499638586c2a4c717441b5809b04ad498637e837aa4bf0e342a983a2a4bb491438286f4a4b70e5c289851107a5495e38b9256a4b301d4114478190761e0292bc50d03a61472099d0530aaa4682097c12f033e04ca92ac0dd08b90b161b482c4a4a700dc1d1925180ca493e39887aea49b00dc1d1524b872e016c05883d2852300bc8f5829105ad49263cf8777909e1dda3a4c8430e91491e0878130a48b19f433d8548a487166c2f352418cfe13e4361523f82761312217c513016210ba91ec03f019a00ba91dc10d039a0bac09852398cf20504181468986de1a2491bc5d50de948d6287836f0d161bd2919c60f01ba0a5a918c5ff0a9218bc30e522f8aa207c2916c1ef2457019c914c75b0e6320f4398522781a2489601f817d01f919b602980688cd319b436d8668a4471c1c35e5221903a1d727e3cfc72291487e8fd85b0a43b16342da521b81a200ba90cc1cd0259485e04b816902e606e2908c3a30b7248363d8881d905e2072879c5f10b053f1e9088561205a157c898803d0a9607bc9068561205a157c898803d03ae15648a3854b0a6a14cc297823f048642d48928239061243cc0f882a71f8e00fc0be809723d248560e58130a42708fc0f7520d8ac240b42af9131007a0e342a583a30ac240b42ac9147241a157c898803d0a961ca63da87290ec207ba908c7610e521ed42b0902d0abe44c401e838d0a960e8a3e1c63d02320b5a38ec7c30e3a1d640f747238f621c8c40e920f8be216d2906c23f00f642d2905c75f0e7f208c39f52098cfe13522ddc07b012d16de286851c8a4316ec29085b6a40f048408d81b8a40716342dc51fb8a46160a8fcc07b04b608da066c0cf019a06e23b2d2030ec910be2f2842ea02b144c2f28432a027090480a46c7a026090481d46c58d8a1b6436351df83ca477a004c009000647ea3b5c513085d1cb6396876a8ed31da43dfc8030f7d1db68fc876ca40b20ec3e147b98e3a1ee2901c83b1019480641d876ca3ff1eec3e24007800e000c2c782288faf043c0dc47258e4a1f5a8fec0090002203e2b683b48e431c8440747bb8e421eea8fdc58d07dd1f563e3882f0fa90eb61ca83aca3f320ec40c4767907a1d9a8fbc0d101f947d61c08358a3e720ec3b251f183be07d28f7c0d301f947b60898117005d47ae08a8111005d47a60858109005d479e33f814909a9479628783f5085d065e0cb81910ce60c1434d8791109e20fa1bec36506f9188606882968c371884298861aa3c7478c19d83271579478e5f4832f159147861978be6a3bf03443028296a3bb070c0868130a3b71b8436f816d02ee06e28ecc465228507be0eb81eea3ab078429c828f0425474e8e991d5208e0a7c88251d3a3a60a741549024a3af1b8436c8147063d475689691d3a06a0a8c87c51d1a25217c489551cf8dc21b7c8e6c05900ba06e28e5c03f01f9) (ReplayFast.packedGroup 6 0x2dbc5cd8b9303820df43d3879d267e2e8c338843d09ba45bc261884f24aa04d418f8b5c954f2dbc1a18aa69497203c27e8ba8901f292c9948b6f17524ac440781d10a361c245d883450e262eb437b81bf24a609c45538b090b5a4d2c525932916de06fc5d492b1101e074428d870917624c3c3cf87770db24cac339867116ba2e8c97d815317160c84051821f26c94ac640792b126662ea2985c5a30ed54ac6525932916de06fc5d8834527222ea2407c80f26162ea49588b7ea60319fc980530b901e13ec5d449cf8e0e4cd2407cbb1139e4c2c5d4880f175a4b6e3899338901f4c2c525932916de06fc98787a70e9a1e7421a8b8b24a60d140df880f02c64d7409d934525b62d72985cba914964ca45b781bf261e1e8441186fd068a4c2a9cfc71324cd4e761de842ca737171c2fc5399895e495a9cbc10d02594e56297853f0c394e4e2ae91f0a7234c3c37e87a110464c2a9c7c1c303094e361dc83d6a7171b0c9c4c6e50bf14e1e9488416a70b13ec28d538385ea0e2a9c0c4150a354dfe1759268a6fb0df49bdc16326f31d343d35377a6620e929bac10f092d4d5e09c9356a6e7050c0a2802ea6af0ce49ab5345826a04ec9a253718c064a8a9b7c14725254db62af861ca6d71b6c37186c2a6d318d437a53678c121bd29b2c5d304ad4d8e02291f0a6c31c843ad535f8b4208ea9aec1390656058a987c345261d4d6e375826ca6b304e49abc67306094d56389851aa6a7166411a53518abe0eb23ebc5110fad4d3e389930ca69b1bf49a5c37d0d364d2641187a0a63703ec98d534784420c129a2c4d717454d0e2529246a6574cac974cba9039213f428b92e916fd13fe38484fea68319fc99fc14926014cf604989cea6574cac5d4933b8e1213ec99cc1cf0a354cde390881aa66b171c91653338e1213ec97e53318ec61eda997c1af02514cb68f582d8a6570d8c994cba924ae12bc5bf53278d161362992c62b020a120a991c10d05ad4c8634d931f8e9e212a98ec1410cf20c1298dc0f9005d203e1f183f5101e2e8a98cc1a1035e04aa98bc10d05b14c560468232a6270fd42695311a5de0df2987c6fd06f913fe0e484ff0a354c360e484fd0a354c2e26d84ef174619c434c53098292135a983c57b07a14c1609d84e1260719c4262530187ea135a97fd2210b714bf60e8851aa4c30fd42174825904a1ddc3c8926104ad065e339869b032e20fc3bb8256a5f70fd497cc1530d16135a97bc3b908624bd63758494a5e706fc978c70306f94bbe39c87a6a5db0df412592cd8ee61e9294ac0e102554a2e05392ea905b1ea44165267839e12bc2db526183220c1292cc13b0ce210f4261525389c62e4a926c5d304b11c9639287b2a47f19c42615237835e04c2917c5d9086148b62ec85f8a42f0ee424a480f8ce2203a908c0dd0c1e0a628fcc01310b3007c07e43a38a9a0e8a135c37304d5215e01f921685230dc41484855871a4842429c38d24a5214601a922c8983141c260484f8a0e4b32421c0372515210633e9236907b0dac94a483b8a1a499a41bc36524c10e9e1c683a6905f0e34926482b8b224962407c507247d20161c7880e9007075c91747f783c647e21bfc36506fd095e1b582568457076c115422d83b608b2114c1db04510fce1c883f287630e3c1d843b7871e0eda163c369058d080e0ec820283ff07640ff420183b208020fec1d903f909661b5825884a70dac12943ef87220fba161c36905850b061b482c086030d9c180425586d609520f8c1d703e107b60eb81ec83e7075c0f9428b83ba0a2a1bdc36506f50de61b2837886ef0d941bb47ab871a0e8a1cfc38d073d11261c9844887670e3c1d943b5871e0ed2262c50709891ea63d587a88eff1eac3bf419b900a066a3a6c8050e991e7640287f68e73201439c40118f3a00423b1c79d0ec51cde3ce87368e4f200c3934801900620023f6c8030fd920a641588288ef720ac3bd477390561dca3edc8370fb51e1641b87848fc320dc3f04823908621023f8c8430fe11e4e42187928ee3210c3b84757909e1d5a395c84f0e551fbe42787ee8fbf213c3ef4791909e1e423c3c84f0f0d1ffe41187fe8fd7208c3f5479b90461e6a3c7c8230f1d1ff641787fc8f9f20bc3e747c7905e1f1a3f4c83d0fd11f3641e87cc8eab20ec3aa471b90761c6a3e9c83b0fa51b5e42a86d6909b216436b480b90a21b5a404c8570dad201e42986d68eaf213436b452b901214aa3aac8070a551d46405852a83371d5c0cd47458eaa066a395c7510335041e3a2810680231cac00847278e4e004238fc71f00211c6e38d8010860f0d9c183430386ce0c0a182c3670609130e28384c288ff142423f44818a121202241c50909050fb61c883ec87e30e441f843eb87220faa225c39308954b5e0f192d6a0930dbc82452098a1e482228ec50d0a394a7e1b6929ea50b144494252a186de4a82953c39b254d49f62c8927c842302b410852558c1e495291cc3672471479e27c91e684db0dcc13644338a2610ca119c1e3046508de0f18236846b078c11a44d18a1e1342200c399080118860f28620885b144c216442b8a2610aa218c51308610b561b882d485b30dc416c42db86e20b6a22ac39b08a90c8e1b78322863b0dbc18e431b86de0c6a109c1e1042508e60f1823885270794149429783ca0a5a22ec39b08b9)) (q (ReplayFast.packedGroup 6 0x190430e861b0c061ad46fe84651c09522e9bb81f0a91311a495f548786de0dc41b99485852a0a4c29c9483803e084aa40c36f06e239fca048df0a8ff0dbc1b88df528123a62a3ed45103dd51ee3908582a8f31d8c0f75477a89e15b467354758dd20dbc379837106e651d429b85a504260074119547586de0dcc11f823519b151cea2e87aaa8e300dca33546f8eb21d843ad87b90e6a1c84a36c80500ce51ae21a8582a8d300d42b6805306e60db43db87af0e6e1c840338583016a17a413f546780a65142a32c36f06da200c15382a31a7636bc72a5463806a014c3978068a8c30dbc1b9945f8b46021c11d545d8f6e1cdc034545b8fc62022a2cc58f0ea9515e2c883eea8ab1c6c3ac81f0a8a708640945451a45201a2a27c37106e651362bd80610425512e01c82ad2839512629b801d0425511e0be86c0a40715540f99221240551162da88210ec607b2a21d37902c151062b683b0a87f01d42c883f0a87b17ec225543b83060d7aa1cc18306de0db4a1bc6b906bd50d63018616a86700e4079543186de0dc406e860f053516ce40e85b2a85f06c40d18128a85b0dbc1b9941e9b2b0dbc1b993529a8f158c93b4cd59b2a33546a381b10346086c09454098c0a0a526dbc55d24ed366e1b7836d06b136566db8cd51a8e342e02281f499ab50246ca8cd50546366c1538d0b28570dbca14c36d1b5f05f41ac4d9f8d6e186a66acdaf0aa233546cf803d1006509e3b087b50f5550960bf91caa8371ad430d4db3a5be0b1a6d1c6030d6a187a66accd5082636cca0d8daf0de61b840d1803510061d8439a806900a6368c1ea85b70bf217c45d35423947a28ec1968a4ca8430dbc1b6835aa83f01ec119541d81e6482c401541b9b6e50662af941780860eb2a0ac1e70439501e01c9406a827482c0f854118ada4a32a07c5f9281b0dcc1b6827ea81717f40658448a8130dbc1b882950c0a36daa03d27903e1501635b835aa807180c9535401867e20da9ffc3670ce61d5a9fec7a910994fee62f8c3b086a27d29fcca3f17020ce45aa53f7807a1ca41cf445188a2125a9b3c60d26cd4fd6339869aa7e71c4c97e53f1834e13629f7c10f02554fb6034922903e14fae028803700d2493c1d053e982a61a2c26a53e58e1e4f929c2c70927094bbe977837ea7cf04e433983029077074c41d53e5839214620e8c1d10b6d0b1e3158105058d4d661a6822126b14f8e3c58794a7c31e4c40553df8aae0e925d1c339174548f603d81e324794f7627084df192d4f6e8e4864922a54f562d6869ea787046424b53bd8c4e193a9d9c0db01ae06e290dc67109ba4a1a509c36f028e06e24f0c1470641264e4fc8c65086a30f2476c14907f6135a43dc20504d90c1e18393db09fe4ef404993d92682140457d8c6127862654656887b0d020d540a392a10d86499436e8c2f08620ee46539255101e325419d843d22e617c48b8487b89fe4ef404993db142e4f649a08cad060e300c0a0887b064a0d5c9d98c2f101e179421781c125e24a443cf826d0f2208149d18bde90f713fc60193bd01262bec9ed830727b24f0c43d85e5085e4a44137826d185e0864102832917be474416f88ec90f713fc9de809327b24d046568c0302822bec9ed8a1727ba4eca183d3db09fe4ef404993d926822bec0d080ab015e02c459f85d110f6264c4ca8cad13c24f546018357253e088433c814105d20c1c5ef8283101d27860d48501243521ee0d480990a0221e443d8a1327be278490dc35524364a829efc2210cf2050412b87790f260c149eec32f11d94f6e27f93bd19654c2e11b85dd26154f0e9e184ff277a024c9ecccb3142e10d463f53d78bca02c421853d5985e300c656832902824eca90dc1a1030a025490d5321820a4c829e9c32904424c729e8d3a123a54f3e13f93cd838e0d5c17a929ea7970c141be93c98f261e829e1d3c527864dbc9e3c07b27814f16206842ea7874ef427f809304fe1704209808d038e0d5c94f82370432086c4078afb167e300c1978221219242fc807907b0aa200f42b78b5d96ba1eaa9e0c599046d4ef613d93bca493492412b536f86aa4dba9dfc5010d854d0627a9340a77b13fc13c82730e0e285c6178afb167e070404d89cf18fe171c28085f90dd61b94361832506aa300c407822126ca1de43bb87930f3e0df41bb86c905ba0b7c1808bdf05024c8a9ddc1472541276e16f89daa773181430e4307a4c62ea418353b7824a0872935c13b09be49aa9dac1a925ae0c829d9cc0315f62cfc99ec67926794ec6082862b03361e3416253a5a74a053414953af8ab218629d6c05104054e9691993a505294eae2989276a753168411c53a78ce21a6a9d2c60d09a94e8e1419238a7430344149539190461de29aec10f0929065e1108196a68b0e6c1cc84d2a67b08849318ba906094cae1109262a653181493a53218c560b12974c3fd02a2135a958c3f524a549be0a681b8a4a71b6436e84d7176306a43b54bada63e058a5d4c7930ef12e8e09c86732642058a5cdc03f012d2e4e0879216971704ec2614b7f8352135a5b7c7210a552d762c28aa78e421eba407d2e9101d292e37486c291db23b4525880f1752072427f851b17621c5c55348ed975a203c476933c961312bc28b48ed9496203c99588ed086a2ea45bf8b8b039213fc937851b0a2e2ec437b87170942) (q (ReplayFast.packedGroup 6 0x3ba5d9c6b7074e361a5a3cd7908d2118468281251ae92aae6b58aab168e0dbc1b68bb31a0a11c47304bb386de0db40be835e95572d1c6a8871d05760dbc1b8836d1ab250b46a582ff17662eec1a18aaa968f35447478d59053a1c7415d836f06e20db45a2cb45168e0ca454c4e8f9d1e35e66b8836f06da3a4c6bc818306b13a4e2388e679a0a00fc7334e8f88ca363435c8d789d0b0dbc1b6835e9cf314bc71d4e6782fa47ba70ec0d3284937d66b88d7902fe47ba6b5cd510e3a0aec6b585531b0e36346ca8d4b06de0db46fa82ff1d3137d61b78371176d35ae6a88d6b1a0a37d41b7836d053a36bc6ac4df58e3a0aec1b88b4a9ad73544061803b054249c4079472d8e5a1eda111c2231bea387239dc71b0e751f5620a840d1af235ac03a85910972112c3ea83f09cc350ec6bc4e1d86de0dc414a86051b1937d61b783711b9b0a4c14a80170a6247c2111c1e7292a088c67d8ef29aff163c2da4d65874a48342da47258e4a112267dc36f06e25022675c58f0b720ce493e4ce386de0dcc11a4cd986e20dbc9d0422386de0dc49d0822299ab0144034422386de0dc411194091a812c5638e880583ee0872112c03d26ee200a111c805007a0e3438e856f286207641b7837106e60a4c14a80250bf614fc302823b1bca3b14234937703de0e943d687550446089458a48058502520238ec80519f61c7401e80351cf2338a38ecd6519b2335438e94871c1d1c7620988050e3a15440f38cd51c3a200c3ac87610eb61ee439a87b50e4233ac402871d0aa23354a27946d1afe398267dc8050e3a15446e68cfb1bbf00d40f787590ec21d6c3dc87350e4251b267dcd65100a1c742a881e719aa37d467d8ddf0f821d8c0f684131c3937d638e8d65100a15440f787610f6a1eac671841319f5373666c8cd5289e37d26b2cdcd28c233644028cd5080e359411f94871b7935962d38d651ccd373666c8cd5289e37346fad4871be939ce91085b49b9b3364402871d0aa233548fe880d0f72373499b858d290e37e26e6c71d0ada169c4028cd5047e51d4a248dd119a3014c6684cd9900a1c742a88e731b9a3a140f7875b0e4247f466c840708263a3c67d4e8599b2101c2098dcd1ce6201438e855119aa513c7498e85284f17c42c691ff8b6a51e441051fd8ada43ca6e6c71d100a336473c8cd5289239cc2a8944f0de61b841b9836d0826101c2fc827f016a3a3c11f8dcd0ada014c2f88eed80ce3a9694b85829d1f1c744028cd5289e3a4ca318eab0ada014c20d87b9076939e64028cd50826101ca3a8cfa9ccf201438e855119aa513c73381ef0ec21cd43da8d7f0cda3982733ce73100a1c742a881ef1ce6201438e85510ec21ed4675c7ab19c5339e324858499b339cc66c8ce719c61c7466a944f1cc215b4402855100a651bc0f74ce799b239cc402871d0aa207bc402871d0aa2509a66cce731cce3354a2488050e3a1544a2787ab0f5a481473c8ce719b208fc67d840d19d601d42c8841b07dd39e63db876319aa512473988050e3a15440f3944f28d2200c6e68e1d047e5192733ccd52892201438e855103ce513c7308dc7047e39e42068e1d1cce200c03a8591083652943ac4e73900a00f401a8ce3082635926efccd50e3a201401a9477007a0004a2784131cc210346688e669acb201401a803d0e3a3354a278ce319ce33ec203800919d533de1ef83ac99a3106c1da471d99aa513c74786f3036a1b840d1871d1dda104c20a840d0a3610cc75283db083630ea38ec80519aa1c7411f91fc8e3b33dc8ff871d1ce635fc3db87631aca201238eccd123fe3354a278e8f19ee201401a84071d4a106ca558ddf00ea08fc1f7871d100947fe40281e7292a15542098eeca3fb51246ef4d7f900a00d43d54d65806a07ba668c58f0b1a377ca308ea4900b529c4024009883600248ff91fc900b33440008cd5289e35fc6b294931abe2014a54540f8de61b84a074cd1a93e3354a279449294e35fc6b28d5f1a9633440298804a95b15b42c154aba892335299bc54d0ada17c42c193370b6952a6a248d4aa94f085466a54a5a40a0fba402c407082635ac6c3858d083601d440294a3a3fe0fbaa50c0130759527e66a949f042a35faa4fc54f19aa513c3d587af0e421edc39b87ad0f7208546b28cd128db014c2b6946ca93b180c94e52038d26480aa4dd42703e1524e01e9492a93314fc11d5251806e49441d254978f7e1d42a2ec03728b951261b7837106e608d4a248232a92b52542a8854f1abd525673985571afd524e01b8cd0a923156435a8616a91f00e49f6547f80a64fb271dc53f0c313876a438e3b1abe37c4151829f1cfe38d470e86b71c8538ee71d8d8d1c76521c6a8947f1aaa523c68282a51ab2508635b9420a91f513c6b28cd100a600dc6bf856d03621bbc09284951aea390c35a8d7908d60e943d687b9076e11e49b88d70a8ff0dbc1b6829d1b1a3a66a028d589c7751fc15182a7053e3a642ac948f284238ea721c2fb0c3538ee01e944f1ca238ec70c8d1b024a391c66f9469074a118430f86031c85523e01e944f0d6e1ad47288e3b1c32346c72581251c8e11ac1d2946919bd3a6601e944f1d3233fc0299472a91b1adc30f547fa90e513c70a947f1c12523c01e948d03dd523e1b7836d1b2a36f411e94051bd552362ac87610eb61ed439083a52822) (ReplayFast.packedGroup 6 0x1a2032cef726963bc42d38de11d520e442d58ccb0de21b7c28685050a26394c7678cf91b0634e495680c500660b7432f92c707aa17e4748847d08f6106c0298e0d0f921f1439b87bb00ca0ed405a80b9016e14a49ec80110ca201cc41a87449c1b394c7678d83255a197c9638de11d520f54748841b1de216341f584b908223b826c1c55f19f23bc40238125075a38ac25983d527723a447068d832903155401a829f28fd394e2af85ab036614440d28513093211e474892d31b6233e4095813100a2011ca3c925b003e03f472980351b07342c6c14e539de201a4398875b1a16360c2aa81ef048605f472954798a720bec30e4ef1a6ee3bc420a8ee11de2378475484b928ee11942098e76a8ef14342878c8aa8eb0e041b1546f809247c26f0c5130a1e101c03e84011cee103477885530a7e14bca328de10b1e33e401b925f0f622074a37868f0b7208fc93b8d82a8df187c77b54698a1a325aa32c50f0a26021c2d18400a8c70344a2ac6050531513e0d99449834a04aaa1dc6b90a0550e600e8096a86f158493b543186120d6aa09c5110a1e3abaa02c30906b14f8668586bca787181430f536581464d922d5c5ab0de21b7c2fc85c7082a3b8428685110a1e327465484dd1909492605185d324914df623493779dee4d2e7628ebaa60f19e49f093a28b5714342888aed24f21434288851318ea329421a8c4f141a024c67c8c851512137c770841508223bc473b83db0b564b4c6d892bf80a2214a93cc50d0a22143c64e520f8e060de277cc7b70e6e19b2779c5110a1e3af2762c60325493af606984569d5f0e6c92a4eab8aba4d8a74cc68b02a60c82749c6fd0ce24d2a6b2c5531ac93a3e03093069ccf1c343354e6185de0b6272acaa70b0539469d9929c9c7f015c1004e2d8f260c0a711c53f0471383e3a080ee9c131c343318e058dd617e26fcc38106b5379633f84d09bab15440f74dbd8a9a47f49b081ee9b37049c08f81b89aa316349074d418ade01441004d3b8ada014c1da4d358b1a0fba668c56d19a134c634086be9a5715b42c24d27821e1242690c63d2785343e01e81f28517032c151828b1a1e07ca263c603098e4a9a68dc03d27bd34562ab803d03e12ede38083a386f62aac3274225874608945db8d209a1f1e043ac4bb7844637c406187d5054e00e41b7836d06b2055c0769495282508961d187d504460892586d30f15631cac3cf48558cbe49ca112c36f06da089442a8d1508e238146a88e1490ab08945588b0d10aa34c4a1c8d4090ab11942358d411a5634bc3018b150aae00f432f861b24ea1a3c69d823f10a92c362ab803d054e030c0f887610e82366c0ab80ec960b06fc9be4ab1a85a0dbc1b68d0f08e237646a88de4844b50b41128d0f285a38b46de4225844a2ac470a4225956208945828557007a388a112cb051a6a155c1124b05854e3502558c557007a0dbc1b68d1b15620e943db87631bc608fc1ad86b71a752ac603a871d06e6375469382a701862ac45828557007a0e340ec81f928a92ac61b7837106e62edc58682211561349e1b7836d280a383a68dce3f0aae00f46fc8d27054e030c7048eab047e346a704c557007a0dbc1b686b71c1138fe6ea840d1a76383c716c557007a0a9c711c1f1018649e2704c35f02ae37f6a0980f48b03032c2c04de38aae00f40f74dd5847e37462ab93f69aa3060ca1b4d1ba6ee07ca2c0c5fd08950e8e3ea82230b0238d468d8d511caa00f42ab8deb054e07c43b087b5071a0e8c7284d8d8d6a35c62ac861e9aa3346c01e85571bd6030c15381f10eb21d843da8cdf1b2a37041c6871d03b2014438d80751c7e0e94238840b1c9508ee037823a9a0b030c0764ce386de0db454d8a9d0656286a2c0c7d5044616046718b45847a2d12671c2231be20a8c1b7942d1a0a371a5a2d42d1b8d16061b78581168a34541518b5905fe35425a2c36f06da0abc5ac8b6506522a822c0cb451a2a38542348dfd0c0611c470282af0aae00f40f8875d0eb620743908ce3047a160434786b51c1e352e2c785b88b031c7430d861f0c8215647048e0f0ade17c42c04ce3a85a36f25a2c71d06de0dc41b682a31a963544234847108de338c15d8b4499c736342ab803d06de0db46b88ce3048616340f9875d103a16e454d8da3865a2a726c6cd951bca37546ec8d878ab2368a671cef91c5a3af47688de30c06197c6ac8ce29ae335c4a308ce31d5e3a7c711852f0a7e35e632f861c9ae337642058dd09ab314bc30e4d558cbe186a6a8d42d1a1d352e151836f047a341617f8a9a95571ea441c47d5844635446af8aab1aaa1f546ac8d791a0a00ec730846908de35c46c68d750c06197c30e861b0a9614bc2ac868f19c6361c6a5824110ab163c42a4e619ab20a940618d5f292a4afa6fac6410b0935e61118d5f15561f546ac8d551aa20dc41b68d79024a35d46fa8e6105060c9c5df4e619abe04946ba8df51ab20dbc1b68be706762aea6fac03f08c211ac6fa4d7986de1f546ac82231aa2357c5558d55285a352c17f8b551ad704941f04bb38e02193c41c87a906fd2d1e380837e8fab088c6a88d5f155635546b58d71019617f45a3836f06da50b41ad83591a9605f40c18d0517661f546c34bb38dd21b842d38bb30d7935ae7338d8d176700ec0618b4706de0db41ad83591766055c5ddc7b70e86)))) (q (q (ReplayFast.packedGroup 6 0x394c6c1851f29362f6c665839ea98f1ec4a62c81d0b61526e28f92e29b0715b42b78de11d8a360c3c784611ca5360e2b6856f1d8a1e3c22f84111b05484e6fb92d31b2d0b9ea5d82e68f1f14442898da925a63a22173d2130ade15b46cc8ce92936147c37386df17b60a141cf80d123be00fc01a82b901fa07c40be817f0ebe1e3c17386410c3607fc36154bb81c24ab2a4dd2ad03661bb416b856f0ada147c2b380e110b20e7c674803503e21d643b092010e6a522c6d2949b0a1a144c034806d009602d4109827327f5526e2b7856d0ace038442c839f19d200d4a458da50a4601a4005804b0426093412d8dcf045208fca43948d88260f6aa45d25b009601a2674c5110a2633a49698cd6a8b308646d24e218a22144c96992251b39366628885131c424b4c6cc545183fe0194909c56f24254fb67798da8a42715b46f04ee1806a5142754d1f30e5d332e01e948a8e8b01442c2876504010e7e28885131dc107fe1428bdb00ca3bcc3a28d73081a104c20a8d6f1ac635f42a78465073e1eb48f987d31996354ca3191df24260b246a4856f03fe1b9c0d693c71d520c82994c07b046d07fe8ef82c91a920ae40ff5213850a477c30294630dce06cc0d686ed05b234341908df58b321fda686c55929191d1614280651a1a1d1420a8df51c520a7c1548e07244e393a6fac413082a39c401e8ef31d7215440928ecd08c20e943d691f31d5210546c186e7035a393c1518e0728c6477c19082b90592166403d823703fe36b23a2cd0d00ca15441428413081a484c6fa8e771cd600f423283a50f5a1edc3d791f30ec61c849948e251d521d1472082a303de37ec11e91df1ba60ae42cc807b03fe08da994ce770aa20a7c15485851bf639043209328a42701942a88ef30dbe1bb4736803d0f561eb48f98e91242619ac713829f055237fc9948e44a42701947548ef30dce06b472282a31bfe518c8ef832105720b242cc807b1b5208dc2b781ff849a07fa754c6b702fa51d2748cef3024a389c14f82a91bfe489c7224df58972104c286850f1bea0f8462b4df5882614342878df518ad34fe69f829f055237ba6fac28517b61444289812507b64b4c10e4d3f9c360a8c6f44d0d80ca15442c08d0d00ca104c2a88da119ca344e01a805127d934361428ef31a1a344c68bc4131cd9344e289851125a6343420684131cd6399420a8e7109720f6c7544d0d80ca15442c0c03d29350a165ed80651a120a1469f8d450b0201946928bdb1a120a1469f85510826348c01e87ab0f5e1c846fa4581881a34a42098d230aa200f43d587ad0fa610546998d0d0c06181469685811a2d34362ac861c850b3514a2c806517b634242a881d71a4a3a44297855f1a460e3401e87ab0f5a1edc8f987550ec6484c6898dd50486347c3fb8d0d03e201ec11c8237049a0c2468b828503fd484e2a89212a973143c289807d080151662c6858f1a5251946894e91a972169c5ed8d0900ca1bc436f850d0a1e3a4469184111a66101c69484b90bf24b1e2f88caa9d23075c2a88d25072600f43d587ad0eaa17ec3d78721251a190430e4bdb808207d46a2885997b610546858efd17b6086c37886df0bf210440bf80410dda199474888590a5a49da748c6df0dda19945ed841100ca3a441f085f118c9216696383db10b2496a553c82f154e43ca9f0c3d5075932c60ed854d28b12f6e37386df1b6e52ec9f094bb1b6e2f6c10d81b30dda085416c804503ea4d8c29894c3008a32c2a61cefd1dd61a4c72f54c182fa0d8a5edd4bb008a36dc0fa8eeb0dda011410d81b317b64d8c298821505b232c2a5fc05128bb51744174cb18dce06b40be836306c209dc5cd85bb004a30ae14b832297b71b7c376804503ea086c3328bdb1de63b2425c8e5f00ca1bc436f8efd1d6651946f385f9048217c45804bdb834a086c36f838b008a07d42878cb1185638cc0d986ed0a1e0b8c5ed82151cc152f675684b91d8152eea1b8d448b0312e42328580a9733b1469654b789c2322aa5acaa7251952ce2a687238e461eaaa43c5110a2615bc2b69486a96310f4637485180a22142a57c27f043209b2a55c5590d6e4f0aa54c025002a03f2a53c41b08f552962a690f2a93f1d6c39090f2a92b055c28154938c924f62a43ce9725a636d2a39c1810a1a143ca1d537d80a251729bbc72123f94d2e2b191f09def15bc2c14ef18b3208e2394c7290f553b862b7856d1ad335249698d689d9f0f540954ebb80a251ca692c5110a2615bc2b68d0d25a63492754c50f0a26106c61c4e919dba19247194e8b883631b273bc5110a2615bc2b68da725a63a1a729c5110a2615bc2b68e2b9b424b4c7324e0d8a22144c6d592d31d15378628885131b764b4c74d4d838a22144c2b7856d1b5a4b4c7464d39875e0f7a687c2fb0cd533e6259861a999712e42c0480781a20a623a2ce410546369c7128dfb0592477a328c5571a1d16ae3258835100d11f62868511189d11ee02b85710769111e288850f08ae4a9400f853924b501ce3f0874480cb01cca3b847b26ee16ac2238cf91de2019473b85531bc23aa42c683910a22144c01b882f0f5a48141f7841b1d224b4c6d881d900a21c6a23dc0731bc23aa4286851307ca31ba039cef100ca39dc2a98de11d5216342d5937d1a723bcc75d843d19f200dc41787ad0f6e481439b83f10016) (ReplayFast.packedGroup 6 0x31ac6368d3b088a1f043dd801107d214aa5e6c21701c20f9c03981b30a221bb42878513073610ec92a82db254a115c956853f004a0b742008da7083631ac5e6862b020a36cc24043e780e606cc0d2849907ce33a46d092950a22144c1428ef3080e36a46d38479083630da674c073009a153c6928ce9050a4fb423c8461074a1eb43dc83b700a6335a674c3e700e6144410b8ce91b5211e46204d498a22143c06280c31b523abc6cb4d25807600f45ed8d4899d33b146dd43e787ce01cc1d7849907ad0f9e1f38da700e6143428984131b6a5324643c5f1083631f23dfc5f1190d0f9e03983af0932101c1eb421780e61efc10b83e719d20abc1568d251d8a11bc23884691d6e3ae472288551c4d349676280390aa239b46728e3908ce4a6c738864124e533a61f38217007215443df807319d251fc6724ce99d8a00e42a884690e8351fc67743e7842e00e43df80e100e60134288850f0a264ae41cd925508ae4a9470b80c1004a17ec29f82a708023acc681855103ae0e3c02981f10eb21ee438d875507ce34ea10bc2170e82364210bcce91d8a35cc10b8da899d31efc2348d631b42085e10b94ba998f15846bc47bf80e633a420887bf198e119c6b98cef0aa200d402980690e5e1cdc3dc88171a7647f420d8ec1080a3a72663cd7d0aa2331c39b881723fa149a3dfc3950a22143c28992551d8a115c95280250a7e10046c88d031c2e3acc2a88035054e106c0f88d3b0f7e1d8267bc46d08ce3ada674c7411d8a08546d48467082236b2663ccf50f1f00cc336474181c236ec10b92ac8a4f104c77240738a4e369403982150891149e039844917b633a4223878f072637842b08527198e004c024925b0e8214e442187af0e4233dc30e4cc780e611245ed8de10ac2149c223878f072633a40198cc70e82210c3db87af0e6e1c8467b861d0a72522a67bc04d0c824a32663c0e1197b06cc0d28ecf0759149e223878f0a4e11a4706874100924f82553c50d1929112628885131ad101ce039828508923bcc3c74449889237822b5c3550d8111261c980730ad61434288850f0a262a9c3a08413080e1044a64844925a6369c6d68b6f8972322a224c50f1d2e112474384b90be23232553c0730ad633a42a8804d0a22144c42181ff0f5e1c8455392d321e63a5a553c551009a43cc6da47418a22144c715473d82fa47da2b5c55119d2013428885130ad64b4c6f0873d1cca07fc5538e968e7b0a14779878f0a2614442a8856b25a60e4c0eb804d073a104c20384491d2e3a1c25c858d24f243cc21f8b6e8ad737841428ef30f1e00fc674804d0ad636840ff8aa71b6915ae6d2855f08220eb46d683d508be3832039c5110a26149470680730ad61e3c23484671bc211249698da107aa157c2b6d4a1079915ae7628de088933a342088e6480e701cc2b5856c80e7031406184490f1e183c039456d99d200d4a0e456b8a4a383415782ad054e37846cc80730c0a197c2b59275043236d42b68da519d200d46ea823f1b2601ec1848239053214dc00f925a8adb1544026949e8ad7144428994ca8a531544156944b001a523a293c4630e811496070844b834a06cc24c812a8893144428780c1018a11743c7439f8d6e172a173c17d173501362b7856d19d20b9c2b6856f0ace1124039804d1b4a496c009844b054e37840fa839e8897159c2b7856d009a369492d801f089201cc1738bdb050a0e7c1518e20809b15bc2b6844900e6112c6cc804d1b061264173851f0a22144c9698217073e0a9c151828528a2378471e948702fa149c2928e528a4f00fc2af8cf68a4b00d41d287b727ee1cdc11f806d1b9e02d4959444b85ce0a7c15094328893013424c81b3034a04c42b6856f1bc21124173860508960abca1b839e889715bc2b6844928b215bc2b694130f1e031402680331b06149c29485670a22144c969925b29163674025801f0e5e1cdc38d82990f6e0c244218d931ca601d42038e76889315b42b7851f17b60a14a28839f01a2521c01a8de123be0b246d284490ec207bc1218e208893159c39a948a809b15b42b7804d1bc101ce2888513242501362b6856f1c1a331c0928d250e7a394c01b8cbd0ad6147c29285051d8a1e3c23480c5074a1eb43db87d30e861cdc224844b01de04ec0368069037a013c02680730905331e2b6856f05ce06cc28886ed0a2636646f094bb17b60a141cf829f198e4b4c16c91df1b2d1cf6173856d0ade159c971873d1b3237842af8cc7055a51bc1cf4cc785ce15b45ed8285073e0a7c1548df7244e38f239ed49b0ace4b8c173856d0ade378432f855f0c3a18146fb82a725b20e7a173c56d0ade159c39e8e0d198e394c9718da504320b9a971c5110a260f541e552d9842e3692663c56d0ade533c66384690e831d046f04cc7a99e15b42b7851f0a22144c66392d325b2365ca0992e30f1d331ea67803b0a3e0b9c2b6856f074a1edc3b18da503e2085c1cf4cbd8a22144c66392d31979533e2b6856f0e7a3834173949b824a0a12a19cbdb073d1cf62b6856f1bc215b42b7873d0e833b143c7473da936360c173856d0ade159c6748741073e2f6c10b80c500663694079948b0e621cf23a0c56f0ada33a42af8d830932147c2b3803503e21d843a0873500d2522c0069433050a53360238cf6a99738f49698d9ca9931bc436f85f8a937)) (q (ReplayFast.packedGroup 6 0x49e60c18416a4df13d435e525b82a60c8a92cd24f00d949562b78d410eca160a913c05f09120f42909c30b05311d2e3c2874aa3fb1b9436e84fb0d79479e37c864e956b004ca1c4aad955a2ad416f8acca1e70c2423e4ef982de025a767c4a526b93b060198f18955b0b841728aac9d2f009404b4e91840a379a745c2e522592b0e745833f064e2b0a745cab706662b3a743c2cb1cef035414b4e659caa1eaa730c083046d394e2aa9444851717f41454e519d8a394271ec50927610a462a282909b4f18d46d34e2b855a523a712c6fb27a91cf601c873c873f15641cf4e218a9e4b92706c54d23f935462a68d509bfb137c92c44c189be13026ddc5571b7533a608a8ce89bef0d049794dd5806a37526f3c10d1cc1114631a84509bc30ce49f348ed89ee23b26e7c1bf261d372e27a93009b7b073c9a1484389ee4cfa415c38d1085076e0ed882a90b3038442c4db18a1e479a1f3c3e71b6136ee01e87aa9b6b07940f18db386b60d8c0a383229b5b153c4174dab88de0e926d4c045030203f26d3c5470a8a47b401783c10929369606680fc9b430fe4055842c9b3b18a41624d97829213526c9c1c90a2d360e1568f1e9ad3017c1e64d498b361002692c4f708b533f637986eb0a22045c24a8ced80b606e2674c20b05b108062b7820099af442c1538fec990f44641538ffe98f74d9c14c4c77820a18ac16f828309024b7c9904c4183c20e5c2bd92448fa7142465347c185060ad23dfc5dd0a911d5627783f52562146c0ce81a109ae1b943b5472583a61c5c28c447d80f608e2222c6dd0dca1af2221c50f24dd0fa60e3838a859347a4094400f9d6651946f34009801e3b1400480730822101c37886df0a22144c20985f905923ae47518ee50be2106c23c8c7685931bc436f85f90a1a144c16494bd07d2321c74e43e98a2211e422f87be85930b2437886df0bf2143428792c71d810b26288850f08f2117c6414009801e10442038ec5001201cc28785131d423b3475b84b90826532476a85f1083631ea007c00900e60e3c026800f0a9e0fa45ed828503fe3bcc16484431aee3b5475b8e0303ae00f42fe84450eaa1f02222c58b0b1a52e4750444385920fa41428ef3001201cc00783af07ba2f6c039838f088a354c6b9844308f217f406584610e4911162a7803d0f561eb43db87af0fa61cdc3909411088a19b46778cdb08f2502a222c49b08f9110e6698d7308c2210a164c073075e002400783e917b60a140ff8ef307ce477c16483dd0dda1b7c335854f088a35dc76a803d0886497a222c50d088a192463044458de21b7c2fc85111c4e38bc23c85f118a10fa60708009289d003e0078ec51cd9003e0078073001239bc23c82170a22310403983af07ad003e0048e6f00e60a147798e6d08f201cc1d7850d0a220f746274009801e11140048e7d07d207fa4a7c6050c31238e01c8dfc87d3003c47184451ac600e47628e6d018a085c0048e7d0aa201cc2068e6b19ca3b141f48e6c8e8305f49594009801e238c2228d6300e6253c14281251c3e1d040048e6b28ca52e46e5858b047e4cda3a0c55123fa205c3b18dbd100608fc121829f1b9638e43a08df2929f003c47184451ac6154403991fd102e1d8c1f380390e7a086470f44458de21b7c2868445042e253c2d385f90be2324a4a7c4451d8a085c039850f0a26104420384131dca3ab4a5e8e8a888b01cc762850d0a1e144c0ff84450822101c7728ead297a106c63c4445850a04944a788e3088931ae259861c888b153403983e723fa203440b87b90ec634ec20d854d080e35bc712803503de07c411f8243053e374c72084451bf5253e76280730a1e144c67784130822101ca648cfd19ea33b42f8841b097231ea471c21507cd1d06184946289d73be41d240f58fbe20c2007c0730a9e3b141f3800f01ea085c01d83a50f6e1d8c27582151ae61cf615681f089d7003c1f38ec50432389a07ac54f17b60a147798d73007a3a443a0400f80e6003c4a780f5050a07fc0928d8b1c5e238c14f82a91c26489c72c40f5929e003c01d80730a9e085c1d287af0e421ecc3ff87b70ec61d0c3d687d3009a16142c186410bd21cf4206855901ea2f341db86050c321a3c35a84eb055e3be4670473d80e6153c01d8217074a3be467e44eb9ade35f439e84b909d52f362ac92750d6e14fc2e540f5881a031407a81f11ade10546be873d097250f493a48e38a9e07fc6c5803d03e21d8439a88e2929f003c039854f17b6085c01d83a50f6e1cdc6db88e38cda33f2007c00f04320f9a39ecd7d02b635721dbc3b71aa60abc6f743b7854e0a946ae400f87ce0854039800f076d1116184807b04b608ca1dbc3b70a9e0e94221d3770f5d003e039821708ca0a1401f83b7001e110c2228e29053e0aa4703873d1c9d111601f947302fe47dc69f4443807e355c6be947302fe357407e829d01a2354a1dbc037007a334a007c54f071e013428784450f821ee42218755001e0edc21e88e288871444287843f08862e5a3e0c7ad0f5511162a7858b0b1a52e46b781f128e233b21f3c3e71b5611141428bdb276d11160398217088a36842a78d25074a1edc39b866d19ad1eee1848360888b2f346d48d49042e01cc287851319ae00cc2038da708360fa4636854d097236d42078dac87d3014c1c7804d0a22143c289841b129e) (q (ReplayFast.packedGroup 6 0x14cc9b1821ca623070498880ba9c77156471d85caaa4f0e641ca85410a66172c20b51e1aa4e10aa5acc60308a92aee8f08b5915420c9c55d4b5986760ca45ac51e1958e47845b25591a376467aac7c4fd1b255636ac58a9f158a0cfc56f558bab162d841a18b80ab170cec1a48c14916322c4459802eab1314b429b85caab0f0904821558588ae3e22a95c1e502120434a95552787a2016c3b54da39536368c55453cb837a0d3494d4e2d8b2a172a0c4c189030e38b20c5c7a30f3e1e2c3c89527058903de19482210e06174407b8257031606449e540f78ef21ddc3c9879f060a061c978400980120192078c1cf09621c3c2db400581ee0014078558385f21872ac0c09310ad55fe1cb957eaadb318c607834514dd36ae0198daaaaa3155cab6550f8b4e5542a19c6ff2a1d200e01a8802a61f19fca1944518c7a4c3a089c11308a123b634388eca7770d549dd4ceb848233aa627cc4f18c155fe2b98548989f313c62252b5a56a2a3a3fec7fd0f6116062ab8580a37746ec2348ffeaacb55947c950b9a06208fc85c50b38b1a163c859557da1a208fc827522b8aa2014c915554d890a037aa9ad5352a9955ee03a9456aaf3118c23691b8aaef11947b95575a3d24b2aab9c4110d7952260629488a66319449988dbaaae31044361556f88d2238aab6c5530a9e41d2ab5c5510aaa155c8ce448d891a1362ab4d13708d2450aab3cf0f1ede11a47b9556588d24192627c49b189d558e2a88850a6eb4dd425a554986565522a9bc1bf2a6d5586028922aaabf1554915c035245607c2aaec4232485434e82890d3047a456aaadd1e902614966417803724b1037630780dcaab300e478455578aaa07c2aaac03500d9554e4068e0caaa3154c099554daa9a298a857cf29047e3c52814d0af047e40a2aa7c32b1221295e52b8a5f158a0cd45f2554d97d20cd4564554b8952491a52bca5706820cac55c4a5794460ca452b554982722c12aa3c129025e043c25a5545a766115aaa1c22126c95506381837ea9f7189ca7d47298aae1ca2a9fc629058554f60f0953b83be0872414c8290be554d6a9a8a5b065228aaa9cc7030be554de38185f3105a4bc2a9ac34106562af2a6cd04929b24a82a99c62708fd0f661cb839507b154c6338813b09c2130a888c6e502964444191552f894a16daa96d32113a954ae14b854523d138b67168d9caa533674a93c18f0605549655591e693d727ac1a589c284074844690405780ae080a716ce2d0f114af695e8548aa470cc41998a64aa431d0c40b551fa9ba53f430e550d8df20704172940128a32aac9de52dda8a2479a5e1cb7105c22f0a5c9cfbd21d60a9c81349e98de61bc4a8692dd0425276e2548b9281bb037422d49d389e21af24dfc9bf13a627a24dfc9db05ca0b8c4df49db93b6203a4d7c9af067e0d144d249af935e0cf44e8551d878e018a4ebc62713ad546e1de8062aa331a4c1a755178666295aa1ec6e50dd650f29bbc3452535444637986f101aa4dda7fbcff720de0a9c888437b8e020deaa8ac57307a5544e3028296aa23029c216550f8e0230b2052c0a500c5543602e94ecaa17137c61455098ae60f2aa7ec52d29f9541e15290f899d333a41485487a91e521a52ec327067a0cfc52e5505a6420a0c5f44bcb85ca2f2aa81c70318c954066058c1309363022a7fc0d1239553f629785e6a9f718a45ec4b4d8c4e2d32745c33f1d154de60df833d29c24de40ae54ed8de61b9437886dd29d953e603c8077037153de0218096a9eb03641858292a9e7167411b54f187b60f8425483d2a9df020c0dc535d89524d72a76c5790425534631394d0a9d7078c0f2892724b623fa8fec5c723f926261cd93e9131153a62ce82348e9704e407487c10e960572a73c0410b75539619e926aa42b04341779214a9c70344a1254e1837e0cf41bd54df889a1842a6ec5390a7e179a50fca1f14360cac54d4a1f867a0c9c50f54db8c32474a730c31d1cc20c7aa6cc14f046d05862718160a9af164c2e554d583c2079416a54d38b3a4ca2a68d3ff0ce60ce4a67c83f0d31532e2848dfd0ce21fc63f8880a8f7f17843df54bd945a0d1458054bb8c261af2a50c34b1441527e1038062a9370bec36e86eb096619aaa47c39b072e123aa45c1e50736183c2a448bd917622f42a45487a3da1252a3fc6030c3951c619686730d3151be05981b8a8cb13d426b545981d211d2a28c6cd251d1cc624a8731091d512e03f8236a88b4a7426c543d89b2069c24b531f8ce204ec0b0c699263e05823a9c7930ea550e641a882327c150ce27c9308a83b0c2411a53078a0e4c1aa08c43b092d502e0e99384a7ef041424053ed8d7620ea983c369260d4f9e1768664990f321c83b4f419e823c7a9f0c6970d9a193a398c11308b50b6e0d382da8e3f1cc438f53d589ae13440a6929ca0b34a9c9424cd799ae41629d8d2d307b54dde06c81b8a6871a4c8a642c98a6a14cc164533f82a6052c22d530f82320b62980c8350c954b96568843513611ca601e87288b6716cc3ae4007903220849008763000e07ba71fc5711c7d484e06c9212a5bf06fc1a28836a5b31fc43d04f439e1a0a9c7a1529b82762eb49d34f21854e3c827a0cf0f054e3d120b3cf411e1505960b2818702cd4a5601c81ee9e830a9c7a049d393a60b844e1528d83060d8a77cc0791df1) (ReplayFast.packedGroup 6 0x276c375842aabab053401755d3869a2b82ae8c7bf085610c41ff81af2b5e15229f8c6e508464fc424955cf8352109426c448f8922123c0d786eb086114760e7851cab9b1c24ae455cb8776178421855c9839e16daae3c42b085a1bacae2c1af092d569e37186d90cc92dfe215842d0dca2dfa5d8c4d109a61b945d8532782a64c9aaa9c507191551062848c84a87b10ac3b58485078a06a495e84d8a82350f421552bd8d061a1c2a44efb8bb21daa77ac0a708613ba602383ac9db703c46504ec78dd6108c24b4db98be236e2758c7bd0f9f1f3c21b4e818082025a72ec5970a9138c62fa86f483a31c240e845158e1214526dcc50b07d610dc3e687c49b1f142c2848c750fa617646a1c70d0bf134063dc955290271fac4094c9f8be239d23e8c58f25fd11de2858476889b128492b43ed82fe2e6a0bacd011dea327c71881751a8600cc1f68e81089a1f4439b876300d201446dc8413042a3bec6c7854d0e79369e03b8ccd80fa1daa64fcc9f19990fae28585070b1a0faa666c44d1de9327e64f82191b71327e3e8873702ea350c680803319a90fe62858509288105d677a83ed1d0205d475883f90f961136285844d1df611de2f88436889b0fb42098e8087f3142c283920507d616342098efa82eb0fb474084031dd20fb47408047072a142c284817507fa0fec1fa83f912b231bc63a91ed08ee3b6c22f8ec7089a30ec639c39507524af223bc5090a1631d409281232a9630ea1fcc50b0a12145c25784a5186d05d60ba851702ea142c283850907f2129463943f9ab4e3bec77a85f102ea141c28484a52b82327a0bad5a71df63ba41f68e81008e0e540708ccd0a16141c282818d0d96142464e8c7912fe322c1fc91ed1b4e126477a85f1195617642fc86db0e0e1c546578c2909c61a4c1be8a8b1cba1e8c0b581750fb606e423b84252821369e0238edb08be3b1c06992a70a62369c1d655c38e261452ae0c7132459569e1f684051d010fb6ae18d8f1a02142c2838dbb2b521eb490295c11dea002c2f883ed2b4e3bea21cc50b0871569e2068eb0887336ecad38438ab53142cad455c39a023bd46d6937d042a36e2ae0c55728b901c69008071045604f438d55bf8bfa0a22adec6490b1156ee2c683f0ab7310d45c455b78c2618543df55b586e218cc37a55b180c256c228bc1cf0a2d56ce3188664a39b473410955b18af60f3aad7c63909294ea618893a8ab5b4d9c14a46078c16181c37a55ab8c6a1bd43058496ab5336ec21b95a78f9e1ec2ad2c6010bfe1bd2a28c1c10e0251441bf4163837a0d340b155a38ac2187aad0c6810645567e33884dd0d2956760e0834306f94936051924cab3714442878513170a2e1c21e8b828e931d243d08376ab3318bc3168548ab2f166423e52d58e1a4b5431686130cc956561799316ab2718c4a9dc3b9242e06bc218552d89420ee41ef52e584fe2aae05885e51555482e38286bc9fcf0ee49eb4fa98dd208940bf817d0d85114e318849480db0d14582406b88a61362000c06d000201aa624c5770de92dce2ad83ac8ac7158c1d64b578e1e12c428c414581f603e41b980a90372051498d4af183c209b2566cb7d138a2b0621a8b72955710bc948826c938314b41d649bf80b60f32458c2ef23b921ae0e0837c90af137421e91b8858b13f441d958f095e024c16289e32b1e12bc5558b57058a10d460342c583924d3c04a808d2b1e12c4257850d012609fc42b886b1f522d5c5558acd116212945788c4913820bbc21a89bf058927060e4934f012a0234ac7850d012609fc42b886b158126fe194833b13810b1637f89bf06f21e8c3c589f113aa27144ee8627020a0a0c1624fa9823e2b02624c50d269e025404680932b1e12c4257827f10ae072427e8147030a0c945ab8af1159a2aac1b984a50372097421a930d0dfe1b6c36c8e91064626fc14083790f461e2ca9689f096af21ac9a7809304fe563c25784a5011a02540e4850d0162179421793d71d1e09b40f1929123d2284a578d58f095e024c4f6886b0a1a4d3c04a808d0126563c13f885703922b045668aab03924d3c04a808d2b1e12bc286809304fe215c45884a5093213f416e8af1064a0ca419d8185028e2d5a578c1c10dfe4bc43d18835277a30da560cac1025121ae555934f2b1e12bc049827f073210bc4354ae9821a04a2435c93d086a21aa566d58f096212bc4a5958f011a0254566811f15812b3655588b10a1a4d3c04a808d0126563c25884af04fe215c25289f91826070456692f10f4e1e745748c5318920dcc0e4850d0372284c0b7814902862fd462d84572a76213c21e915508e23f5a574c0b113252b3619d880e95574d3cac784b1095e2aac6324ac1aa7a47a2555d34f0126563c25784a5093213fc6088c5113ee2df4a868c6691673f9c11f8fa881db00e40f8920b01d922c6286934f012a0234049958f096212bc13f885706e6129424c84fd03924b944588185028e05240a18457116654ec5608aab136a2b2c5778abf154a0704380862705ca0c9c1d14aab81261bfc54f8ac5157226c456a82e5064e07049de8aab06ed2b06574880f159a2bc456083271fae45bc2389154aa77023404a84fd03920eb429785350a3608e401786dd040e09b2458c16f0372042408588b0a5cb02c49728ada90af0dcc07c811d024a215c130953b0152))))) (q (q (q (ReplayFast.packedGroup 6 0x1b64958884309b61ab45448ca91762329438a806d184d109e09683ff02ea196c95886ad0c350e8e3aa812d87fe122c384847705ba0e8c320837b0db605d430b8427025a12bc247442782ea157c1ff848b08ee0dec21383e1091d109e16e84268917141c1ff8c570a0e142464e86db13b511de1d1864106f60ffc0ba86d50a0e0634365850908ee327462b83b92a76126432787311072185c3d4837f0e1630a223bc3a307fe1c243208494884f1b6c096c4a5021e073c82c812c87470ffc21386db0a0e0e8c07889db18b5109e2838509193a1c3c65043a387fe1b740ba8507195a196cac98c5686f70ffc0ba860508ee109c38787090e2e0dec24c84a50db61b54283818d0d9614246518c25194212341d185090a0e1f4c612437b87fe109c38b87090e1e11dc0ba86050db61b44283818d0d9614242458ca3184a328428b84db091a0dec3e9c2dd05c64c8c5eb448d8a0e14241928345065a2a1c8eb8bfe86f71a649a4837a89170ffc0ba86030db64a12213c4770a0e0ffc36d86dd02ea180c2848c9d084e0ee462b447782ea180c1ff86dd0db20fd421595cf0ed5109eae2843087ff05d42138477189a0ffc301848b1976571a245c477084e141c645817507fe180c69e8c4d08ee109c245810f1d8d122e2ff86050a0a5694246923506e21c74a308cbf19822ff45e882ff0576331442a8cc287ff313423b84271b72122c1ff896b0fa61efc1fa943c8fa711dc21381751a7a36e42ac922d1926136c3688193031a13dc27a8a7f192e1f4c1a68ae487ff313423b842702ea0ffc2af938d18890ffe6268db9091611dc213850512d60ffa245c39b07320e5ca0843ff8f7e576cae892bd0a920ffc3b581b509161bd26dcc477084e554a69ec477084e141c6458c4d08ee109c1fa8b7f19770ee46224c4d88ee109ca204c0185da0fa223bc477084e141c2848755190511de25285b7033e068497b84270a0e1d54621442788ee1d5423b842724ce123e2838509189911de23b8641084e05d42838509193a123c65d8c011512332430b855f0ab20fd420b4cc98c02180c6cb4c018a1232a428284e3199230042ec95a50d0e185a600c5090a0e32743688193031a329465492fb18020ce43e94cbb882a109c284848f1952141c64e86d1032606349168ca51763136c1fa84f715121f4c1928339180225de0a9932708b236e23e9cbad250d123e2838509084e32740ba84f50a0e142464e867f07ea4f543018bb088ef109c0ba86d10a0e14140c9818d0d96142423b8c9d12f225dc3e9848f15122e640748d3d064a0584654867f2b6e184c30a86b91cae4f549b883ff1976384272bc67f2b6e184c30a86b924124f540d583ff1c2348c437a4ded83261b2c16e93789a7b11dc2848427091e2a245cc80e90fa605d469e8d1d1bda53fc9684ded8a0e142464e8bd923be37b41418c011c17054c6dcc68b063d363e17c84f89a7b0d2c19e8ca9184e184c30a958309f307341c544c990961ea41be448f88ee109c284850502ea141c64e897912ee1f4c0e184f9195205245cc848f1a7a363c30f84c9067e309c17c83e89b1f1424302860125a20c7c5ec8c0106660a0c6f64d3d884e11dc284850502ea141c64e897912ee1f4c0e184f9091e32a419284c90c3e18042848477084e141c4218c9c899305d4284855f0ab234f46c78ca509923afc2348e7a891f070c2838509193a05243e981750a0a180c22c929d0c3e4b4406b852f0ab2363c652848f0d160c8c50980b1289513e60a4867f2b6e18549878db109f20ffc9b89231030a1bd435b9277080e3ea269ec1750a12157c2ac8d8f194a132473d8d3d1cae4dc40c08ebf08ca3b8a264c5090b5a2bb2247c50918022e645ec82950506382c2f88e1088ef1d5421385070a123b6a213c50702ea11dc21384c918ae0ee40d084a9091e500c9f747318abe12a41eb46878ab217e2264c477034254ba245c6e30916573a213c477036a14140ba84272b4a06bc0d483f50eaa372c215839707720f1424a84ab0c621bd42498687099236e420b8559128a152224ac61b02e90fae0ba85610abe17c41f58e74884f11dc0d786eb0852125425586eb08ee06bc2148497089e05d4301839b084e2dfc24a85d90dca02bc05581a1035252443aa88431b96397430b802f0abe00fc1ed8c5f18c629bc56c95470b5a0d3442a8e5688ef1cc48f284770e6239a424281751d4e108c5d8921789ea186a753c4ab08ed39a61fa842c9cbb14d42a386169b73157c1d680190a911cc623b84a908ee12943984d6d8bc20f1421847318a0e315a23bc17508ee39743758731193f180c94247318dd6523c2ee81750e620ee42118c9f0abe0eb400c957e993f17640ba85071b721efc2b085591ada0fac64f8c589cbb11dc28384310772572462b4db98a0e57244bf4d6d9cf63b4c23784611a7a4a9c75f47c58732156472e447788ee4792246d5a50c0617fc0d8849288ef485c227848d07ea11da246c175242e180c375948f0bba1784246854888ef05d42af856127e20fac7348db91ce90fae23b83eb1d4e35b42f895a888ef48143d687c50f9a11dc6dd8d80a7e305d42ac855f1cf63b4c237846b1a7a509477152178dd64fc4247448d8dca485c0d383f5091a10b290bc6eb242e1d544a2553b8dba1b6ca9d55db8a7214f41e295d0abb31b7421555d78772) (ReplayFast.packedGroup 6 0x3b2c17f9518898f50b46eb823f0aa600f41ae81f30eba20741ce81e7044a3b646a5823f0d1e3a1472382ff0d260a2c93e8ecb1d6a131c74f435d873a079c112942d1bae08fc01e855306de0db41518e4702fa0d7434787d103dd088e1ce82228e630a0c87546d18a224da2365d36705351a1e06680fd023a4b9a0d8c1a3036204aa2b1c6fd02761384582452789b620ea279c68124c913a62a7925089a714b429c861e894f0ccc09e44958e223002247c23300fe53ba176c2ed091b18cc335448baad23f3a065c0cb2b7d114e88482a71fd1113e2a9854f239110e62a790768807078c57843ff895e04ba1fec3ff07fa0dbc1b68223044a50b46f88dc705fe100a213c1b1034604c21ffc3fd044a0dbc1ff83fd1abe088c6f8942b1c6a0a8c54d43ff86de0ffa201cdaf1c690ffe1ff94291c690ffe1fe8b451abd0ff6a1b8e7e85670acc6be83b390b2086c95640498092158a159c06505660ecc7388cf51baa1d7440e84071d46354429343b38e520ace7758cf50566014400442b3856639c42ab8cf5105e1edc39b803d00d10ace775855f08263b94121823f1c9e37740218cf505663a3465e80430a22144c0be92b301fa02d400f955507a6019439b8567074f205ca5242b39dd6104c77282431c9e08fc6ee8cf5080e3a8c02185551d8a3ae420d8053056634cc0be92b301fa02d406895551c0e52043978e290f7204941d984791d990ace67a80531d8a3ae42af8e2b1c521494766865f2b364ee41538e0683171bf417288370f4650e43d041898aa237549b08d2a827b0b8414186290ce61be41d38783106220fc3e082b323ce193434c869708da15340c487951bc20c0c180813d047e00e40f78e0f0ec1062633986f905060b841d3883f0d32136c31488310f061f048f3846d093203840c58189106e1e2c6ce80ff0a2e307417a921883130b841418188874f1e1c3c8952887471a5c36785f284231374427418d89be2e2a0bac3730bc61bd2036c06d02ea03c499d861a825b13cc6c9406d8a1601b4096850918ea084425386310a0e31e40c69285089e0e8c1f0804701f90e8e285806d042231bc284850b00da31d4087812d094e063453c812b025e2e240e680e91bda3062108c5090a1601b463a812d074605d410881a70c3a180c2ff84a909250846285806d0746141c63c895d12b2142463a8211025a0efc95e8175074e135427a86170bfe0fe62549284874f0e9c10885090a1601b463a8485025a0ec61d583e0874f142c03683a30a0e31e44ae89590a1231d4108812d077e4af41e08175074e0ec424283e0876305d4036850b0a0e31e42848c7512b225741d18211025a0efc95e921709a90e9e1d384d5080613621d3c603089e185c01784f525d105460a895d48423142c0368c3b00da142c2848c7502ea08442ff935c842301b428583a30a1231d40ba8211021e114c30e42118a12142c2548c74831b01b4285850718f213dc0c64199821e064e0e1812a831b05d4036850b0a0e31e42848c7512b225741d1818d11da33242038043011a4c3c8f683ad0c2e129c639418d82ea01b4285850702ae0e8c3688193031a06640498ae113fe08442d38417074e155411f824307622fe494883051bb637246e1879902fa1ce468880bb08e220bc3fe84e6876314242858c7512ba2564046809523da141c63c88ed1992141434593e9089e31bc1d883f906aa187a1fcce4d1c6e11c468e43a78a12142c63a89590a0e31e44ae88ed011a02548f68505074e1a2c9f4844f18de0ec4a1b8d7b1ac211c468343b186de0254046958102fa02a4a2589e0874f142c57081570a0e4a44a1b8d7b1ac235341208d5b02fa341c238803b09ce1ff41d342118a1601b44ac81750a0e31e466483a312ba23b42a483b1286e142c5708095011a141c63c88ed029225744ac850918ea3624206930909a64be42278bf9047200bc6a6821104422cba1f5d2bd0f8a135a1d8c17500da142c2838c7919920e8c4ae895911da15241d8840d261e187a1d8c06d1cf6159c284850b18ea30ec6dd83bf0f5a3a543dc83b08747142c036850918ea05d4296855f0ac2156409683a31dde39ec6c48dbb0f5a1ee41fc8e95078253c21d1c3a300da142c2838c7902ea157c1f583fd0ac20ffc2f88edf1b0239d421c8dbb016a1ecc3ff85070a16109c5708b9b0b5a34dc23884e4884f055c27485ad15c10ffe1d1806d0a16141c63c81750abe0fac1fe812d0ac225744ac850918ea31f421b87cb0f720ffc04a84271b2e113c017804b07820ecc73195a91acd109e36c86e50d0d0ffe2858c7d0abe14b41ff8c1904fa025c00994f087ff142c53c855918fa157c2848c750a0e31e41ba83ff19021c1c33f86c306b20f841ed848527d10ffe28581930d960d1458284e318dd0fae20583a382ea15642af806d0a16141c63c86d103260634365841709ee136c27a8a791902574c1bdcbad0d3104b6036850b187501b60c986cb07fe1b6409683a3084e01b4a9d837b0e0e1c5460783eb24a6136c4218a6f2ada2c121f5c3f502590dee09683f5084e0dec1d183ff00da54ec62f81750ab2157c09686d90da2064c0c686cb24a6136c3568c4507d6318c4218ed30d2a39ec537884908de1d340af437b87fe04b41bd817525621ab430f44778e1a1c1c30b406d874614241ff81750d9606340c986d1025a)) (q (ReplayFast.packedGroup 6 0x73c32782dd15d100a62a28533031a185c38f839506720e6c95b815705fa00a41ba835e8053055c014801b004609dc04b471f82ae219a284c50929a10636445818c8ba71c7c034453b8c4e1fc4427418d9b5e063213ec623072e0e6c45f418d9302063431185c702820bf41ca8399082e136c49c850104fa1c046998b0484fb0e641ca85c7082e1404014801b004609f404b418d932226046b083670c460e5c1cd85070cf235f44b6892910121b5c3ce877b0a76174c47d8d2112f210f40c645d38a0e358449486231afa20243f1896d07ae15044bc8d37128d06360c6889912ba024c21a88748a8310f49fb453b8a8a14cc2a0853b1a62174c469887524c6088445e48bf8c4e18a44b2489f872a0e5c1ed46238c462652433c02d003603f2311c6230e26499c4a546239b7213ec44f89a1117e0d346e1886711b20dac6dc84fb134213bc4c286710a0e364c44f84db1336232c4b88397117e16b49d38849107e1e743ab8dfd0c463b3c4bd4dc39b7213ec4d084ef130a19c444f84db13360d140df88bf0b5a4d326dcd5271b5f00a400d84ff2666025a6ced1f10439365e1a8891e9afb0e5c1cd86270c5235f26c9c6fb0df2266a4bac5090a0e25d26c7d327122d36260df870326ed356e1a285629a67553c44c47c1a26e11848a143d985f61f021ebc3d909320e541cb83d7128d257e1b2836b10ce234a494c5cf0ba2257469888d287b312641ec8929127e126c078894a92531264494895e9a4f5764933495f89320f644a049398a02226244fc4fd113d24d6a21886a925b19c437e869892530e5c1cd8d26924b06b437a49238c660b5248fc14706350fce00887c907e5246e1578ff4920300d42aa91fe91e74df46d648cb8ba2173c4af8d3111b115c625c943e80af15c402b48af8cca142e37186be8047008c48d850b0ba60e5429d94f0911713d46ad45d3872e0e64a88450b90ce09fc2858939003600a42e98501012d174e28589390b8e174a0cbc337032d142e285892c901713f468e45d3872a0e6420b450b8a160b14445450b9a66219c465836b1b1224d447986f90ba624b4480850b10161e4c9ac88ae8a17141c28589290eaa247a480c92d12022494248c10f092124066c489350df2174c43388cb06d623cc1cd839912024c9c49494cb124534ce1cc839b0ce634ca2e9c86711960e5c1cc85cd0ba610ac48f4d8981e224b26c0c397073234aa6a8cd511331219e138886692870d5c28c4491872e0e6c252849092070e641cd8903264e250a6bec8fb1a4225e26bdc5ad27e935d683982a72229359e6af80969ac3265437f89909abf071c1ab929e90cf09bc4334d5b87320e6c6f24d51913213844c04d4d9132138c4b648f3872e0e6c314862711e63484492486784e6219a0b0c0e902c124c68b8917b08ca4562433c8671a62247c21a89309a7b0e541cb84af07b911060808441090134de1cb839b021e12a42484b57839e2d5a698c5e51a6134ce4808671264e24a2698c397073202c42194d2f9a5e45f4863823f208134be697901320e134be11e824321c505260a493449a5717642154d1da69e549a688c0b12029259647a8d2112c9341e139823699f74f2491c4cf59faa3f6c25c8fd699cf515490880d92411338e3388dfd0df21fbca674cc585e64e5a661c1c31425330632d8718997f44dc1568fe8997b1f147c982a5204932ee353958899470bac1694ca1894a495a639c085080131362c985950de93096a7c946e98030aa48bc4bff8e0a19aa5ebc6eb0dba19aa5d8d56b2aa241442a6904e975b184c30a854885db1c441764b8ba2f23f84237915c968b1c2c6984229801608a2597cd0b0cd12bc67c782a520412a6e01d87aa950f153c2b78e6494bb155c66540a7814e3bea4edc10f0c6212ac2494005a4e20012421d4b51b59114e2299052906f073457447fd86660a0c9d193e326411f4e2b78ce68fa315ec10c87c30425168e04385a3046d1f2e17e835e8f8b1f1415382af22091f167f082a31f751f06259812e8f67119c240479b839e043417781308f0f18ccaca476d86961a7a2dcc2410b721db493e475f89c24a6a28cc7111b1d080e10187c2869f1c2c1ab93be851714bc29f861e84471d7c1a78ed11aea088c723942d1bae08fc2aa828b06de0db41ac835b02fa1a3c697803925fe07ba145c36f06e6163c2c68dd728be3a7a111c22307fa068c0d583250a3234bc3cd878702b60a2a3cdc41103091e1e3c3836f06da28ec51e832919c51e1e76c85191a5e0a9467d8e008f07508c52e952314a91d7e1118d4707f9146611183fd0a32351c6ba451984460ff4145822307fa0dbc1b893a11c020a8c37081a309b614643af8bab0d26104c768475f84460ff419286e90dc2104c361435d96be2dc41948aa8869f088c20983fc85171044765422386ba3b446db835d1da2088ca108ed884470d3c6ba82231c02391c1ae8ed11db2156401e855706e64f1c6eb82ff047a0a2c75a84c78c06187a1a7cd750446380472382a3007a155c1ae8ed1073a0dcc3478225278e07c46eb875f05fe08f43cd828b069e3ad40ab80d323950d761b783711db20d74a048e0086bb3b643c184c724021d64a168dd70aa600f411f835d03e5131e76c84c70f0750dc6ba44c7a85a375c2a9839d03ce00f411f822506ba07cc3af879b098e055c0be817f1c8e) (q (ReplayFast.packedGroup 6 0x238619581e103c6088419b907a91b70bd446d82f50a8e07940ef853523a6146430c48dba4d2239a46cc13902c123460e6929e91873e4415090228657230c1958273131a09c446848d7ab420d6246ac6fd2b39234e383939a91a3230c43988c306560e7c467c43512b120b6a9c882d241d232e4bf88cb112d233619688aa9197137c4b548c3865609c446148c99192226c4ce85631305232638188c91142261c09d8b04919316b443f8563116d231e0e0954091870b144314881915a24dc19b88fe90c7009c00c80968d3f21dc432885f10fa21b443192f309c64d24a38440392ce2244490856312e50e7e05885e508050cae1cf832b0d3e230c13f469f81260cae01380191102025c195869e914b09ec04b432b914a0e7c46486fd0ac6233c25f88c706562342461d34f11a12296452839f11920cec46148c58a8e14d430f48bf89c224b2451c2fb0439227e2a3853518d50e7e0f281e1073e328c462439f873e230a412c6fb0b5a1a5a1cfc89f05f2146441288c7050607940ef80270a860064452827904ee23544519025073e408c2d68d6711b5228e46a88a50a6a009c2a1801911460ab446588bf1ace172a465c8a503ca009c0f1823f0b5a3e8c46d8d5f173522fe0f2802705ce3ee2451c1e50a86078c87c90a7073e08fc87b489f913e2094463854703ca077c0f188d705ea230c14182e121f243ac853901b24ea43dc11f88a4913f209446388c3065e229244cc6fb1af520960f281e3104a0c6c18e819d0db24e0a412c353118607940f18d971102151c01585350032233430f80fd01d20e040f28fbb03c23e8416988c505763f3a25fc153097d1a7e46d933311a10cae1958139160a4ccc46d84e311991a7634f86c90d3917ce11085d1104a17ca44ac01b011e4dca446c35724c9222e0a08679060a09243b9879690eb0c7c18d88678b424ca242bc3650e02189ca2d95328cb7195432d86f49017148ca6347f198c629bc2708c568f9711c423491408e3f15bc2a885848b9b00ec2e6464f8c5e15f2311c03b018a17365dd83a48a8b11ac22f91928a83137c2718cae8a6706fc0de89e6897f07940f1868b064512468169147047e42d2210c2210506429a1ebd0af1ead0e6e31585408037227c00d80f1128d0e663868664872f1b94360439586ca04ec586427d86a20fa2108c2e528a106360e6870b06a60e2a00dc89f128e36bc00d41498c520b848f34029887a12040c7923e8037006c4b6801b1a7a24fa00dc01b031a00a42488d3d0c9d00a60a4802900360e541cb827d0a0506360a4802900360e641cd84210c46063437c83970a8a14cc30b839b234a084420d8ec307ae46dc014801b073212442578903127a22344a0842b0c4e1734a65418d872e1514299861707364694108841b029200a400d8399122e25349938503072e0e646938962829300a40c685450a66185c25f871f073605248dc471f80360e641cd8d511a9a363a0a4c18d005208442a285330c2e052420d84bf07ae11948df889f072e0e641cd84b52b8e24f225fc5450a66185c00d83d70736124425f8465237e12bc4a6890310ae250225fc3d7073646e48db84af129a138c4464149872e0e6c0a44029897e34740144149a34a11948d44029897e1c7c0a482110a8a14cc30b8623072a0e5c1cc839b12be260420b84dd10ae169c8dc89790052571c433843d12a912fe0c682110a8a14cc30b84bf0f9600ec070839b1ee60e5c1cd91a5083610548de925f0f5a1ee469d91ba8f9715142998617073612fc0bf8ff2897f13dc27e818d04221514299861708d212fc3f8843d101512fe1cb841b02fe3fb2014c41d097e10f4014806d0df2567c41f8d7d0ead06360c687cb09ee15142998617072a0e6c8c9818d0f960e641cb918b0fe210f427e880b9016219e4a88d371279202e1cb83990736571c4bc47f189fa26023e5c18d042215142998617072a0e5c1cc839b0292466c8c59193097225546c095268e3f34744cc418d842215142998617031a1c7c3e583950736466c8c984b9112a138c4c447cb8a8a14cc30b801b072a245c48684dd23351c7e2a285330c2e006c1ca839707320e6c9938b7f2316241a0c6c5450a66185c1ca839b2326006c1cc839b031a10862819327122106361eb83950a8a14cc30b919700361244210843d031910861eb8395232e12bc4a042118a8a14cc30b83950732463c2a285330c2e0e64210839b235a1194108846902fe3fc2210c4210a8a14cc30b801b07ae0e641cd91ad235e11941088503092212bc327c941087a240a210c01b072a0e5c13ec4b707b6240a108c399236506362578902827b18a4171864e805b1c2428d40238b4e17e200dc18d027a202c09e802d0422008c196801b0a8a14cc0c6861704fa0f5c8bc84af111909f6108818d0f95084600d871724ce223209ec13d0036226209ec211029204f2108c4f7027b00b4311813d11f6129c474413d92da0e5c1cd8d2112ea188c01686f90ce61514299818d0c2e0d9c1cc89791afa2604108843d0f3a46b48d28809084224a44ae8d81132100b60c6801b11460b144cc402992fa34dc4a6401b831a006c4cc818d003634f44a6401b82ae0e641cd801b09b6353427084e312d24d14268819d0db2146a00dc3390c461be4339815707ae00b400d802904fa03f44708699027a21144b688f5106a) (ReplayFast.packedGroup 6 0x221e00d925c910b006c91848818036491242ec01b23d520de00d91e88fa3006c8f6402f803600ba2a4c01b0a911e6e0e78b088f334d2434e479783ca077c0f08767a0160a9c843475183c23e823a5c1ab12491cc61a288be8e4f0c9465e469180c21f42056c0ad293d0af62a382bc800f08fc00346779b6a01c2128c54704a119d6257879a8b5319fca3244398aae10e22b1c2eb106d14ae2a8873c80d7053403544c580f64ea2054c01b049a0cac05443f385c21d2a182c6f927c10b6e270931e857b18dc67440078aaa001a148c6031ca10a1e1b48e3c84a318dc14841d58aea27a20c3c0af2a3504fe0df94e48193154c2d8409f82824cf2038c32b049a04fc064827f00e24f3404f40c980e21c1c064809f0a024e2a09fc093013f009c00c8097013e4ccc03840f785463e5204fc8bb013e07940f1807120920cac110890e8193171c038409f813e22ea053c32b049a09fa04fc1e503c601c4824890f10c609dc44b833510c60cac13d892b10ba26346fb85d101ee1e7c33b86750eee095c050809f03c6077c80781e52152078483d81d521923cac2b78551006a1d4429587270ece0a1c9d64071804e006406480970192029c26d8251114201c4195813f27e6061c11088f5110d061e29a854300e2172c06482511102228446d81e3219616b4489889b125e4d5c9e48dce827f0944038832b121e088413d8881114201c429a854303c6172c86585ad1319032629a85430192172c13d85350a8603242e5934f11b624ac440832b00e20af41108543019214d42e5934f0b4e228437e88a90f421dc412440c991b60cac126809304fe4d3c495832b00e20af411081e31102236c1268093219609fc9a788a1014e1a442d481e5215219cc47088a90f4e1e7c39c87770f224d949e983050322061c064813f03c6077c80781d512fe2174439895901760fd401a805107e6430215ec32b11b60944126809305b609fa053c251114201c405382bd098a16b416d8912898b094415e80a7110214d42a18563098a45f22b1c4fd121d13162e582dba69e243a15ec0a711022284038832b03be14d42a181e30442238480790c7057a432c2e5840f0bd242fc2ab90c90ade39546dd42bd83c6077c440832b00e2088480781e52152055c4508547005616bc0bf8fa701860a9c2088d25217e55bc86140a784a2228403888db0656009c00c80a71112221c33980f7114a226a053c2bd04a22204450807111b60cac05388ff044204e49ac87990f2e1e443a6877b107e058c44c8865125e4a2c16d40a7857a094444088a100e20cac0ef8dcf0f3e1e843bb87910ee24d6405384c5047e4104277890e898b22846e787a11046220434e40a784a22204038832b03c6431c9b28905049209444508071004e00642d68913012e102c05342bd91b601c4450888104a20af419588891126221c338822127a6050407b87990f2e1e4444d879d0ef61e7c26293650e620f8c053888e857b094445088db057a249c48586fd2a910af61288881114201c446d832b0ce204ec15e88ff04424d643cc87970f221d343ce877b107e058c262889910ca0f8c49780a705b74d9448e42bd8276220445086fd1609094644088a103ca078c25f831b05b6051c12882bd11ee158c44242bd916a07940f1831d0db20c6c0a384bf1142227426d92fd057a225a44ec1e503c60c6c0a388b504a2228437e8135063a19bc25f8881160a227413d88c8913b1bf434d884b112e1ea4078837905c6227215ec4e112fd09460f281e30636051c0138019012e236c0f281e30636051c44488a1097e249c270850705b623c418e866f110201c40ef81e1118223a444088a100e2236c0f18251219616b413d892e84a3236c1958881114201c41b581e504a209ec49786fb0b5a1a6c88182bd107d23060f281e30636236c0ce831d0db2105428d892a9103228403888db03ca078c1a1834d1102247c44448a180e2236c0f281e3126e23041948341122a247c45048c180e20cac2a381e50a6a078c47788c1122a0884854828311fa43344838618918354f416e88db126e0cac0f281e30636051c45081bf06ee1e7c25f89870a0e0b6c47e831d0cde230443e836b05f6267c38086290eae174413d899c91830cac03888db03c624dc46089150652088446688fd120e151c29a861921992336195807111b6078c49b88c1122a0ca411081e521520a0c47748c1816a22d60f2802703c6006418d8147012d22ae33786710ce653aa454c86b10e5216e3cf87770f4e0dac04d81c1107a0afe15f819a8e631bf44358dcf10bd01c645388db115a2304466885b10fe01c46e787a1104607940f08909124622fc45488b70e6212fc45540719b9e1e7c3c887a70e9a06fc4538071115612fc45b926b1169216e46d88c1119a22b437e890d1156244416e83790f3e1e4445380718ce6216c03882ef115101c619581e503be07540f081e3050642a480e908122020c0c79b822703f2375401a80710eb1244648688ab11b6230446688ad03ca078445389090e62248c454473185be1cc2486c1e503c6247a466c8ad03ca078c46683450636051c43f42bd857a1d5a484c54703ca077c29a94da920f07940f082f11245240e3e3957a919b233445648fb8c4e1d5a47ac4e31211224626e889085b707940f081e3063a0c6c37182da91d341ec802823f2135)))) (q (q (ReplayFast.packedGroup 6 0x10744ef885718ee0c1c4ec82fb1bce07dc6cc430390fa119c15ec2f5057a21e2080c50d0a1e322c080887d01261b5428684bb097a040a15ecec51c4d040e1928a051722325c15682a706aa0d5c5fe8c1d060607049e48376820321f401c81d70722024c04a808d10d21b540ab850d0a2214142878513140a2e446378c8b190a0ab425c83e5097a0af460e886f0206040439d80ee857b14442868c850a1e322c1a88bfd0ffa2f4417482bd254a389a43ec871050921e643885110a1e0a1423384711d923a0ca098455088e101c2098e170bf63a6c7598efd1a0607741c7805300ca163420d854d009a23c243bc50d0a22313a439c009024a2012437c365013a23540e08ab090d321a443784dd0de21434289809313662b8457e843511a62be2438c17d0da921be286850f15e521b60928edc90d3143457248658f0e3252431d2391752493236ac6d509b606940d681851de60384049850d10c63914434886515ca21b464b48698a1a143c5798caf06922e7a432c50d0a2613746408a19086a32d4a6481ff1d91218e28685110a1e144c4318c79296231d2431c6d5035a136c0498863034a02340c2850d0a1e21a46458a05097200b4432850d15ca3904436c349172121a643180e10a1a143c26e8465142210d465594c9082607fc741486589b61bc42878513081a10046a18e792985218e28685110a1e32a4657843d192d1b560d684db034a061437386df0daa1b0a430ce411bf605f41538d288ea735bc25c8d7281470d9c0518753268d217e75084b91d6d216e02880728e8f14442878b591b211b5637386df01c207fca23469b9c060a9c6bb46779a8a385c1538d908cdf014402980728c5713f49f2402990921e7442287e1005114f631593f6897f17dc71844038b7e17142a440a78b82172445d402d886a324a015c1790b75009e9199326804710d45d3401980562184053802b004601c4013801911de00b446f8357012d00b60168703139e23aa016c37500e20c940f281e310d61e7c3c8840311060d64ad08135033a2c1447384db0059100e453832b00e20d5446e93d32682239212bc2570d9e4d1a053c0a700562182053c02b004601c4192832b014e09e4201835111d6229c46e809f11ca1d54473440384f200ac347807111d6229c1b088830df616b425f890911c9029e01580a711ce008c9a78755080622b443f8d5b116d100e3aa934f0bb201c419280210a7a100c4558889124e06f409d84e102c61d1c3f7930507c60b6c49986f906f5100e038868f06be1c4c19281e503c6070437e837d0f42208c36a889308062c1433b81350cde0c8a33bc6770d35100e3478071064a138c20146d583821bf403883250e2619dc7498909112119de2d3922c805700ac33b871510b519de01582790056008c916885f0daa00ac03883250b4e171c33b835b269e19bc25f892b132e25fc0e0934d09ba25aa42fc6d510ca00aa42dc6d90e0e19da36ac071005609e41b18707266a008a15fc2bf10991a7e33f926e8a871b5442d402b80560b74a9e44ad9dc23752015c02b0656093403881e503be009c00c827f070243e481a82a7012e05f47e744a3870209fa180c4e111e900ae03884a30656093418088c50d7209fc038802b00320d5c41d80fd07b22512251c301004601c42a3870d1a1a48b2180c5470a6a187216dc70f0ed610ac0d085b7095a128c1e84023804e0cac1268021016621b4011869f05b60c0413c892a86034e7c010853d079e1434038854703ca077c29a80270a86006448c893b06da20ec92b81d3281613bc343861f0802335c20d81e503be3fc488682a720bd0b6e4a4892f27322632011c86d10be1a7c0e0802312922634162889b00e20c944b780e90f3613ec277899d13061bf416d402390c64d3c4ac886300e2217c436802306aa4d3c19581c1064a151c29a85430a7a22f4487822110d24d9436487010ef20c1c3c9890706020a0c47c4023a69e0dd4038835b0cee12fc36c86e5038201c4192899712fe25ac26e80231d2521b634f807103ca078c43688eb11ce4d3c1b18359270a0674ad0486d8d3e21b413c898c90db09e438b92671291217e42f869f04f221da42fc85f0d3e21dc432d34f10e5217e432886d10fa01c442f835f097e356c438486da67621ca434c071064a0cac110924906f91a7e467888f10d21a7c99d887c8d3f21b4437869f058a217a34fc8650bd21bec3478071064a055c6e7869f0f4212fc411921b10e121be03883251076495c26d84fd09de12b4250886d10be21c443c8ce310dd223e21a893b2676258437d888f27322472447d33b12c201c4192886b0f42208c162879b111e13bc3988952919f233c43949118e2e4c320dbc1b3036e018a486c8370255242e02f8cec921313849e549058966399a47fc6d9271123f6854901d047e440a47bc0af005d236633988d891eb04ec91f92d925bd23c6a4b83b48b13080cad884508b0f1bac36e86648a3f162428f85868e3700cc034423b8ae63122100d1f304021c6c126823a91c31da471f48db86924a3a466c2e52a4a500200dc01b17590fae00d83ea9193006c95e415180360542460c01b26e522fe00d92d49177006cacc41458036051245ac01b265922a600d95b6914b006caad48a1803655d23dfc01b0f7d227600d931a9133006c91e45df8036177a44bc01b2589) (ReplayFast.packedGroup 6 0x35cc0928d770822358c23093eb19a501ce14081dd01c61b9c0d981a5035a01cc07080c303ae386c1db831f1cbe3b147228ce10bfa00cc032800902563384028804d001e0acc7628e450726197c663941b0a7e3964034872f196208046e241d780e6075c03280e31c660a9c6ab800f056649cc320804d01c633744218d471c3d075e03982a701860384140800f05661434287821b0cee215476286b900121a6c6b9846319a600cc028871b0e661cfca4a80ee80e70a0403981d70509085e719821b1b21075e00782b328e6038c719800f056651cc43686df001e0acca3986ed0932198c286851108220f84627407381c6386c0eb8073043635720ebc0e31c36050668f81251c92003c1598ef31c8a00242088e3908c24fac67040e381c601945ed81d70012085c6a38e831c421edc39b81411a05075e0718bdb05422164288850f03ae385c7578d4725723a0c9f58d0283af038c5ed82a10556158403281f705ba06dc32081d7009a351c6f9884319b5075e2b086ed03660b643028297002e47c20dbc00f056649cc30e86051bdd038e0db80e303ad0af6068800f284a0aca0dbc009036e0b74080800f0566075c35c850d0a1e060c28141d79b220ab46a241b785ba1bb40d981f705b206dc071c0e3001e0acca718e16836f0b7400782b323be51cc69f8d53053a3572079c0c3054203ca0a0c03300d21e3c42d4103847e352a080c101020634641548d1e82070ab41578e1a8203355c68482ab1ab9038e14f8d9081bf155c1568cca80e7397c1518e16800b00ec00240238a1e144433b8eaf1d91003e06f80730202197c08182dd0932008c007850d05ea0bbc60e814101c61c0409e88390f52538453f410180e600240fb810125590506011850d17a1037e039800901be008c0a08e6f27d633c20a0c14101be0f8443b41418dbe1bb4687410380462a9a06fc1030366037ca24402d805a31ba081c023001e143453f80df00e63b1408185130a1e003c02381b3034a04c407e80250abe0bec30e853f0802217c011850d0276325401180e305ba038428680650c8e4de417a8c1c8207008ca3b40df80e600240fb80df024a040642c821c81bf040c03981010756157c01182852772037c07191f1076d037e03981a502020eac286850f001e232c1ea800903ee06dc0d981ad1d8a157c08181292772037c017861d00e6003c0d6807b250647d2081c073096604062af81b30a1a14440d283ad096a011c32f8128804701cc080802308be119c0a08ec50a1a143c032828517b653244398ed5080e217c96341018046119422f846700e6348c737812500122f6c402402380e63b140118e6d19de01944798008804701cc7628101001e040c0eb8d2d0abe011c1d680fd01a237fc011801f036614440d28513026234e4744947907a5008e69686f10a1a04941ea8cef00ca234c5ed8e271d1235cc14f80232455075e039855f001e040c7628cf7080e010c74e83ad08360f54744414180e63b140a08d1700e63b140a0800f08e234b48e586df034a040403986b71d8a05042388d2d08d63adc092838b1c8a003c373850d035a034418f95348283119c0ff80738dbe1b9c26d81010d7a10340394101801e050408094688283143428785410282137454841418a1e14342a08a8a8207040c26f850d0a1e144c63c407380e61434287851303ae137c63c8c571d66106c0a0845f08ca3a6c76e83d51d05075e039800f0a1a1444287810315122a2c21e814108363aca0a0cec9088e3a6a081c50d0a2629e2039c00f0a1a3acc53f850d0a2631bc20d85a7020251a437386df09b61b0428685c71926144c63785cf064a01cca9b8c1d04ee00b45024073820251a428685c719262b942878c8b097612f40398141183a06fc08141418a261434637843504ee2812081c1f70a26143463785cf0a22321428283651bee1c0c3d3879f0f52107c3ab82bf0c4e21945e84101801e143453f850d0a1e52da071c50d1721003e07181011d6604040718869081a003c04a94b90a5e47c40808d90801f003c11f8efc8203038c43e8ec50202119c2388e9d080e39b2080c6d5286e038c192850d0202103435b8d711ade18144308b90820350dc08080e310fa024c36a81570a1a143c2898a0518de322c64b84ed06aa1ffc5fe881f0cf2050421a81031ade362ca5c84070b1603246b141018daa50dc0718869064a1434347828b297235bc756823f1722374c879886081c7038c0eb850d0a1e322c25c81011d921444287845527561d1a0ebc87d08ce21e476294371ae5040607183e31d8a50dc3a940e390fa21c4049850d0a22143c080846d01c6137464e8b9f14220ab41818c292a1a32b41ec8c5681c721f4080846d08ce024c36a850d01c6075c5d58c31055a0af20ebc3250366143428886ed0a1e0d541ab8be91852309c5b582ad054e48e43ca87e107362f0417782d71d5e389a071c3250a1a143c289873b0382038c63c8c8117120d5415682a717f233ec1bb40e388da1bc428685110a1e10d40718c9d195e2e7c65582110b8e350c65640e3883a106c04e846d08ce0e44378850d0a22141425d84bd07ca038c5d58b990046215c2e38d43101d038e0e083650072075c15680e306ee1e9c39c819b0176013c2e9473b88da119c28685110a0a1bb428785131432272c5068a1113fe0d5415684bb0836)) (q (ReplayFast.packedGroup 6 0x7fa4c0c10f0c7d1e0e3c18341069a0cd45f5497d92fa305419b8be492ff1c1c35f497d86860ca45fb497b86760d1c1a48a6492f316f42e18881128925d6752800092e7111c17349718b2e1daa4b7c63b264525b60238b7292d70c2414a853f08f925a62d2854892cf00fc09746538dfe194a4b2c091011622824b1c5572a1e41e2368c2850da11a16342832292bb1b8c4ae48df91be123a4b0c8bb0cc5257e28685ca86231684188495d8b4a18ea4acc68b24b5255620e93ae86230c4411a492797e22f1c4938b7a8af31c442bc495380120f424a8c0250165253620e861d0a5a18fa4a5c2bd07dd1acea4182968d531aa43594947a7aa11524a2c63b03fd2506371830d05ad24fe2548198927b12a4095490fa066243c7e6493b8e0a0f9a49cc47120e524de23886068da31a142a446398da218e42a44839907230ba499c9d905c6279a497c6f912111cfe39f906c9257137461449299d5201a2493c4a718c1249600d858692474f6c8e049219192537a181c30325391ace35981fe86bf0c3c0b7835e923f45342389136923b08ec1e7463b8c7618dc2a449199ef23cbc11f8f1a922f232448ac15109ad244e11c853f0535167e2cf81fe921f0a9c87b490b8dfe317a483c6570cba07fa47cd04b1f1611c4833428782760a1a47ac1ff06460edc31f48ef876e1882475c30f06b1239618780831de1237e18781b891bb093419583730d6217042e4841f0a9106be0d481af0152553492548cf8d4e1ac40ff48c58cb219840ff48bd977a0b8460948b780fe02ca456d12d230619248bc48aba98a2042453c8bb0cc9226e08e8123037122661ed848907c1224e03d88750465224603c8096911f0f642598b2e911307dc38e83b705a214342a448878e0a1afa441c1a903420612432c87f10ca297a43fc343068229d243ec17b02e206e243cc87906860d04542487998460d34530487788de36ac2e687b7001a1cdc38d487383861f5a438c8370a0921be355841c90db10742a44869a076106c81c4865869a3052430c54f1cc9217e028856f1dd9216e15e821290b3399c33485591175215e46081b890a7034401740bf817e02f40dc437b827619c41bd44c78abe131a421c8810d7921064ea89f905c6278a41cc2e1178120ae5568a99153a0b8c407481f85c62f1a402c8c909a11ffe37484d68ffb301c21a8c108f8b0edc14b44cf899e1d4e2cf84008b73163c2dc47499192135a3a3c14f005d1cfe7fa82a7221d1cee11f902a8deb053c378c14b005d1bb60d0932e8dcf0dc408681b88dbf0bcc31984b317fd123617d84b10e1e123236ac7c5208d1b2e271928e8d37138c34e4689815209b2343c25b0b4519de02e8059037119be1f2865b82d206e2303cffb1fe611947f445fd8d020d4c36045cf810606e22bcc63327cd15b617d812e8a4b15646b8828b0bfe180425f85ca8a472dac1a98b5a83db15540f640098012242a11dc009047512fe00484be8a27002432d4511801256b2287c009184914360048c4c8a0b002466144ed80121a1a275c0091b35123e004848e897b00243654175801205d225dc0092a89112e00495aa8893002463d414580120512223c00929f1107e0048606883b0024ad243ef801247321f3c0092b690f960048da4876f00249b343b38012284a1c9c00911310c0e00493b284d7002413542bf8012210215ec0090af10ace0048886850b002434442018012481a066c009019907fe00486f4837300240dc41b7827219cc1bd41b3837e0cf43a4813e835b10bc98540658b464be2026c52307dd003e00680ec8013019400782b308220ecc004804d1cd616046b74065801e102c159404d801e0acc2088065009a0ecc0d98cd31ac600dc0d6854f0f561eb43d787b923e64814390946b0766334c0268d3b2af611246a78d4100f6529412693c11b1506ce0048581009a002400782b319ca200c3ad8721294a105473e41ad8a9e19bc42941a58eb61c84a56410189362e62071c101100501ce994852f24ed008e29c861c8013038c10d80e300e604940ff800f056610440048d45007206cc01181a52572155c27581ac836701cc01180090a22144c0ff81b325a60f9c0d681b7034a4ae40a041b78a22144c0db41ff801236420dbd2e307aa14b42b641b380123a6a0d6c0091a0506960048e8280e7003c15981b3034a04aca71800900e6385a0a0c03502824f7a004c009001e0acca3980e310aa513a0a0d24f03ad040691481d680130404039800f056600246708cd319b60abca718cce80130504100800900ca038c039800f056606b40db8285024a538c70141b78402040401180e300e60abc7228e490cbe06dc2af81d703fe38e20d6c065040219bc080802301c601cc6a98d73035a35dc019865f2772157c0348d6303ff1cdc23487b71055050610080e3028214940d6414180ca0804071844b01c205040ff866f01c601cc17791df095a090c7094201820236441008e5e842f11846e84201855e01cc70b82bd1a89075e01a8cd4804710ec7628ef30045040610d80e381c638cc07180731bd2003c15981b30dda181400481f705b2477c14a81d70202355c35c83091b7e4f0c2af85591c3e38bc11f872883af038c0398de90c0a1bb40d9800903ee0b6414b801703e901ce0718073054a0a8c10b81ad17b6355a0d6c00f05663b145ed82850012) (q (ReplayFast.packedGroup 6 0x2a9ca7887070a72511428148399072203c5b582e3169d38164e589e705ca285a5a5c80f16ca0b8c5a54e039fc20a848824e0180fe226a6ffcac915f60b8c5594dfb807600dc7834df791021afa41cc83905be0b945ef463b8c764c5a6f9c27326512d2641b8af6917b22f45a445cf80fe173a5a4c80f16920b8c5b045219be2472a0f6c521244207b26f8c0171d2d37be04a808d106d37b622884b49bd3111c5cd4de1812a023441b81289bbb157410e4ddb890e18fa6ebc4590915374e00f80b3189937263c18ace93d71a942894925883a568a2eac27b003217542eb8924935f4d0c8a94999933e266208bc117015e5472470c8e108f5269e4d789eb134d30966928c24923f247c7e74983a85a260c23e4dc78b1e35926e2d0b9229d370e2c78dbf847e24026dcd20d0f5532be43786a1047632ba6dac68106b136be0c084449b5709cc2d14da5801200ba6d1d14f226a423c6cdcd4f150d36668948f47223a422401b8a8690171eac4058860814704e40514d51806e00f478a49ffa05244d24c4c9891aa227fa6cbc4471d01364e94c858286030c045ba47c18f8245220f9c5551ce607ca6c8ca05141a126c50b4d8f9e8a0a7c78f4d8b8b1e2402080c80f02022e422d9c5b303dd362689887292059360688e8729204d354e00f8d529ac756c46b14c9f989a0a5a225c10f0c72112c3758c9f2afd35f602383e4980330048a44d7b8d4a35de4a681fe9ae7073438a838a9adf176413d8da717350c461c2831103fd359e2f8851e9ac711441e58d690aee0b626b0c5e5016209b26aec07d0ea5355e44883208c7f07fc11d863e9aa700740aa86769aa30904121900c9a9f00dc01d8f049a9b4be406e4989931240ca1dfc3bf254d352e03e8416921316b437d89089a93357c30d4d45998635c269fc07b1a7b097ca794d3981b20c82600cc0120d934de62682989a671c441f44d318f7e10aa696d433196534a65ad832d175534966928c150696297a693c2a721f5330e29f8cc29a4b0cfc19e8a7486672fa41998c3086032de45c08b6116ee28fc21e8300932f403c4cb90049a47119c8aa4d21aaca414a68fc5df04d9320665a8a19086a320268ecfa71f323f4c4c68fd48dab1c9c36a487990f22bac5638345144d34665dd90429a2f1aac35089449a1f1794a8a475f8df21d7a686c3bb07ee1522684c42f25a5194615786509a0705e40b781b892bb1bac4ae4cfb853253742244c73805e313606a8c4c926f105c2188c728c0f4b0c49b86068e1f1c3c384861a99ef1bbc370866499e33f2c81882a721e933be2ac850d0d42172a676d5130c0a2a6606c80d515320a52674c7050cc9333e667919e99cb006c281459fa9ba10722cdc59b0b3d338e5d395b9139533861a6834116e1337630a82b299b716842ce890699a71ad471d444ba5ea112a667cfff08e24712665c705114d25161b8894485370c4ca4c829a998f1bac37286110f7d119623291b692c31c144b04cc38a62172a65ec7bf08612eee5dd82af05463eda5ddd101054e3f72558d01f1f0a0a9481b4a3b89c6516246cc33311b1084624d821080531374014462388d2188a518c1a1246d0e560df8394828b070c0a24a1f9476287a4bdc97b146128ee19d8a3a82071554081413d8e0204f23cbc60d177517f638585fc880732c420147518f2e1d42056c10b01591a0e3068ab080d71a0c0354cb184f60062657c5c30b7a09ec00c8548857b07dc15e4935837a24d21cac507072905861a5816087e70cc41f94cad89c23622651c3411609327626f8ce28edb1be43b64c7b8b0652b42b7908a98ef0abc7e74c6b9f360a9c841496984f600644b4485d85ae535442e493788ce24dc8c94bcb8c1e4cfc90848b5a9aa22d245ec8bd05be2f2a626c0d9037130ae012814f1855249e5a08b0f167e2c1c2538b18900b249c631418983123d8a20fc41f100931263e8849292d3225c4b44c25947e2d841a28b80980f1f442428062831345ec820818922c12abe56e8ac505c62aba5fcc63117fd2f6e44b81fe8c7318e40ff4a1b9552286c54e4acf9586368a518ca3129422b3a0c5c33f03152ef638386c292c322ec4b086a103fd2eee186829494370d1450d4bad8d0225fa5c4c6e50d852dce56f8345144528c619f833d14612d663808378965f2b9457d849b15d9235e46b8362961b4fa44a9c45912b10af638e82bc850b14dc29f863f0509245e11d8952878317e49168d48877f0efc1e089168fff06ac3ff4b098b02411a526c97b147a0d0c526489580e222540c24af3866a28f2071cf5b01c6424a558c31701b20a6a51dc329068228ea345c68b28892a9e1ed823b29e1112e22595af0a912a661b781b8933b26741218a9892eb15344ba4a99933a08fc8644a658e0e17e4372957092eb15bc4ba499993323c7249ec03f07c91bce37086f30bf10e4e5098393127a0f4a509c05f021e0f4a4c3c987201126464c8823f048641ea4ccc9991e6127fe8569027047e44aa4f4c6db1c09277e29b83d2934300f4543499f933e3c4c1208f16933f08fc1218f2a933b561c80b497d90ca051c4be46f1891e020c378499b8a5a4b824b3c9671149266611e8f66932f40ec4c69038932b0244017498d8b2226324c8d003048240124c6c0750836528ca534989a17608f48954987a0fa08f484d498580a6014484a49838b42) (ReplayFast.packedGroup 6 0x21604284ce90a707944294949803209ec4a4439387260f3a603c6f90c9523d61b788f496e7004c603494d8db62532478c38f11e125e63838978912b071444a437b89c20dea444c1e5111119be01f866e87d715641f5487f90fe2dca345c1530d150dce20684af1d1a049417a812705de086c13f842f1d6610342178413082a02541b98ce29d1b36dc2068415095e3a3413781cd11a24f1c1c58cc30db21b747578df123961bb43b58eb29d5f12bc00c80952556278407c82991d5d3a36206841309523a3413f4eb395c200b453c8ce3068e03a47f04db99b7229fa757cea723a6338a1b9c37300321b549198607005a17940588c4d1d4d38467088b90805b00b45024ead843a51341ef4ea98bca3a9e2188ccc9d4b4be433f92e91de12c26584915c88630ef42184ae195f226cc21a8ae0872f0e5ca6b4ea3999a0f4a750c20904d929561a38a1f065e295274fc2191ac209fa74ecd3d03fd2fae19d832f06922faa69cc2971a720a5274dce9b068e0cf45644e9b94560cec5314e0781a2381a74bd1d9226d381e3108e0705253a56217827e9d1b342410e4e898b3253649a94e8585ea2342708cd211c22559a06cc297052a03649494af3840a09fa54eca1f16a62bcc54e426984d2512a741c26504fd39fe1778ae89cfb1b5463b82ef052d39ee4038621021a141273ac20508a131de63b8e739ce6411c1558f9298ef44b463b9034995f1b6c6574e73855a0aa47f04e7194a22a0c1718a608a8b15147bb4e6f84260872701ce03225939b65188427008a0f92735c3db289a0872734cc4d0525246e8bc891b20d920b6369882c9ccb492c969826c88c741942318f92836b06840da4e63a2c245a4863898d212d17861dd85e10855107e29c87ff083d397e3b5842d0bc20f426a6cd4d242135d66ba8ffa9cbb1efc3b54e59935229c421a8a669caf118c8ba4e55839e12bc0954ded9bda10e48294431815610c2728c36f0525393e0a884d8999b00bc0558ccc9c9b3f9415391069c930a9c7e84e478e124bf25a6c629169903d607a9324804f009c14a4e4580fe390602d80b29c7f0ff46e887d49423281450c84dd142125468fc83e512a203f2684cd0907b538f601b803b1dfd38e63558e378b3e18725f3cb6517ce0cc45304bf7890a4b4a305c8791b92182c30344e99ed2460c274915c89274a14377849286974fe41a5951714e90d2e1a5833117ed38d61b6836f1b9138ce593924d1875306621a8c189c2f108c1ed48f79c2e07fa055c0ab11ed38c602c8430872f1b741cb44bd989a12f2717c6dd0af938a6539849b14d5132e26584ba9c4f01ac1494e21823606e20bbc17702da06e270fc2af1fd1386e95d95912ace558c6904e17857a179a709c9e514160d144d54e119a264aea6d4cda922fd383e44086c09c0f18344f0431783720c5c69b4ded887215448cf4d2993f6319c21a8c3e8fa3411c394915c892f1f440aa802f092e016c0dc446588ca37b22a2d5771edd11962a28465232d0cce6948333067e0c9c6024da9a2f211ac8ae4da5983a36a4193936f17f9124e08784930db63692694cd2916d5182e74c80dd0c1537b68df919b08c246e2305c31d0636182c99f492b925630c26dcca9109ba2a2a6d4cc1d067a29fa6d2c6e30dd618e2084c621052e04240954d939b2645fa6d1ce992749366681d957b201d1da63b480569b2f365c6d18d989b2f0abc6cb4da3854e1ca487d4d999f061ca47e84d9785461ca47d94d93a0e60a8c88a4a79951a26b421a8a78995f1b8c37586ef0c712a6654c829698f7186c61287f10a0645fa619c89d15ed249682082ad1fb5229e6dc85b4814709ec00c80a30e1a24942ea8c33117e170c2de864f114e32bca178bbf9a160872492cc330bea028c3868c33177e08744928d0b285d30ce051870d13d219945e9d43704392efe33284038c5a18bc20144d9919213625a7c4b307c121060c092c0814721040518bbf18661c1c5a78181043a342c22285f8969f2efc3838c33043a342c47f86be96972d3c5a582e505be2f4a5dfcc7b177e30ca63dcc7b1b26028c9a78279117a37b44584c7b9866028c0e180f901f631ea6c9c61b1a97454c89b915121223d642a694be98f709ec00c86f307b605a40468da4986709ec00c80a3178737bc57b4bbf9d5608725dacbc318652d3e5a58bbf05c2308248bc0a9113506d60d481b5122d2abe5bd897f98c20b94607491d80a215bc6c940a3814621066db821c814709ec051821d1a963a02051c0a3082a1bcc13c827b256623fc01f8df111222e6c03b889b07c2147410e8d0b1b520c8452b88ad18c1028e13d8415025e50bc37692af081623fc4f48efb262e37c455a8b4f014609e445e481fa6760d8a051c279025e4abca17827b0146105455a840b0dda3bec47f8df1169e17a410e8da329ce50dc1b190b30d1e1c1c48e91510a9a16c440d872118f5028e20a89e9262e102c3768efb11fe36646b9942f255e04bc26d827b1be22ad45a7821d04e6539c190897f103e36f40e784ef1b2e2abc4208a5701fe01b470381c1176a2ca45fa8c3d18d229cc33980a2976b1c041718a4f2a922ed2703cc131812297c6068c0b193a30524bfc8ff286e25fa40fcc61103e303a6cccd73285e1bb4957812f04f617a46f88ab5082a102c47f8efb169e366452b832129ce08725a7d39f0952)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ec3628a1b22fe093c746808b0ffe110a127c7190daa0a045788da314a60a1c1b7871d1b82093c49343c3824a072c73f83c288a741bc11f90e087870e0408f8125010a12a405e81cb016a086c10c835906de13ac223814b29ea054c25d83c3030e0f245d88453113e26521e4c4071d710f0e0e5838106b20dbc04284a9017a13ac0a984bb29ea052c1b1821904e2086c09284b30b3e2ec41ed83c329e2008c3a843c383960e041ac836f095202f42758153097653d41b18681043209c410d8125096609ec1e183c90ea302d4229c4531c21167e08f81cb088e0494259827b016a0f5402184111dca0294017849711ce321c7a091c712ea1d421e4c8550d5e105c9218d76810b02142cf83c8910f07844b2459f817a072c44383710b3d221e05e827704e214d40e588cb008250dc93b95a719ee14bc29888871a720f9450d8e0316f5232e05e81cb043a07dc38e885b11430474337485b80e2259229ac1cb06c60d64382836f0d0214d42cfc10d0cde39fa29ac36f039614d410e804107ca228229ac85b129647e495743c984ee021405e81cb2a8e00fc1e482151a163bc41f291f703561b8437488d70d7e286c45e8e18879302140e59547023a02f410e81f70e3a19ba08bc55f1dd1021617d808481b71b1450d40858116086410d82f505de12d408f8125039609ec05a85351762089405f8135010a045c1e4861b1db2167c8248b7b14ae34645e480db09b60e9c56e890b1ca10e9e4cc88e9000249642b78737074e456a06dd04914ae01c405a89951762036c7c48d97133223f492c8e488b3f09ec42a835902a6052c5bd84971fee3b1c2f88c5e892f232c4ca43c9843212d404281170436049429a8225017a072c1e4807116f61b5462689948793047c10d8125044a02fc5d882ef0791021608f821b024a14d411280bf026a086413882f505de0b7405e81cb04f602145b984970c36008c1e7859f2092303c5bd8ee31c35167e30d88550d5e0d642cf81530c3a14bca7e8936892f125c42f4b7397962a6429c8609079e4dd242fc6d516f5125e5d883c9816a53d45264085823e086c0928535044a02fc10c827105ea0bbc25a80bd039609ec0098021003e02941e48b73090e217c30d8ed9010a105c42a86ad09ea356424b40859db204d416e808524861d2c37b86af063a2dec70dca571a3229bc76680e91791217e5d880b5188a384470d95911a42559c95d8eeb17e607a492c885f29ea17c48ad453584360bbc05e81cb04f6101c0219417082214c429a855f15320bd47d18f8b1f2a00ba7d1c12509d6235c3ff8a4b1c6a1b547468e4a9f2b052c0a683590d8a31ea7c5c2f5024a0b7400f8c0f16f63b8c73e8f79026a235a7bcca6f1d9a03a46224f7391ae0c6a798d1330f963f22797c7e107351d1e08e81e3019a226c3a3848e9dfb07dc38e8ae9255e0fba779c2fd28c53bc622887870969008e296802292271adc6a240838106313418989129c47020c1898e231a6d3bbe2af93b894a74ad4a198a5317a3542c5314a5386f21e8c3c28835056a04f40748a52850f307453f8c8b190a2f440df82869ab30dbca6c859f1ab11bc608f86f109d53bae6f6845295e331345784ee58d5e167c9b64ee3a866540a227c44f233e15348d04a4b8dc2292a50dc97b14353b6e5f98a23067a2b12765ca5725423092693c08b012220da64fcd27206d2fce19d834714bd2f2676d85f115b62fcc5e4828311f925d62f889749143077c02091f1114214c47654a4d96f6114e22992591e81286e5268a1a95e3327ca6e87c4956f2eec5788d1886632adc1988a209dc314fc31f49df846608d400e89de9dbf235c0384edd9d1e09b46b095089db741148ad8f670282426a76cc1ab03523b62677c6e30db233ba76ccc4d2a25295652a8a9c9dab14e47374ed3a0ee3b462a8854d20f13b36607937914dd3b2e03d8c2a9d931ba435f429b8372313414d4d39993e512c69c4ec7a0e23fe4153911293af18a44eb4e5195922c145154ce1847e42fa221c443005d30662b383d281eb0bec1f084af0952126460c80f51c761adc669855905ba0bd417781250c3a4ee430183db0436503413f886f1a1e17940168f89156a338c6cb830717f650cc19d8bd986f21e8c41a813d277a2f6260cc3e1183203d410c940d05ea0dcc13f83db0d621a9c11d84a9024e047c92581b911ca358455380131df130661f080f52b120bd460c835b06c60dbc0a3827f07b612a492584ea983303d41b941fd80a207f2526cce114992fee4f38c19185903d62e380f495c72b8c5988bfb27a6320a07ac2fb07c212bc1f084a907b60ebc1f0849904f2169c16e82ef01ea39445d58c97143232dc1088ca89ca31bf4728833f06f21e8c3d087e1106a208c1828bdf264a329a728c80f173251444e540f587b60ebc1f0849916d62f046178c31184e03d40a447c59ca21f12762c1430309376e03b80b2871f16546ed850c871b0e341c791869d87119c89748f78a1a23da45bc8b70c7505d600d88bb02e93afe15e82129d730f542164e2f8db638ba75bc1c125de02ea45bc88912dd099e13388b691c7031423388e29d6b3f6c82082a721fd3ace8fc932329d93abe21a8bce9d1b2e445d584dd173d2fae154913692f30dc44bc4b45a7a231da14dc08305352b0e5f58ac28b3b02bc9ce44cf86a62d12134c59d04d1) (ReplayFast.packedGroup 6 0x517467f44e9823a04940428019011a30ca265c52f0a960474009804b003a47e42298497088608f40be8f6928ba457224bc239046e02a42824453a0a6517478f4443a1aa51747994427842a028a1cbc40f072d0f36a268e3104250f0e61a843513dd0ef628086c4874f14bc9b143938b4208da1c4c893028e507a1afc41308221b12198c4132ae50c7603d930a8633303c1a08a6e86072fbc5919543186d0c062b9955c85d7114c8e142758596388c0dc406580ca25620e8d4bd1595072e50f8a5506622a720d8c69f0ea61af2067c16b1c41024e36e86e50d7d02160498085019e109c17d81d1019e072c04281b10dc216dc11186ef2396034c9428c4e83a3033c042842705f602141f080cf08261b84374836f06da0d6420886c31c6a186c72d414b8d9a1932067c085019e072c518893d025d033e067814b039602f449e414b80e202140e58d270255033e17d82f5010a485417580cf11d6052c08d80be829725ac03d81e3010a0d8c0e883590d02072c9f7890d189e01045bd8d3d02961cfa067c2f504ea472c06880cf11ad09d604282f506c60d640e5812b250209d4ad042eb810a0f7c1f081cb05ea010c05e83e502560bac1ac80711a4d0bae17a8085039604ac98c9281021609c418c8f7304eb0794693424f8cd22ffc30f422984760f4209ac3cd0796004c4e040b58b1e08a2048cc9d15e902160e580bd010a50b449e8090814b15342f888ab1c19024604281e312ca02f4042942d016a024408f81e3039609c4a2980a50de102d60428135016a12ac25484a5090e043c96580bd285a072c3eb831d00f634f412780bd285a072c3eb8e2300f634f45bd827104361b549e385a30c360c0c20b424fa85a0c041af40b5810a078c05a896482971abc6bb40b5810a01ec69e942d017a13ac12780b505d609d41c4932910ce3b8205ac08500f634f405e942d09d6093c09a80b5095e23ac10c942d017a072c138821b283e4f1c994815302962ec4297853f0976187473e8e10816b021403d8d3d017a50b4275824f043204d40e580b5096a4e14612835f0c36460c7b4909d22ba153c95f413587aa04d218ec07b1a7a09d41c488670e950c66a16807b26524c2c29b839286071ab4351874a8603239418786a9270d093ea1686590cc2231418c8982826b0214a0b852f04e24ca2042c135010a02f40e58301082a093a180c277026a02f40e580b50602132c09a8125017a072c10e81f70e3a24f2180c085026a02f40e58411049f146c370893c826b021425884af094a02f413b8135039639fc13d84131b6e08949c28415198638ec1b18a9906061b543038b74826b072c13b824f026a04a2127c1cb1cfe09dc04284b1095e129405e80b505ba086c10c824e8523446c83c82a72001093e9c283630c36286c1278bb123060e9c3e8424f86c6101ca0b84110a62146c54c86d90daa4f541804135a55e022c04889652a563b7a099c9630265038e826823f219d02160428db701c6021420980bd039608740fb871d026a24f4221413581c602f409a821d03ee1c740e5893d10b504d6071821d03ee1c741388277017a072c29a893d2a8d038e0428413024a089408f80bf0396111c16e80bd093209ec17782f505f609c410c813509520f6c1e18071049e156471d86a119a60a449dc8e3901220c741de81512a6a09ec24b84e91f1224c42c080e2892f09ec05a8eb51a3213a47c484970aa2167a274cc1d192a2d64a1987a30f3e20d43c893bd15c5093e05e83c3082613a450d824f08b210543038da51721093e50d86d5049d13a620980bd078601c411281cb016a182c22c8c4d012210540178607009613a2305c6d508262c221e1c413044a072c1b1835929ea1adc0a984bb1bda1d4209ac2fb05ea0bbc0428413024a089408f80bf04f60f0c5bd8683026a182c2ac86a127720c7452b46839a8a105463d8da30da9182e209827b016a04d42ac8cd32772187475a8d190c06318462f857f188a125c2cfcf0724b23f4224bc4711a4504d609a82dd0daa1a0c20a86c10dee3de21e1c2f505de02142098125044a047c05f80b506c653d435b8ded1499021613b83c3016a072c05e8085092e351c265cd0b0082472c8fb83e524ee033c46b86e10dd20ff42a586bf24b238d466f449783be2592221c1cb15d209c473543c995fa138c51543c3810a02f40e5821d03ee1c744508886850f42dc817823f2295093e8248a9c810b0f0c0928085096602f40e580b505de0bd410d8219049e186c6769049050e110c1e48a1f14aa0cc2221cbb1153a2a8c4cc88e92ac241144ba9042879334645d883a71b2e2ac492c8f16850f0214259824f0c360f0c0e582ef017a33b4824821904360bd409284a9016a101c1ea841114960a441438a9d1546398c4cc89971a3a2e444c2955f08ce45ca143c0b523c634644cb8d1d0aa20a9c8408f3711fa2142127c21904e2086c17a82ef0786047c0928085095212cc05e81cb049e08945d884eb050e0f242658e108793136c09a8565044a01c40e580b50daa2a6473485391d32140c6fb86f71d362ec48c28e51074e2672143c22504f602d4362860b0e320a1c551899911d2558482342878396111c13d86d522fe2bc46d18c4d030e125a127c21904e2086c17a82ef0786047c09282dd010a12a425980bd0932101c1ea80430792104405280710396)) (q (ReplayFast.packedGroup 6 0xb5696982d488872fec640834315c10dc674b914c809714840b981a302fa196400c82f506e204742238c3300964d8c0bf8db71a8e342c33184432336457434991a08cc714840be865900320bd40d1837112ca00fc0b4889b015649a413c8d0b1b6e05fc3628c808cb3086c1b8852102d2351c0d1803f042a028c13f8965122d146eac6912c86e314840b98019007e023410d88a486df4dac2a282b28347068c111c0852819068e0d1871d03ee1bcc0d5c4130145068e13d940f03561ba437086ef082a0494331942b0d82104c0d186e10a3609ec1b7837101ea20120d5cd0b06e2477c1118b150356021417d8965284a186c52583fd882603d2111c71d03ee0ff49db822287fb045c3ea837123be1c740fb821d0356227c1b891df0356045c1fe942d0cb211ac5148965284919661b7837106da2f145f68a5d15761962514ce4b047a37620d5d42d03560db4513c17d11ad227e0928223022e0ff43ea855706e2477c38e81ab06da38fc235889f19e6337c0bf8eca935f26bc8964a259b6213fc6144a23901e2d441718b708c7715241aec20d0c750cde561833706b9287e0e1928103090cde3478acf066e0d0c5a9445388a615b417d8a1e94434a9c06e8684943f287c0e1814708a603ec50e91dd0cd24a249418c2a943f070c22980fb00f62876042801911490c6e0a38e07063509a621582690859270612d821c88a7021400c81c308a637bc1d949a3a7ae4fea4cbc21d0092028a4cac4b10966260e04293fa88a7114c4c1498580920872229c0fb028e0dbc44d80f90152021400c80ab02fa04740e1850f10ea01643c38e070c4214fc229498385f61bb24bacbd712c11eee2f890308deb0794a30808718e519163dd8c768be71bd4949453b80da16b437f85d1066e19cc29d86450be524f62e885ad032d14ee33986ff27fe20fc34b450786ce19e4283853a926f1c0c1b282e30c524ff4463493182fe167a3afcc15181a1d7c52f48639d1e4f5c1e64677804a005411786888b0b1a44747452b8ab238b4a6b89071c750b9e04281db84fe0e0410e4069927a409488c8069210e15bc7a28051010a15440eb84971a261cbc39b91f3102e4eb46a094a50b061614126911b0bd20b849e3827f21f242ac1c0823d220901a688c806904e209cc10c90f91e8a096c8558263127a40942958fbb03b608f411f91052236105433b82e7221e19a428b8da72925076e034825b1e8a086487c852b1f760814103826f215609340f0893d204a38546ea8759240220ac0ed8669221a01f444e859e8a5724f48128035215614ac15687610f6a36b48848413080e446c498823f0be207ca33bce1502fa167a0d2c551034a3752081c5511bbd03b63198ce880d3218c88c893d0cee3eec36a810302ae3d1449e90250072154440180ed0ec2003439a80688207218c49e86770daa02148829119204a3d1440187610eba1ed440e8dad2212010c20984110b76446c88a90ab0d26040a33bc08510c6441488c893d204a19dc5cd92b300fa42ac886823d0cc23d1449e9025047a15446ea87590eba480440e8ceb22361ca449b467792ca00fc88c81e1127a38540e181690cee21d40178077088e226c373811b221e19a45a290f90c92203a4b2c08501f237c2431d119127a409470a821921f2218c042896502fa00fc17392b3112201dc855889b047e443c334911b0c921054209851707c231824b2c085043243e47a2911903c224f48128fbb0a561d8439a878f221615eca268efd0ac64c8c0bc827f0db61bac1b189790bf1218e49e902522323d146ea87610e6a218c7dd878f22161bb4957857b289a1a4477e856325a605e418e88d690c744640fb8f45007e05f4192893d204a37543ac9201240a021404b92b300fa42ac886943f2af6076c431927c927b3d146a3893d221124a602889291a81258e042827e884f086c213493d842a421c4799118926f104c88448a78aa6229a498c58f0b1a436a493c6390451242e0ff8513272a2212474d3950c3a22143018c4891cf541c7e748e58d8a05dc8ed8ec891971c1c2fc48c5838612ea455c42b0ed60f5498c450b8db6142a450ce1f22b9227e02884968e7742c439d913a8b6715542d9486d8046158443648879dba3442421c5370a5e4e54421485b840e09fa42ac27f0fff098410e47fd83be09fc10a8d1e8faf0ca45aa47d1ab4e1af2003c00702051d4e4a1827e8ea30b44109474ba53a11923a3d23327d24e9239fc76d05ca17c432646f183ee1c740f08cdc8d074b3412346658ffa278a330ca2b0cca289c51580851346288c9cc8a2103821982332ca2d273e288a330ca2b01e228bc04289a3086a288c51293992a5a2884514862709362ecc1718675143919661418dea8c1718c4255866a8b6f087c0fb82528b4335ec30d44038cca100c2fc454ba7523a72115c58f0455151636e8b888a6b11c452e42cd83fe0b3428844e9989e126428e4497806a51f20f1c1e3106e125a265c0fb01f2078c01788c11c01114e08e80fb01f2070c0f184ca888714bc2a58123023a021400c839d0a6a03e407d84530886132e24b801d00fe05143a34453873a14d407c854b0a8a3aac2298729099613a22a2c54b28ba3dec1ce85350a62048c092817d1ed209040bf86c51eee1a4c56f8aeb2a964a8c2a245358a9614d42cfc123023a02146f4453587fa) (q (ReplayFast.packedGroup 6 0x19c4530836500da1e7c3ab85ed10f24d3207fc0c7267603fc6118c990e0610d46258c710f361d5426d8c91020f04ec6518aea81ff03fc0838dcf183d041e06380ff1b9e041c4848ac6820f03fc0638395086a0f0c3aa8dcf183503fe063805501e21e8c3d088351046041c1ca86fb086a0f0c3aa8c431836323c3cd8fe709b603fa1e1c08518da0f0c34bc4ef0f350e5664684ef0f36311a083c7a110461e9c3ce813b09c24c0c1f1842f020e1cc460f4107886a356c60b40c7a6760b1404289ab14160e5450184c32732279470980c7020d130e04289ee820f0214505810713550e560428a0709de1d543cd83c2820f021434b40c789c204ec0df937a80ab4cec162808500aa26ac5058a07137610641e193990f3627942778d5b14050156078933b058a01b450093990f36136c277805515062a045308a37150a29f42e88671126e19d45284055818e01b402a8c2319322ce46488435020e21e4979410798e254b4644813b013606f43d3819b020a19d45ea4055a4ce1bdc0788055191a306c64784351b9e31b43d187a12a5a20d441180ff9906189c39f8b8e80ab031c93386f70276015459a8c1f01360d1449a839501c203fc72a40c786ca0dac58e4055886a19c40de92670dee03c40368055166e2cb458e952d068a373c7498b310f3e17b447d405590f201546ad8c2080ab19c409d81bd00aa20fc94740558ba2026c33887770fde1cac3ab9263107a4c0c26186270c5255ec02a80c70f8e041a500d33b058a02146258a69188e0f0c3aa89fd9886242456949bba67602144fe8a0b0eaa280c33889bb140254b44f749bb810a281c4dd85d106d64cec50580f114121be416289ab00da189c3ab879f13de4e6434bcdcf13c9052e0a586968fbb1d3c3ee4225a6da0f6a0d1c2250826068a571c5551a250896042940e8447153c5ae41a38346109c11141a383460892567c55910b2225c2894ac3890a527255dcdbb0f56153c81842418482090c11e8fae84833e441208f7c926324c48694ab1815610b24e9c81d0e42487a32cc6592af2119c8db494da2f211b48bf42ff85fe16e2498c93104863382498d011048240da188d4e906211b262e8825882971b240a548ef8a92220428686c28ddf1bac377466f834619ba443ccd911dd21be35b886e8be701c42f946e98346167a31ac1a3126110c605888868043008421843178dd20c5a2a3c5470c691c2638489d289e70d4c279426780b2099a405c59925ad0e361c8838c8e3b09ec00c81f70e3a1c1c5ed465b807e025c0b981a30cb50db62a6880a86230db418846ef8dde25322a1c6d30a8510c60098430953b13d475243178c1a0c5a52bc1a31bd125ce0d189728c6b14e431a488f85f6223a3b4c5591a2d11ee3b4847a92d30cbc98e401b8036482a1fdc54907f625a24e9c67f13a5295633889f294a70da437c86290dad29362e7823694970bec3344a2f808e47ba497cb81138a28fc54f892f16f128b637f86fb18d128ae9c9821c90df3654437860504be3a22514d3ed24d105d63828175199528461548580927b1bec49e45e78b26179a1e4c3c915c926fe2f88900924331843808c0e806300c404b489f81e2140a402c23f21791f5611f8fac8fa7105444147238ab2172a331c02d190213745088c79086a32aa32cd579237d06963e99001034a3fa478789171f42198c0d28fe90fa640047ff8f0f0e46201492f87b70ec6079c401823f04863ec47f086591382227a391c7d320021f547f8858d034a3fa440285530e463ffa402c1a51fd200dc78747d59ffe1f4c80081a51fd23c3c3ea8917100a3e4a48bc0510aa6517244fd41f113e3f3a3eac7d3200206947f487d50e5208fc3438fb08fa706947f487d31e1e08547ff88f31f41201610a8fa08fa706947f48f930fa63f3c6dd85810f5a31dc14f920500d210547fd840d1fe2201497c83091f6215c406e8ff2900b565c9088fb10ae23fca3e9cf0f0cb23ffa0d2c1a51e1d06ae3e9929719a906960d288051ffd0696021934b1ffe069448b86591f9e06ac7c98413200208fc1218fb11fc22704a0f830900d20a7c4018b7d0eb60f543908e0d1fd9245e7ff812f0cb3086c10c87d51f2506960d58adb1ffe06947f683d51fea19647c9821b025d19666ea87d50aa21d6c39095bd04323f3a0d2cfff034a351c7c941ab8cb23ffc78784271f261f5410c8fcf1fd209cc0d58fb1283e160463b889f853e0c2403441ab8cb23c3c2138f931fd200dc0d590010bd2163c11f88a68cb319647d8889f1f2609cc039489f8356400413d86591f62010c2038ff10b1a01ec69e8f0f0bd224041218fe100563be41398237283e14dc1848fff13d217e43ea91cf043221741094659835640042c78f0f0bd2196410a8dbf1f2519667878d471f261f547ff41ab9e1e3ffc32c87d51f26086c0d5465984e609e47ff85f504f6006410a82191f26154432c8fed0af651344bc889f1fc2286c0e18efc913f09ec00c897906c605e473f46599ffe3c3c2f494ad101a1ee469d841b0cb1222640c822ba40208aa402c5f1082640023eacfa10ade1f5480094a5102a1cd40eb47d59f421bcc2098fe88de700d42a88eba8dc30a7c0344663842a3e4a32cc40d1fe1009e9198027264e389a31ac63512410ed63e1888908a1013690287b900a6106c02683b48a433a3c6b089bf1db9) (ReplayFast.packedGroup 6 0x2546131827e8d7b1b146da86bc9297178c13f4941a3fa234a49dd035034a24de15380688bc7178c7504935a4da069232cc6590349249e401803528cd23be7c7803b209d068e0d188ee924b068c56742018346080248bc1a312e90dbe0d1836e8b9f068c2e7486d834621b22d0c1a30b41242e0d1890a918b068c46249078346249a2a5c1a30a950b360d182cc8453068c1144275834609d247bc1a311ed132e0d184ca920b068c71b40cf8346033a041c1a3010523ee0d18e2291bf068c6be48cf83462bc244dc1a31cd10e3e0d1838e8537068c14d4177834605da43ec1a312a112f60d184bc90f3068c4f54873834621f2225c1a3089518fe0d1863e90af068c69b48118346354a406c1a318991f1e0d1895e8f0f068c67747578346336a38ec1a31a05166e0d1859a8e27068c4674639834618e236fc1a312c11aa60d188de8cfb068c553464f83461aa231dc1a312a917760d1889a8b3f068c4a545938346241a2a0c1a310e502fe0d180be8a4b068c29240098346002211dc1a3047512fe0d184be8a27068c289451183461442287c1a30a1d14360d1850c89db068c27644eb834613aa247c1a3091d12ee0d184ba8893068c22444478346111a20ec1a308390fbe0d183ee87cb068c1f243b783460eda15fc1a3057d0ace0d182b2819b068c06641ff834607fa0dcc1a30371123638984ef26710e661ef9416862f44748929027042e448a18ac3d5082d0c2e6dc93dd0a82322a147c07b051650dc4e0823684730a7c1568fb68357068c67d80251ba506261a380e9035503b607682fb19d103b617d80ec81b3036482440ed83461854382808500322ffc25984ab01da06240ff82b313d61a0433e864f0a3209fc2908239002a3672135c51904fd06265ff8085003222a44ca40ed97fe12c42598085003203b445493fa81db068c5ff86f113d6146410489628037006c28c8757034603b4179863319d218549688605010a006415f863a81db062496880ed28aa005c00f9463021a1e1c04280190f8e1cac6f840ed81da062600d8519073103b6968828f0c3e068c13585610a5e14b4076801b0a32114c50d848d0f0e4b441798633010a00643208af30e1a241473383e7246a12ac18a8ce51d1e06244c48b7b0fe2167c492426b80360bcc5eb84530f0e098c37486e5255e534c19040eda5a20a3c3c382f3010a006407685750b0e164c2ac854881db0bcc968828f04d6006c28c8787010a03b41f3426b9ae2569a076c70d15e5006e135880101da006a135c01b04d603b635b80ec84d7068c292857880374b4400d826b0ac6518c076426b8346006c0e6810d0f0e4b44042830b037225cc3e3401b821a1e1c96882f30c66021400d8453051e25041b1893b0dbe03b42ba80190d721854454871d0bbe490ca0b8416803704343c392d105e602141ad83590a02070c18b81a900b2006c35295a68037068c382863300320f9c15e826b00361774287431783461c1469b8317297503b617980ed0af220061b1845306b506261e481888f8f0684a2947578f0e1cfe0428af2873318cc3c382f3010a0e6457946d18dc61b42395c1a30386215a379c3af2a65185e17785888a574c8c5a544e7834614aa1f8c4b10c2d0f0e6868e5c84d34f5c2d18268853b3f740d5c3f11fb606ac7c18f07053a3f7c2aa83931fa202142f880430786375411f8fa7080e16ec7ea81570b1a1bcc406881510221ee4400881d19a216c47e9868f034a157c2638fd719ea139c22f83ad07aa3f62379c1ab1f063c1c1e18dd5053a3f7c11f8fa700f634f41c98fd107e2101c02180850b76220c3b588030be215540388e0d0a3e3bdc7e986411f321fdc10c95b125a614bc63b83d511d10f0e0d5829d1fbe3e0c2f8855507263f443ad87211c1a3bdc7e98f9907860f54a0c81a487e30e4c2088fd083573f7414e8fdf07263f4478386f303560f547e98e0d101a1ee466884071fa906ae14e8fdf0be20e4c7e8821b1f7a3c1c2a68fd90c9256f44068815102248143f6881d042a101c2088f991faa3f6c0d5858d000616c424f84dd07e11bce1c980491fa10e4e1c98f068aaf17c44d04393806e0a747ef925f07263e0c10a937d1f310e4e14e8fdf0aa63f746d687b70f5e1cdc39083930786075c7cc43c39fb20a747ef82191f7a17c4ade439383ce160414e8fdf078608fc7d3807b1a7a245c7cc825b0fee0e4c0d1853f0a5e086463b85130c390f3e11f8d7e87870a747ef85531bc61d843da882e853b3c1c2098fd11fba153c1e1829d24b10f0e10a88f31f310e561da944c853b3e0c1ca829d1f310e567c18dbb0f5e1c843d692050aae37ec1ce8df51f4e0e5443094ad0ace3f4c0308415081a3f6c7ea85712af63f5c20c8bf707c20f3a1cacfa7081a3f541bfc4352af50a763798f06820f3b6c54f8b61068228fa07fc1a31499031e154829d05563dfa02ad33b039e03c402a935509b613bc06380ff06fe308c64d8c910e02041a1bfc1cf00aa4d54277939f188603fc0e7805526aa136c9cf83950dfa0dfa1cac055273e031c604437f8276328c56940ff80aa4e7c1628a68818f09e402ac2c500aa4e64534883b09de031c99d8c4b13fa311a02ac0c700aa03c499d82c501fe2a0c5408a61150a1be421a81c114d229dc3cd92671fce1d5426d86db14f629f4313839506fe3a447384395950a)))) (q (q (ReplayFast.packedGroup 6 0x204e15781a48f9f00e412182af24051ef63c386ab083a28da3bfc3e1081e145a2b8cfab1f1a08fc7fc408b811601ec03b894a8a3f37c42dd8688883701442e9437f9026127a11ec77f109904460888fbf082604447df823d0abe069211ec1111f7e3f2c20384110836505a088cfcb0a9e147c7e68f05105e1eb490291f3047a04443de840d0ae23e941bf8fc28ae3085495f8f96847b04442f4851f1f9a3f2c7c087cf1b761eb48f987bd1f4a08f47de8581122610542b847bd9e0a4f1c6fa824d1a823e5a28fc1110be23f2a088c39d0a3e04447e5451f8a3e3e946fa8f971b363f2a28fc7bd1f0200f4414823f047a3f347de84151f962aec3d687af0b021c8428f86411b3e15c62b8893a90531ef43e7c7291f011ef67828fcb006e2a1c10a8f9682233f340888fbf0be208546cd8f9682233efc2f8854d1f0236ec3db87b10ec620741e78fa51e0a20a4088441b9f9a3f0c20b841b1f820f54097441b8be2106c3e787bd19a23c121aec085003214b429b835c8ae33f24902840d1f8650fc2b884b701ba3f12414cf810aa620bc3d78721007a3f2c10e85f10fee0db428f852f0a7e1a3c320861882233e047df8de30b0208fc0888fa48533071c4fe411198ee24ec015c30908fa01ec4b5853f14a60a649098857002e044405f802a904f334420d89030f791f0e2c8823f137d177e32b8aa10c2618542ef46d38da6225c7ac46d39e2a360c77f43b588a208341da42d58f860f4c2bb82d48d5b351c21345c38d461ab40ff42578272088412b45bd810a258493d92890b3d0b6e45f85bd0b8614e44928cca815f1dac05782da87470a04705414b8df60e8c41a814b0c9a211c369882887471bec41388450745279644b90728c6309cc4f242298dc618c41144aa7978a2dd45f6828300d12a0601a9558930f4bac281497f8386551a4aed3390969119e23381a4913b286c4f08336912f0ab40d24895840e0512421c11d0246111c00c86e90cb6016444e405d80b201720bfc17f08920094529880c84eb09d467645db9322261a1e0c61d0c660bc412742cd8706215a0ddc6b7010a06ea14ac657025d079667193d905ca2fea0ddc271052a37c41a98605052e0464579943705de087208cc60504e20a546f88297156a0d4c18492130d721abc19281e514ee27a455085db112e17642af841700fa0f049048b0d0232143c0dd82cd07b62b0c1f042cd85024cec4908b7b181e31141be87a30f0a29bc074897f05690a5630282711be20a62138c60503ca022413883570d5e1ae41aa8ce705320a54012801f02220b3438e889515420b444f492e510861002166c2710c0a0d5414c8017052a007c01286af0d4a0d5c0f2895d059a2a0444ac265112a3a0a4aec60504e20d5414a82990222007c01286af06ae1c744ae8aa105b2098c741922d0165257613883550c0a0a64012829502221c7452986b903ca25742af841694a7097411942718c0a09c414c814328c6070c485c501030922562ec80b28cdf0cec15a4271828e4dbc138852f03864b5c3738cec84e302249dc40f58d421aac13881ff097e1adc03886b509fe02140e1885d0bca09942098def0cde4aac07a93fa90bb02149e742718bfe156430e80898c2a022435086b700e209c42de88bb097d09c638280890d4209c435b8071014f029c0ff42718c2618541078270865709ec00c889684e302143a941c58026007450e40bd9dea27aa044c0890d4a185430980bd041e07142c9817d025d02f6044816f02f250dc3528705017a164c1f3859f043902f604483570c26185404280190179083e126832b0bbd071604486a50a26195432f85d501d905fe12f94e88113114c04440bd912e09fa044d437011205fc9b5808f94ee03b2044c8a305f602246af80710c2a1c1453b827f12a20824440890b025d022617d8613038a02f442b8271112a09c4044808f038a1954107885d0a8a05c40ea48958e0a2ffc944936b0c6605c42cf420f80e21854382865512160acc351820f112901b60368a528b5701b42d5419b80da066a36bc06d0dad2136036884c901301b44044aa18d5e1a940ff4a85a0e211c47c841e38386173c0f1456b8d0215aa3e8c7050fa12106420850a950703ec3954a81821a1caa53ec085136529ee6318a6f09c6311253bc4030e1a09ec00c86130c2a225c2fc450d82360484337440384f60064201850d14ee184c2de89258d42249236fc601097d14362018a770e1a195c286865f0ab209ec00c8613112e1b7a53bc525080529861a18c0e8807104c2fa8a610e1a08642014a61884e228a062c2ad018a119ca034a5187aa4d42002c54f055611c40ad8004949b08fc6ea46518486194251bc5590d56170411d85488a83150407d80aa94170b148fc47fb88a6186a3f4c7e90ff52606a6b85131c750c46042804a853708d4188848f0a6e14fc086898080bb0174105829a9413156429286ab1215281e14e8e5722f125364a6829c940723fc9114a01896619a24fec14706a206124f5d3d704fd279677e80a29377070c73f49ab85ea258a333c0a904fd18b63168666934306f41bd49958f5221aa4bac2f71a6525ce258851c92c309fc17c888f04390e661cc83dc92bf257c599939f1641257e4b18b2127322cca4aac5f106d915f60f38244867f0cfc19d834317290cfe575833f1541068e9b5857d0345) (ReplayFast.packedGroup 6 0x4c416280ad149602245d540ad81f203ec08e84b3095622540568521043a0e9c0f14225932a212a0bbc2c5026205dc105c4b316f505de34782c516d61bf4098845316b619cc1998085139603ec0e1928910d61e84411869909b63a349748a1c828b49ec1f74131828a04c40e1924707be099a0a2c843028905b65118bb505be0b945f14145826205b407d81c3043a28ac0a282670d5a03e407d808504fe351c05480ad07ba069c2ee41458c36552c2288049117a44f422791371eb2014ca2e413182da186c07d81c30262043caa59247090e089416c821d145622f40248d4a8263099c098820b01f603e40e1810d0af6021400c806111820fbc1cf92d282630d74133816d0c3603e407d8085043a28ac3568131028a0e7c13f414581f6284c29691f0826303e407d82c50386021409881450cce13b40bb89af19010d7613384cb023a13ec1ae820b028a0b4c98b83d30c6e016c73d420b81f203ec042801900c2082c96944fb8996047427d8895289913ee162808504ce132c1ea811d028a028c0f244cb84ce22c426584fb1a8e087227dc0f901f64b4c1cf944c89970f84133c2c5096a313c45888e4844b3a3c08780f901f6021400c80612b62082e0558a8282db021400c816d021a099c10582251505099e07d808514560b4c98b827110810896042801901f203ec05580a9038605b48ee84cb2a960d74969826704fe4dbc38384fb0a821f74112454181f2210499184491b5e024a265c0f901f60b1404280191de212d410588c1099615049b7858891cb22f4033416d83860214574811d11ca087444a827f0b8e09fc0b683bd0302280a0b6c02307de05ac0b64895810a006444a416d804609fc1f7870702da4e2a472cae9023a070c07c80fb010a1ab410a8a2b04fe342c05484ed11c92bae6a383e095d3070c0988187810a00646f7414581f203ec04280190156061c39540ad810a0064056814484d702141354acf8386021400c8de0958f1e3c94b94ac957712640974ab19e8e44848569129104e447a370c6e122911f7629887dc9087021442143cf8aaa0f3a368c6d90da1239e08581288d1312444734015802a1a224f7c35513dd09c607a8270950300f45404a698abe51fa041c1a9010523ee0d488fa8043007c01045478a62151a1aec2ef06b9146e30d851a895b014425643fb99620fea436c6eb1d65077e0ef886c94a70c94765438f8a7e0e3a514c037114d020e0ce808291f7067447d439f873e3aa249dc1a500d20a8449d46df8bfe1b7a3eec53f0c0a25ba3ddc7bb206511d63ee84749443060c3a349efa77609ec1388bac93d74b646e74341868209224dfc1cd2a8d084e137821290f7492c43d49a180f653da344c02500f61a224b6d50516d5259e08882af22550e4e15682a9072524b61698637100d215e1be92f110ad22d61be92f11a5922960df81c11349221e5b48b712a6228f2408d51100322ac2053c705014d1d4e04480fc85b7006416d8752849f14b429c862f049d1af635e83629017157c302832a84af1ddc3c882568e8304bc0f383d71eae090c7a386f1810a1d0235dc1c1099118ce6218a69188e312c4f786fb1341187e31988b484531c1474782290de256ca264c6fd099224b20e4c1c909fa06122f3c9e91ccd15d62158ab101a2331a066c071256601ec0b4817310a600bc449825d01990fde1fb8d3088cb0a745c982ad05424072168c1cd071601c420f86dd1ae649a404282d11149107e00a896685ab011409742d19b4e4fea15ec6050376187a13bc27727ae26aa13bc6b711a227aa0f0c27704de07842ba85e683c309bc10c821505a207842ad8e6b08c907860f0821908c9078613782d1289a08646af81e10e160b541a986bb0d4e0e0c15e8ebf102217042a48a53083d0b5610c88d085a30864105820d0b82179c16886a711a10b460f0870b03fe2514168855b05aa0f6c232ca2927f505060868e76819f033c4df83fd28ea086c092896d0a4a0502067c9bf0bee17d4092851702420ff44b6852515760e040b580cf06b6202c177888712b231145108464957704944df83fd12da149410d814184f20864ac68f6922ba36a48238141213926fe0928517010a0ff49fd93c5135525e61c08db287fb02141fe44fb8bea25e2207c40f09f60f8435d86b50b8e0dcc27dc0850d76102427d85c711a226fa529c40507b50dce042837293fb14cc53144bf897e32bc25a49bf9d2a4fea492c61b0349124615581a480cf019c7a843c181e24fea033d145124a451c2f883c100ce423410a902d092244fc2c687c3120242d4121807b04b6449411983090b0a44e46808cd089231a1c20384911b110f061e0913f080e0f821e0c925228e019c8468fc707be085481687c3216a1fdc12d853f289a0f048a4492580ce423410a902d0aa2244c2099131006a37d485a8dad0f5a1edc3d787b9240a1cdc390946d227256c420c957b081a44fa489c41307c1019e4928913228e26fc033841322622a1c6d684350f5a47cc9028d412af609349e390b4937f00dc4df406780a2019c48991470e6e1edc6d689bf882644c2492d13f081a44fc2b79147294a20543da84071b5a44c2489c1f7043a15bca5288150f6a36b46a391308f973cc43e58ec2920700f471e48bf807600e476048578e021bf465c44d1880e1342422c467237920a6832823f21b9)) (q (ReplayFast.packedGroup 6 0xb6a21cc2f5010a10e413f93c527f5139e8ea868488734cec273843889d310d461c443988260bd499d84388997049428a44bf8ade088a21cc2c506c6286c8ae821b043210e47b494bf213912de257877e894f10746bc448f8d1e2492114c5ed2995081e38288ae82d3250c27f80890e0a05a49fd85010ad609fc97285e527ae08241038219045105a628085c702d1121e17d84ab17f110ce025893e810f073c25293ee80ff01fc043843288eb086c13c811b08ea070c2098487058a0bec17780850032123c25387d31bde033a253c5c70b8a16fc162808500320d6c1868def097e064a247c1a50bd201a45bd88bf1bda321c7a082a704322474805448788ea0bec07a86df275d11d62e385f705f611d42fa863a88eb17d4177811b04f2086c1b18085082a37c499c87c510bd046e09080850096046a142c48f050a03fa228c7152459113e40291528857101c215426780964aca0dfcc13068a29ca0afc51d18c50526078815f0a4e05220afc0f102be30546348a750e02058609d84df19462b7a0afc1bf01e2021426e815f2a0238a41a281610d7627c20b0c9eb1bf9057e338815f14be29cc5358627005221fc947415f810a057c6fe81610ff2304c4fc87a90dfa0d1443541bf894a3b3c36d95c882c3309464e415f981606fc1a284c88293021492b8ca10932057c338814913e2314c53581bd0df204ec0b08b76829319c421e844f031e04ec53986f90c4e00a42408a3f2b3e1f7c13388310292293a227c43d0ce248fc3f987ef0fc220fc1cd844f14e6293c37c82672b3d113e21e923f0fe61fe43a787db010a28ec4e28163153d057e24c808513f6315453a843d037a04ec5c080e902bd099e25b937f04f20c949478c6514e616b4133441b98a2316464e8c64878714bc29f85971a61064e0258192874f098ca2643a380e2383a16ac2d527250cce254845881fb034402580fc83a315643b485ca81232b6c1d18b0115f203c457f82c50cc22b9c1998aef27321e6c0e884ef01210e8e99d8af8872f0f0c65e438d8e22073413785bc86672b9c57c8ca1066603c457f4333959602144da82c50cc206f41c68b0103a2138c6e787a309921e1457a8333154a0d8c07482e507460ad21c6c4a52b990d761a98e84866719845808acb0dfa06fc55f88d915490c6e1c1827e85b70f6c145c55b080a10bc215828b29ae0eac2518019085a21743768a2f0ae90a2e1ed855b072d0a0e3448e0283bb15743e3407790760a0c92b84af00921294162808524d209e419281d30e2e502c2778df1156a102ca1b80411d02115c448806f00ee111c72f86e71ad20e341378215119e0694034863303ba030cab392bb0066106a141d257058a1ba2133cadf15aa2b745698c9d15ad08d6025938e82bf11d40af41e3808626844488322838b02140ce81a714ae4aba0c0c0850242046e08d8a5681070b1456481c5043e0b140c08c2f0386012c73f8bc10c52078c5b5883901064eec5f49291283e0cbc9878273185230b4a19896911164c1c3ca85eb106a1932041c08312d6242a0f1c2c51862071410f81c3009639fc5e08181185e30741338b6b0292078c41988230469078e6178c311782052430d8833034a1dc40f1426789324fbc96441e396d60d2412282a700d213dc3a341c5858a060461781c3009639fc5e08629038a1bb498c82dd09322dac0f1936f1862479c41988231592307411a8e991442256211acc31185224ac33888da83c70b1456482c5009607143768181185e070c73f8bc116d62fa42538c312632126416e8629065e078c61384a9181d078e5f48b6b020a25b43c687890fc61e4c24093a3087628920e2c2c50386012c73f8bc1030230bc0428019011a02546f78ac9169221c438e80cf17d22dac253832f050630c410d88fd01ea1b520c0c2c5181e05de02583d882d30224501411d838227d207dd159212612b47ad40f983864fbc62740cf8766226a025c0f9284a012a056c5e91239012e02580ad01f6171c06740fb82d205f405688ff177a012c17a82ef04e6047418d833701f20bec30d89e9024a03ec0e18085003208040558ddb011a0024a4383df09d245e208ec17d0096046c177812501f203ec0e181e3091e14fc0a38109063d02b602589ab009603e407d80a90a19012e056826f02ee012c056811d05a222c4756411d82ee012c0e1811d116208740a2944d0a5a533208ec0ad06a206040bb804b279a047430d80f9038622c4923821d27420514a26853907ba1d2c5534177809602b49e6811d0c3603e40e193631a8e14c40bb818106a2201c45892470e960f845534177815a351c1f082d080970214421804b043905ae49682d882630214570411d815a09e407c80fb058a070c04280190a32047425984ed01564fea08ec0ad0036146413781c31496093c0b540ad81f204c408e80ad1496070c04280fb17ae491c0e28d0b1382006412782c504e605dc75183de82ef14844d1411d82ee04c408e808517ae350c13f417782620474525808504ce0a2c00c88591a8905ae0b583ef177d0476042813104ce0474229801b06b605dc6858843043905de5a286ad04fd0476098808502ee047411a84b31702099e0448ce905b6210211ac11d02ee04c422981c31496093ca31808925a22d44145814516162d7c554833706b608d4110907b21520aec856411d82ee) (q (ReplayFast.packedGroup 6 0x7f41fe9129208607bc01f8581053e44048c1852504e247da0f7c3fd22520e4c2c04115822a101c0fe90430aaa08dc7b2803504ea07bc3ae881d22d648743b087350eb2481484c8051010a214438d8435053a55ec13390c884eb08dc0fe8f65213201448218555006a02144ce805904ce07c414e87610e6a1c6a11bc115046e07f40428275133a268403d825b04fd09d608a8043046e021413a807b04b616ec13fc0bf082209fc14c823284eb07f482185551eca00d40f7875d103a1d8439a8759022a43249028f65080e45acabd921d086a000208ac1fd022908de0fe8415230208dc08ac11522b108de11b8f6503fa10548c085e9208609cc13a90c9057326746c54275810a0e244d04237882a46047b28273046e16342c7916b0b46432211bc415230207f482185e91202267469f807b1a0e29946a1852f129e460a0fecd4703fa36dc8c041fda2b208547b28553297e426208ad0430e52160402c899c817f0214133405980f6410c0fe803f023644a414f91012306214c47d91df022a02fc959865b04e24b5c02c861f1cf107f6821829d156e0ab447d9129230618140fe8e87017d07f61569129230607f496b8757272907f669f807b0b4e09d41c381fd10ce08dc13f85930c7907f613a811b053a1554126825b21320ae4208817b22b237c4a898f6503fa1cb441742b984ea01ec15c915929ee157c13893c2857345ec2388d1b0f5a47cc0fe9513038637c20fecf65057207f23fec4711ba1179e20a85e68e9f2b24398cafb168e1e8c41a813d15650a6e0e6829a8dcf06ec30d46cf882a350a31ec8cb1cf117fe20a88fe8bef105491645c780f639e468345c59aaa1d3c9dc4577803224549848ab480bb05cc02e4515883253c20efd39503bd12362ff841d15420e141ad441b945a106c37c8c1304f2319220dcc1504f2319a1cac3d1072a293c1628bc687a329c41628c5e872b136c96d8a6f009626ea16cc6730d9506fe55782dd117a39d40e782c50a8206fc10282d3010a097c16c83950cca0b9461e82e513f210d463243958162358447d86e685b3021412f93d71599097e55782dd117a0e54ae08d6302c2302416281cf091a4e140a48c0c837f3a3c1e88577262d05860b08c6102c20b945bd4161a67602141628c2502c20b944fc8c6914e607046e787a70e9a0b14539805504be49ac62d4161810a4cec0b081bf13f1058616e88bd26760b146128055084e1c0416282d914ea106c0b08c5c8837021424687551a510b6602a82c5039e021416c84db09c613749aa8a6d0eaa396216cc0550e0207041be87a110461e7c3bb87a3106a0b1494784c90d3a1b3436785a705b21b6c31e93392b9213bc24c864b0be229b44f4841a85b3043474882d903ee20f45814427810a27120dfc1c1058a31a40df8a730dfa0df43d0882304be1cc462d425f810a12343aa899282eb5234213841507fa1adc2e0808500e21a84468827f02ea170435b80710d6a1aac4ae8caf0d4218e420a83fd267623449ba8e8312a209fc12f86030ffa0872213c3df082a1ad428a8983082a09de0428276882b109c1ca440384f2303a1cac27908260e542068d2b082a100c2e3827b07fa028c13981f70bee4ce42e28921181e27d4435879f0eee38ca08ec11d031520fe0de81c114bd20e652a89fa906714e41068620900f0b14402c04b12fd1b4604d809d163d17d603094f08b8b171463145bf89524b4a1cac42707fa0e5474780a307fa0e547478984872b0e542df45c594c22b622dfc3fd132d0e562e28394884f104c21382730bee17d42df85c504f600641fe80a307b639ac2bd88b6872b15ec1fe85f50bee09cc1ca44658dca1b7437583fd043a098c47b41e18d224b4a0edc27f03c2076a1e0c3fd025d0c7e19283370da20c7a1d6c08512c10a961fe821c818f11940638111055e0a9480d424f82120484091824f022e19a2127c109024604840e181a109f6276c8fc8bd707be093c1e984070ed5042617d810907b20eb4023810902ee0f921d6c109096628c2084c04302124b441d6804926a214b433484ab0b0e02141e0886304391fe604283c082131da417d86ed0252042c08484ab096602141e084071cbd04266628a4b0c0a04223f7d057202e263480347dd8272066a3edc6291011118e231906c815b348440992b71a42225c95d848b07fa04cc04295671502564405681da8a97286c0a38336845f08bc2a547d3843e09223e5c07b0b6702145cd43bf8a9a47ec2d940d381a60efc94e47c580961ba23cac06107bd1e3627785168f1302142dd477f92ca48923b4c04701f91d3e6a1880b1c11128e04284a28e9739e43ab828e8e4b1e1c2ac89808e2b230c81946df855a0a7c7dc46998d6e1492344c7350cd90c060ff830109ad0176066805d0439199e1578f1e8c0314fc30086051cc10ace45482b28c9b3d8c84b917d15c6410230cc6191b92180418f463b838226ca31bcf1904863db2120c241053918ce03e8e808bd71f2c08845dd917e3e122e9cf09054e3ce22dec0530ba516267798f348aeb1c7443986c48ad7136c97d4541a3f2239a0c2c0f1030a3112290c72525f212942d18b0c871b0154649418585f212cc00d838c8287025405885e5073e1dac0a1840b030914361dc847587ea2dfa21cc04b15ed0ff621c83fd08e910e61fe843889f7012c51744ed8772) (ReplayFast.packedGroup 6 0x156430281d1041e4f1a064cf5b007a034c08a85f10aae497c79287af0f62096c390881d2652162c064868f1ace190473c8f6881a704540f38f2b01a63d6c01e81171ece26642f8858f114d045e1fe84151e8e160414f83931ed23cdc01f94630f0e02144f08d5681a7034c2098f6681a73cac0f3899f0b1e3da408a85510be216d44108763266e4a540218f5d053a294404140cd807a52ca041c11b022a104c038855f0822101c02381170732034c041868f019a44ac8be917722da45cc324845f0972127c3f39205051e50fc86540cd81061a3c20881171a16045420980bb03de01c42af8407008e0e6406985f104a603348b3916922ca1924ade845f06fd033608a80710abe10442038047022e0e6406984131a1607bc041868f04a6057c2f880bb0f860a3c06690c50eb61c84ade42539e8e44843e1828f2159020e208811700e2157c20380470732034c209825323a2019c893912308be0e34041827484a7104408b80710abe101c023839901a6104c08a825322fa45dc8b691730c92117c25c849f0fd21392129c1150826342c05d80cd042317c43ae89d30eb506ce3fb821c819b04542088413022e01c42af8407007e0e64069815f1a1607bc04282dd1006293414f821d0f2a033485480d127861d4c9dc415f85ba3d847b18f671ebe19242f8845f071a570c2f38c94827f0a7415680392aae1d6c39087610fda14d47b48f5b0086045414e8e0d1eba29447b0846d0c92127a08cc2151e49041e032810704f6020c20a88ff08222ad438385f70cf9041e28080838e0e09ec20a85f700ca23fc4658a0304f21b0c2eb811901062ad41ac81e329e1020e03284150e0e23fc361827302be08644f48de705ba09ec00c88cb0efe0c9413c94d3020e04fc0468095060e05e449f890d0932020c0d3c70117b1057e20a870700ca23fc361827b0032232c501877f023209e413994d30d5a27a45e188d706b2069c0f182d71cd5041e9868106827f105453b88ff241503e608684388143357420b40658d5a09cc050806504f64d3c4fa8403269e04fc13d81b306ea097c19284d70f3e1ddc3d1883501f2057c631934f082a100c38389ef245a2b645bd8c45042204f41818617178d057e0e1934f082a06cc2f4894904f612640af8707119648b4627816f1bde33f428740f980964d3c09f8157064a06cc129849901f1094e13d81b308060dd412f84d70f42208c3d188350bd24b7409e8394827f06cc1628c6080cb028413d81b308060dd412f832509ae1e9c3a687a30f0a0d8c1ac81b308060dd412f933b14de2dec622813f01d22b6462b866f09ea0a04032410786c64e144a0819d0376235a050c40306ea1054050958d020e13444f7833b0fad02860d9840306ea097c20a85e9022a09640508989023608644cc829d0bb600cc48e80bb8aa2153482240a184f606cc201837504be135c3d0877104b2045410f80a1049209142a680bb080609ec20a81b306ea097c26b879f0eee26e49b289ed2b8227d205dc21f04f606cc201837504be135c3cf87770f4e1ce408a85e90382095404d80bb0996094a12ad32929a6095404c831d0da1095620181b316521c0420a811506ea097c2f48eb724aa232c10c8e792139028699494d3043e09ec0d9840306ea097c26b879f0eee105408a85e9204e08747a38551006a07dc0508b291606232c73c8e8b165502861298255013602842b48eec89af2d641bb81c113f1096608a81b308060dd412f827b13622b7454a81c10e022d1c04d879f1d6e1ddc12c821d0b6e135a12cc415022a17a408d8219053a00cc12c904503de401411b903684b315446ea84ad0eb6096439085690b05135e20a85e9204e44ac856858f0f8628a489084072239134654f8375082a5634083832713de2ae2265c0351239106e41f82c5181d100e201841b04f22d840d9825f18122b14ac6934f14be0d8c08a851b0312049428e441b84f20f4699d8c0e836717a44a481b305f6012c5e141b392e606cc13c958d0e1a0d8c08a82fb070e19ac5bd8c4515b229bc3748188870f10544f4437b852e24ea0d9c279181e09ec0b48a6f04f209ec0b4837b082a315c6228d430baa2dec16e81b286f71054139870d0d3e19fc27a8615177a0af40328358810f021c0788c5e82a71c44305408798be2df40a98c11010a27dc6328087071a08446de8c5082a7317ca05826f02a629c462f808513ee06f40439269064a0dd4633836108360dec62c84ef0a4106063bf811082a70b14402808798be0b145388181010e0e0460883fd05ba0e344a48b7d06c60d640d98c5909e21c240a992f90376177c2d188d6810f06040438299858a51d2043c4ff14e22df416e838d053230440d98c5909e2132c0438e4713ed021e6328c11071a2df4108808718a10a661c0818187a22df40c08347012106065be8157071a03a40c0829c84ff4eec1aa82710d8908de2f88a8683fb012c95541ef83de08dc08a85f103fa0f7c02185a7207e01c420890410752411c203827f071a11b422f829d01a640f213fc407207607f481f904107be010c03888ff2b86299413f80d3207a134422f8b6e81a7180c069427f943e4a0426b830a84eb0e34ae18c96846f506482341fd8826411420380431e2e04540fe8a51208d07f62f8903b207221a47588cd083df104c8224115810a04548c0841322b2))))) (q (q (q (ReplayFast.packedGroup 6 0x34414b8415054a182414988370f320f3438985f288a3105466143dd881e17f2068c0d107810f361fe84151382258a1e1c3fd082a087491d873e834310541fe81a101624a7c4b14333882a260a0cbc5d118c62fc437d819685bf105439242db85b60f0c39142b585ae019a13dc4150b96535c4b841b3863a2c9c62b8bf1013e2b620ccc4150c261a8440e827680b31cfc428400189a2088c1a4800100b209e4129836310021bf41bc804b08fa1e8c41a82ef04f604f424c819905ad016602c800109a2088c1a4847d0df209e4129836306f203e402587a304f620d455d813c80b3000413c8800800300042688223069210542f49185225a16bc10d904703d208fc866821911020162000c415056a390c6b98253000239e435681b313110ade0f79036856b09e41b187fb06b5000626882df066619041ba831d096604bc033817701c20964299833d00ae04541bb80010f461ccc39b87850f161fac40b82b5056e127438f8281058e4b4413d4333866604bc259831c86670ccc16fc2df003609ea199c32506ea012c12c853301c20ddc3d187850666505415b433383ee012c07083250f0a1e2c15a828125a209ec1638307090e0d8a18fc33706b60a72155c12f049e0f72051c9cf273e21bc20a85d913d223fc228831f025e1bb4957922f2b960f5405186310386261c13986ad079a2ec41b1932314360ccc14e84d50616455c8b782ab29110c7e43e841508a217642fc939f10de17a417786ad043233e4438887f1762159444581570a0a22142a5831f246617740d286231122559c3338b9091232474028945d233d188e84f8623214114162f4886f082a114467c8bb111160f6c08f835b0a0a109493c48858bba2212445c5dd06c6286c442c1151103015c48e909c90ff21bc2ec8407115521f6437931907c2101c77d4871877638ba437c04b1add21a60e682f5248d1996162836285571994434902f05564102434c2af055a449a332cfe31f1a0e4c08845e3838209620d1c545034517764818a810bb9032638e85e311320f4a042c0850cc9006600c80c883c702140f1427f810a09fa41cc0851071219e042894a83b702140ed411d810a047242dc08515990c7e00c831e8aef02142bb4859803225ba31dc0850c750ace00c82b28c67021431943c380320f0a42ac0851c8113b604284ec82d302140b44853810a381218dc08506350b6e04282da90a30214499428b810a0a2a425c0851149079604281e48887021422140a78032029a20fc019083d0fde00c83f6908702144d04841810a27f228fc0850a3d1ef600c87bc8bbf00642ef483f803221c2138c08504e120de0428950834700640d1481d803228da402c0191411200e0428e448e57006439541ab810a06aa3fbc01916910e5e00c83968fdb02144974031810a00c23f4c019122d1f9e04294f686df00641b747dd810a21523ebc01911d11efe00c89068f6300646654799810a216a3cac085295d1e0600c8cc68ed3021474f475d810a275a3abc08517f51d4e00c8ea68e9300646664739810a3962396c0191c9d1c6e0428d288157006405544938032124a38ac08510f91c3600c8cae8e1302146f84707810a295a26cc01909b11b7e04289a68897006422546d1803234c2337c085156919ae0428c808cc70214671465b8032251231ec08514f100b6042802c8c73006431c461f80321d2230bc0851d01182e04294e68bf702144484533810a14ca287c0850a1d0fae00c83ea8bef006446443ed810a0fb20a8c01902a1179e00c88ba8baf006445445d5810a4b922ddc0190f7d16de0428ef88b3302144c94581810a4f622b4c0191109152600c88808a43006441b4097810a025a059c0850165146e04289b689e302144e344e5810a274226bc0851385134604289ca805f006401744cb810a277225fc0190a91127e04289bc88fb021450b444f810a278a201c08513f50e6604289d4872b02144d8437f810a27ca1b3c08513710c7604289f4860f02145064303810a283a16bc0851b210aee0428a14851302144e6427b810a276213ac08513f1099e0428a0484bf02144d24259810a26b212ac0851351094e04289e68447021450c41d1810a272200cc085003106b63cc920e82bf113c81a413f8ed2474a08cc3670fb9034e48786df0e29032e60782df178d03263c3886f146d030e2388d6480bb16b4038405781a63d6c08a805700ba3c5c10a8f251ed22a1c6858dfa80e301940434057822a17c47b3841301923cdc08a85f11ece0ff47a3805d1e2e085479282bb0ade046414e82a10aba030c2f480711eb6153c6fd82231ed21eac32087870f5a47cc3c080570512032c7ae85fb1ebe28dca1a411980ba3c5c6858f688193017478b8311022a03247b380d31eb637ec08bc05d1e2e08dc08c40d380ba351c78b40c988263d6c6fd81150192104c7ad805d1e2e12fc08c40c980ba3c5c2ae864127723da202ec0d30192104c02e8085022a154469f89a1020e099c2088d4302ae0a747b18f690abe50d47af88e3054e253c79b405d80ba021406980c9082601ec4d0840704ce10444418f63035a3da408b847d0a7e1d5c9b64117828e09fc97c81c90cc501767a381e7010a034c06484131ece2704208804313423d8c1c4805d027d032606980711eb603247b383fd082a16647a38581053e0e4c7b48f3723be) (ReplayFast.packedGroup 6 0x10bc20280e1014e0ff473a840f028a22f41b84145803203846224141803200740a086b71d09050600c801d01ea170407085c902260f142a483c70e161efc068848507fa103c2118de50852357c25f84890e1a0f743608611070620340dc807902a9044e00c801d0b920ff420780f5082a4f5c13b89630e16044c1d181a11ad9044e1fe8019003a105407a93d712c609dc1ee82030e16357c6d085c10b921c3406886a70e260e0c2dd81130526151c0aa859f0956006400e841512c603842e483fd054a4d8c4df40e181ea034420a83b9028a13b200ec0f5082a02bc1dc82da80330ff400c80f501c20074376827a823b034420a8513179900760b0801981ea105400c93c512c5006606883fd0032357c374401981ea006435b85c907fa103c00e86ed023a0e0c2fe85630976226c3c0840d0ed5047607a8019023a17241fe80d10dda0e5cae5840f0d6e2b3c95784b302821a9c35885c1082a258c1ac85e511ba196c1db860711ea096c02f8b90828310541ea828a823b0ff40e9801880bf069403482a1226e42449f58f58803303d402f801901a1017e2e485c107fa06643d84019896a03d40d085c90b8210541fe837309aa0e5c0a28019083a181493f8859074e23442ea405b8a66050200fc7011965007600f8175003a016c20a958919860ff407a926112c64ac46db838b023a06741f5405b8cfe034407a84d507ea372c3608de5029a527200ec01f031206d400e92fb06c21054ac48cc3012a05bc9c983eb0239007620a958907a6004c00e805f00b61c7404b41b5803e05d40c483db082a330c202855b1c5a4f520c4c3fd01ea4d040e28dca82eb0ff40c481b502ea0b420dac3fd036a074e35b85c10b921ec425a80d0836b007c20a8cc3036a16542cb93d4836b105400f83fd0b96157410e8e8f08ea0cca0c4c0af082a258c0c483f501e9062654e843101e905d628c84b48283178c420401f8282005c9c984f50282007c6c3811c828305d427a841519864a74ac4840907fa062416f92af028213620c4c3c102eb13d4070401f881213d420a9589002e007c39681618ab205062ae811d81c20344057841506e6103407a83fd043a5624217831b1df9038605780d10966034405784151c761dfc1b940af81ea034420a83fd0b4e0474070926910761c5c0e9958919860c9426d84fd09de10246c6842f015e058437581dd010e05d40a08a0b043a129402a8e5f03ee3a3c04c814915ae31745928e2527221b220a0c41307fa24ec06e80550282514c05641758fda203a0b0c0f501c2105408e95891076102465091e0815f161c05740e181a21054392811d01ea10541fe958901c21c442bc85872b66218c8f085971bba172a070c11d02c20e1420a8cc301ea03441fe80e10aba172ca6b8e2d04f60fdc1c783b50369038608e826f02c20e0c20a958907fa087477e81f7082a021c6318b7b15b20d2407a80e10096318c1b08b27063a174441e8a6f0efa24243a68c570ad605920b0c41518c62dec56c83491986562408e841307fa14148ae8f69022a23cc84e826f042a1acc08681cd08721c1c63b411d81a205840ba8b7b082a330424c85a7181e318c0c4811d0caa31820c4c4150ab21f1a0bac16102ea186a0b0c16100aa31120b0c0f50b4e05842138b8116f62d840e0875516f21374ac68e9282c303440b081890962349420a80870b4e29ec6078c630e061a74112831c83130ff40bbc04b159d05860b08415010e28b407a85a7182a113c607841b0eaa3034acf88490e9a0b14692926b14bd05860b0817707fa201a0bbc3fd1a4a0d8c89640f5882a0ff407a817710b606242cc861b03b608ec38d8e8b010908ee0ed841502ee260c07a866483b710540bb898301a2015407a84a5058a20ecac484ef0796021c0a484e906fd062620a87f902ef034425980f5082a05dc0c480d10b4e12bc3358131005a160431e834909c61db407488490e9a05920bbc18901ea1054661841301a20ff46b88177058a012c0e184a90cd600b4247837303b6247c24584f708a9076e0f282a1070a0d441e180688313105406884af0cc503d6068841501ea198c257885a81eb4cec20a813103b61adc07a863d068e045411d8d0b031200b211dc1db0d42034420a84651009076e1e68db70a0a034424e86a7082a260c26a85c10b920ff411d846503b6087431c825b1cc914161fe82831d56474a26ac4150d561ac41b943cd879a10544c180d1093a0dcc30286a110390f361fe840f0b921704a5586b10d4e0f3424ec415291a260a1e6c415082608ec25f948b076e1194755860700590f0e13781aa85ab39fc4154175896203420a2c55902ea0b7a068c91301a20f3420a896324ae2dea068c3c3079a0b541fe80d1082a474c4b1821d06360e140a244878dc241b20a2c3fd082a49ec91d859f197605121e6c91307fa0f0c4e0826f07fa0b5406883cd23a624ec225d27b144d0f36334880f24f604bc0258a5311ae22b216ac6990a4a0b541fe88d085ab104c1f083fd05aa14942ac83fd0b821fa41e68415037e258a1e6c4150a4a1adc07a80d1079a072c4b195970d421aac1fe85c10d6e03d42ac840d0cde2ac42258d0f0f7d0f362e083fd20922704a6c40d181a20f0e1fe82d481a30f0c06882972a260a4c1e6841519860f761fe83dc879b0f0c06883fd052e04bc228803f0786)) (q (ReplayFast.packedGroup 6 0x46c0c081330d5a17a47c788ef018641bc205905b0b1a28a478d40c38d5a17a423880c31b8e162c6f99016830304cc20a86ad1762041c0c082791e3606dc08d8f8f06c6055c43b90691aaa41da0dbc6ad030209cc083899d26521d2c83b4181848608fc08a811b036e3eb41398180836f090c08a823f026610543568bb1020e09cc0c0827912320d8c0ab887721be35548744181898a01ec08d81330d5a041c99494f304660c240918c8714ba333c13c928c82671ab40838415233a413c0998243047e045486882731a7e13149948123233d04ce356904f082a2ec409988210ec64a5408d8fe4826710548ce86ad176217a46bf921d21a236ac8c641238b2639e2090d41d057e50c2047c6ad0439011e25493b0804706dc023855f011e012c4c1812307be04cc09094a90e2a008c1f287d7249504ce4c1812307be06dc685821d25a604cc0c04123824a048c0db80471a16012c1f287ff0e2906de68589831ad60f841ed85bf0439023e04789828303093c2af9395092504ce27d83e080732e44a9a8a06804f1b54013881308c606da013c13308b2009c28e80d10302461401c838c830325342088b8a82671b5463b82ef246604549428387140e0e3406885f1230900e62f88114804f1b5463b803903ea00e45038c7703020bc48bf807f0032009c14e86d5082204cc103915c804f1b54281802707ea00b2103c15708a61734060829283eb01fc26d81f52552220c17881c3019d07d626d830b05e61d1a0c0c27b0073246c5039047190a00648c2829d1ce645d423c91630072155464a8c4f05ae04542f88647071a028c13c8c6f25a6307404e909d123a3ada0b9c909187103360488ad1086a0e52052c0cd1e9205cc02180a482e705cc3788180814b05cc0c082071e2a03347a484131eae3d540888039014a1a3c7ac84c5080e34fc7a681f30e82144c30d41f38a9a509a052c0cd1e92104c7ab80a50b1a101c7a640a5840e3c540668f4908263d5c7aa85f10a9a16c44108763252a02943a08f5914a23d2a0c0c173030203347a48413040e0f5c78a8f571e52163c01c8f590abe3d542f881f3054e024479a880b0d9e4ee20b9cf59019a3d242098f5704d63d341068f5300ae010c0b981110f9e07d478a4173819a3d24209820d04d63d5c7aa85f10a9a3d347a980570d260c4478a824302e63ca417f85890b7105ce3e5809102e6041c9aa8afc84d703342038f48841b03342088f48840f03346a38f48819b081c0668f57044a02ba103c0cd1eae4cec00c40cd841a0c4478a820700ae090c6e8820d06223c54103805704860e740664207841a0c446a885a70de23ca41eb8206841b0e7410682150222169c7a48f15051e090c1eb8057041a096ca0f83091e6a0a9c29a8f5904d63d4a147cf151e92044414787fd1ea50a3e7ac826b841a3d2414a8f49051e09ac7a7428f9c3a169c1068f490aa6044454d87b70ec6085478a865100ae1ae414780cc84d711a4230826b02210a5610a8f550be20e3408385a71e2a3744147c28f07ad03367a48295019a3d4a14ac47108d60a2e08887c500cd03367aa8f49019a044499882af01d2015c0c18660819b0fb4205807b21660332135c63500cd08367918f551e9208741888d4f046d081e2c794b31ea9068e26d851682574c9447082c681db0acc1ec40e1808a2802065c4d7014e2db421a8b6b058a2d9451e8b63014e2d845b68b6b2a5a2d9c065880f0c4e1bfc3aa8b690936137c21e9267095e4cec3878b71110e19c4014879d0d2a3b5c2f68808819703c45b540a796d64e7c5b040898096070c0c3812a810f01143e895a70b0e029a03fc2fb008a03841034045808a0bdc044812f14ee032a022c08716ae011400c80870e0a01fc36182fb251101fe022808914ee04bc2ef8962808b29dc30986150caa0114550820f12c5011632f8019008a021c30a87050d860a2c04380190e0a1b0c340861506de151453b807f0cbe022402286130346083428880c70cc501fe00c8045010e184c30a87050bae03b432f88790a261a04135828b034601fc12d935e8517310410e426b81da011453b865f0caa0a2c3ee886681db15b4044ca7701121b8c0764089808a022417d821d010e2d5c00c91f90c26185438286c303764b4475f820f04de2704289844a811f093c5a740458c2a47c4022808f0caa0a52065c65501d9021e3098615054a021c2088b4e810f09ac35186b50d721c1416c83e70b2614640788b7b010e032c8e842d98c2618542dd87f884d71ae4309861505b2083c195826a85b31ae428c86150d461c140ff85e70c5e144c2c983e70d72184c04481cb01b208c416c927b25410b6614b86b3002e3672159c24f07c10a9619588d2836f06dc5f3418584f206120dbc327067a29620bac41502e904760db811c85430ce416c428b8c2a0aca13fc1a10ae909ee20a8e0884ef0f742674257895221a211dc1c10835054e17c8152844b12dc00c420383420ef20fbc1a1111907760d0834e83b710542fc41d3834209fa0dbc4150f0d06d60d083570e1649020d0c4ff00310666322893a83130ce40db41758bee0fea0b0c33504ad014e0298e2a82ab012c3fb4145882250643624141830e21ca089c7d51f1d03d61b1811481c303c400c401d86d21f6a00cc019003a172407a8113078a15240688485082a05044b185e50f7a) (q (ReplayFast.packedGroup 6 0x19aa0dbc0010cc5061e000863c805b00040164131800204c20c0c0010ba905de000898282eb00042c0415b8002258a099c0010e31048e0008a488243000463e411780023292083c001151903fe0008caa81d700045ee40dd80020aea06bc001051103060008ba68177000461640b380022eba053c0011679028e000898e813300044c5408f800232ca040c001196901be0008b4280cb00045d0404d80021c6a023c001049d00f60ab8709158500e644b9078804f055404b4011899a13aa001c0810165000613c8065273e019400083e1002210cc421841504e60e1c3568107000201941ef801108660d8c1fc92cf07c2028c2ff840700861c241d484110006286c2bb86030c1e0c2c0f08d930c99004600886ad00ca028c00083df25a6023c17d83e1020e17fc203811b25020224337836307a6104419085391336251c013803880230194051800107be0f8413989df1006210c03d8043107d000e0ba845a8003000403280a3011e011c000804300d217fc2038043082215dc356806507aa000c01e810700221054421804d0616469c82a91a30f86435a026c0430dd2210c38486ad00ca17fc20384110aee0f541ce8001007a041c20a80110942115c50d836322be458405d82b7053a0314558403d80021ab403280110bd20ebc00183db009a154401a803c809b010c0268069811a0552026c4070d5a00443f388430dd201bc034804d104e1cbc3c78f7c80d3004420a85e91f0e41742a68ac6807b52b434488148003019425986ad00060b7424c8065020e105413980110bd24e7c67c84a900d20bbc01e8ed105020264053833b01820ddc05c800081831e8c3c280c101ae247401980350561035e3d1878b26420b04a9f82c3031e2cec2a183028183069c5ef40a78c761d3a034c4990d5a019405181070bfe105413980110bd24e7c2598cf90952000c01e8ed100d20b74092812705de047c04c872705221b546d986a9043e0a142e780ff10aa1bdc2c58cd706f252b43d088150ee24cdc39a866d006a091204ccbab101e2d340d38bb3068618ea034c4150d5a0044768806500064e7c051810704e617a404793b103c201a41b18a1b03de474c493916280d3055c02581c312763bf45d58567091e160c03480332a42341201ec0650146307401e83e1082a2ec4083800304e600442f480a719f212a43e293b10bba0694056891d08b21d9a01ec065007a000c0838065183a0eac56485ff082a09cc20384110aee24ac04c8d2f265239e483991c7048645fa04cc10700ca30742ff8407075610442bb892b186253040838011082a17a4053861b091e27947688d7520e646cc8e380eb123a4534a1887c3043241fa001c11701ae000c083827300860264a699329283e076c297853f11da104423b80c10de20c247a08e8d1eed030699488ed00ae0e2406e80fd126a0cfc60e4099820e17fc0608003080e045c2ff8183020e530406b80651b660ea49e18d4d126a2e4436982dd030e1c7404c803d183a32543808eb704cd045e08380c281af4e7c03240c386c6286c02b400380ca030c9cf80028187019401ed49b0d9d000e00884150bd2035c0018f1d007a030c5438f26818701941f080a3008d000e06b806507b60f8420a8bb10146041c00885e90186000c08b823710c23c442b385f4822f02fc4814003882a2ec403280a3020e09cc00885e91e26163c08b8057133e2bf456485b5114e0cb440c80030455045e1b183db02de05f40bc85dd0012143c43088991831030e24c80110bd21ca401e80c30486045c1b181210c363cca090c41504e6168c93c40d780ca0f8424c84151762041c00885e91eda3c640618f2d082a09cc2d18f6b1e3200440328f6d00f60f6c1f08107062a0fb42ee81f30c6e015c93c8362818708fc2c78afd15f62b2431d8e53079e233440d862528f5030644e805680eb03f4097401184f2004403a810706c501d608a82790022041c50d4011802205da028c2a90149004620a85e9018604cc0838407008609cc2ff821b0aee09e4008905b236246d47b8805100963fbc03a81150242370c86c407584861a4c15781ec80a3416c42190d906c60ae2008c0c304f20864099821b04e6048c78d811b043641bc20a90750bfe101c0218577020e3e3c0198011022a1a4c028819d0bf6051c9aa9315133a2bf2028c21b1f1e41bc08a815b082a41d4349810700a2267499494d3112614bc367894f20ed014657e81c90cc1004610d900700a2076420a90750722010c08385b70242405c1b18075011a05e43f78009005e030400887c92af656ec20c84b90a1e035c8314123843617fc20a8273020e04cc2f481810b1a06dc7ba890105d64ca4a698123238906de0c0858d04f2041c2f481b7022a090c3e789011ca63c2c025897a836f060406182790bfe101c09980430aee105413981070bd204846fc897905fa06dc874855f0b8906de11f83cf00ea2222090c11b043617fc1c3810710864ca4a698121269e048c0fa4181818609e42ff84070266010c2bb821b070e105413981072386060442180bf29a64d3c36781b70242171c0facc871d1906de994852f10860e244a791c8830309e42ff81070302227408a4181882a439c0618219214604cc13c8407020e0d8c032898d23560c5404441338822030e20a8107018601941f08d552391030e0c081330e52) (ReplayFast.packedGroup 6 0x2a8a09fc35703ba1404101867b00024db420b413581fe2e4432081011732189c5cf86ff148e137c09a8bab027e213c28387f30bde4c0209fc0ff0196148c742413589be189c37f86410d1e00a430d85032b3e3b9c11440ff8dfe4cec09f814501fe03d45bb87550c4e2de409a80cb24ae244424c8a3f16ea37f401487f32b3e20d406740ff82920b140a28755027e4cec320861b00aa12bc3cd80d102da2e945cb8a450c4e126c6e791c10f4620d407f416da67619040b78b9d093651441ba933b0cea05b20b7c4db095e1aec1a28a43087a126ca2891b705ba3af41ff4145827e4cec21a8ac1171a2e140a284fd09de29045c38b83193a0d140a4d399019505163cd8ac0827f4cec21a813f15822e3422684a10196563c52081450f1a2e1a0a2cdcf0f42208c1a286710d962e0a09fd52d0eaa2de409a8ca1019504d699d80f506ea0b146128a3f09c21aea07fc5f1180d033e2f8864a8193086c73640a185a64c5c0dd92c080c707d400840598be20a2201dd44d04650086000861a80231abc2d04001800206d41ab81c70342102c0fb8545080e025402580a11d8a1d4a000c01108160002008c0bd040614040d08407012a008403e81b10e0a05e40b7815b07c20f6c00480cf019100062038021034200042b080588003008427f813109fe02f40108001012a09c4022807d080e056c0d0868f036e079401d83e107b6018c296852f035e10040088db0807704444ff80d319e200ec4aa40bd8a02074c948402182b6179401080bd01fe09c4205813527761a9494881ed03f903fe203815b0162068413f8565033e085402081811ac21bd49dd40bd82b6179405e83bb0a9203fc09ac15b0bca02f41dd8fe7008a09c420593bb252207b443d81fd0d5e123431f40ff82b602c413f807d012a1482067c20306ae056c192849909fe02c404384a9015705d40d381da810f01f40134063804a016620b807d00b214e429f8401199219bca784059808a1872012c02500b2021c026d33b0cc90096012804900b2101c0318411080e00940219351010e4cec02680ab01fe0b1425280550f1204d422c8935019e0ae207fc6d5052102ae09280aa819f138c0ec40ab804a010c9a880ab019e04fc14840cf98ee0a42055c40700b2018a043c059004a101c0bb8063885e056a02cc0250086018c04681c700b20e040be82c9282d01660318407004a104441d817700864d4402c80870ed606a411a4087838e05dc36e857308520fa4913821b00960ba4067885e80c7101c0128411107605dc217806300864d44384866f0fce210c2fd881101561d2472f86eb0dba1b94244828f088e1fc41c18321069645fa031c04326a210442098145088a0d5c6d387e6804b00946a383d500b2018c04392690262234415b408780c60f5401280591a8e056c4e084af07aa104c09882b7131201fc0f2406387aa009402c827301fe018c25783a9093204c40ed8087095212cc0d3817480c7086408d841100861b7428f88832552018c39540ff84de09ca043c411082606dc1a481c906be15142534059880e10442158da127ae10b436e87e702b6220c08d83e8804b351c1ea83a9080e010c012842b1b424f5c368859d050a08cc12894ec804b12bc6a383a9082204c401682b3004a0e043858357043a021c3bf81b7030e03a42548563034a168413181e0804b009420380430b6e12bc09882b30b5200b41928d470932076c25484b302ea069c10e8027046e023402d827b01fe045c0758f2f0f45009620380430b6e12bc09882b30b5200b41928d470752104c24c8059057a056c0ed84a909661f140ba81a71382009c012808d0292115c233882910890af6016841107021c2c1ab80870efe06dc0c380e904de07840d24059895e04c4159802d1a8e1044209805906ae1dfc0db8843030e03a42b84059895e04c41928d470822104c24c815b03b612a42598175034e08744e08287046e01641718eae834f0b7417781a6856712bc6a383d5080e0adc1c082b285770a9401642b9a1ca47148d4882723650ade1d48407008612bc15b802d0822104c15c807b011a1ba415281870ae203a40db42b98086009a15bc5e11b424f5c368859d04a239ba159c2dd0932056c21784a909660bbc0ed8281034e05d20a4c2bd11ad017602e80f598c603c41598c1501ea31a41728b8081eb03d41598c1518c60b142018071118e1e8c3f0804d01e231a402a875518ba36f462a849b087a189c23f83af029103d615b82b318c60b1461280f4856f0adc59582b3182a100c03882dd118e1e843b88c63058a29d410c8adf086a30fc6b0821f0be20d0215bc2b10567318c17a9269058a29d45c082b31896186c074877f03490ace0788c62856309340ad42ab9aaa18ac30d42a5830e138c0e44023881610bc35c8e8502b500060008022819b000406640598002016200fc001003d0a5600082aa81db0004076408580020212084c00102110a46000885a851f0004180428980020e32142c00109450246000809083cb00040f242818002110a13dc001116909e60008856811700040454273800226aa135c00110b902f600080bc849f000441b424380020eb20d5c001035508de000873e84670004173422b80021f72106c0010f31081e000879483eb0004a8f41ed80021da20f0c0011209076e000875683b3000439c41c98002)))) (q (q (ReplayFast.packedGroup 6 0x96c005800f04c2035c4ac8039002e000c20b8d090d7212842814039843200de04b812e80170864007800b012e0854017807728aa502438484951a9100be063802880170854007801702b6096c017899913122ec449882090ffe08dc106800324b25174417800b0f5a1edc9028763007200dc01e85151b3100f668a829f0726477c47e4037800608dc007815b042a1ffc12d8017005e26244cc8bb112624964a2e800b105e1eb49028039006e08241068a11007a1a3c027905d20321454abd404f933a1b1c1b684351a6900f610a815b04b6003c00b802f13322ec4498945d1312284400182370ffe4964005882f0f5a481401c9201049a0824106803d0d8e145469a403da0ba40642c8822d05fa0cda01cc8bd00e201fc02e8435007225f44328141046900e68b69457219500be00c933b0a49005e10c8097004a04ba007c219042a003c04b80ca801f086410a800f041a08ac00b817d0e3a001406a8095011a00ba00bc017007e17ec007815b04b603f446b4017801e056c12d8209049e086410a8003025e009400b881f0031005e1ac8005061a005c30483630c9e105a00bc5a50aca12fa007c219012e1bb410a8219012e00141c1838500ee09bc00781b9059e075425e400f8432025c957400d882e20ec00c4005927600a2001c215081a101c04b8687000600144598f84800b101c00180b3176208642058005233a3db48cc90510a5238ac02980c5055a11b400791892322465401e91a0800b101c343957d0d0e101c20580e3012e17c4002873d055a08fc79685291c560844271800e800b101c205807d00e20f841ed80610af6009c25494f1002e0a241fa9584800702cc2038bb10432102c03e80970d0e0014001847108de0bac54d87b70f5e1d8c390873d1272418454288f91c1a41545618017004d000e2038bb1012e177434387ab0f5e000c39081130be2359c1b68641091d00162038bb1012e177434383a5000a000c02c811280071a1c04b82410f5e1c843db87630166101c5d882190bba3ff47868f91015a07c47f5803901a6000c06c4005880e2ec404b85dd074a1edc3a180b30816037c07990751e3a41c46c2800524b2517412580b9016e0034027877501de05640cd40f3880e2ec40598059080e037c04b85dd074a1edc39b87430d0e3c6c4ce878f01e6517482b9021001a000c077907702ae035c0dd80c180ee0d82059c4071762086404b85dd08161a1c052811113fe0a1c23883a10f5e1c843e68dc5015a1cec059841901821eec21b40c18d0e086404b84070bba0444205828713fe11c41d087af0e4202945d88dc5015a1cec00187b70ec6262406081f100b2034c06cc60501ae01dc16640d7837608dc1b180bf82f233b2059d2d32b620f84250802c800701841308425000502be00c933b015d02b63d687b70f721cdca364069808201a204bc04b12ca472a03ccd2110264ada03bc0770e2202cc03c802906a60d440a9801b039a09bc08480970dd206140e280bf015a182c0cc40bfa86e087426983ee815b19bc38480ad052e4a744ac889f0c0d02b601485310d0a183c27392770159025e384841f251217ec3c48097064630aca89862c80ef01e403b83510e12489203bc0b300f200a41a8866f0e1202fc2b180d700ee09bc76a837a81af07340598129021e1bb42b180bf00f200a41a8866f0e120d4c06b8041042a47c4298863315321a2c09780250252043c384845d0a06181c02f40d7805224ec10e830d04de0e1475f40c182be374205fc07906a6186a059c38100f30bd403c814704fa1b64190807b016601040aa40b380f2051c13e86d9064202fc03c826f028e09f436c8321265225d40598e79019501e617a80c10b661f2c03c80d681830bd4060860b008217ec06bc0d70641030628c82f50196030406bc6d909f1032e63b802881831c2405980c104de02cc06581c50641032e73c932881830ba4a898e7904de3982059d33b0e160d4c340801924ca1afc0598271277502ce1a982770cde09bc059929f033a21d494994d30c164ca42e1821d0a6e1d42059c3530c020ba406c9395265101ae1c0821b133101961a480298052032c060925700d612bc0384029828a04fc06b81c101824cec01480b30512048c271834509921a5c0324145858a030209fc02900e104d6000930e82330fd46e5869f09ea37940a6850d2939035e01480d68203011434f40ff9bce087436d86eb03be142a060c029018101ce0de8118805301ac5bd8029101e12cc076406b805203c440740298052109c03584af005201ac99d84e509e2563c92b825f0dbe032c271884b0a2e13bc26481d080d71344014c6ff0c8203fc5bd81b700520fd42f0859d172201cc1ce83ab0752054430f872d09b610ec27d95d711562e6408085bb08e601ac3ec88110fbe1bca039c01916f606dc1fa9261082e136c27b84f5148e2eac0de818916b64c9c70e95d712ee11644ac807304d2056c2b1803a805303fc01481350196095c5bd413581fe06dc5bd80291fce0dd40ad402981fe2e7c0db8b7b086a19045cc802906ea04045c8843d026a2a8c0ad93d7085e0ebc1f1953309821f9452387a9000223545d54135887a189c3f987f50fc21dec240839b2a6606541d793d708f61b24583402981fe2e44320810101962e643138b9f16f6006437f8135027e2eac014959f0b5a) (ReplayFast.packedGroup 6 0x322c637809b001e498c1fa8bfd043e254c993406b84de000c121406584de023404a806504360552032c077283e009401c8003002e0e0403589310bb62ec4a5f400184d6013401c80010a02009420b402780062aaa00fc15b009a126400f82dd004e12cc2548c9504ce3074a288c84804f007c10d805b02b6013401c8027096612a409282ef185e00a45e080e907e6069414e8be906c61ae40298571161a2f42013c15b009a016c01382dd049a12641bb87a30fc21e2c03284b309520bbc0478ca717be10d4095406582b6013416e849909520bbca7d8bb2804f0b7424c8253096612a4177847d0eba2eca00fc05b02b6013424c801f04a612cc254847d060e189c4298bb6803f016c013815b009a007c2548c2703b610bc03283e30eea1e7426092611851007e00f805b004e056c0268499086a1c0c1be87a30f4e1e843f0874d0ee2019425984a918fe31d4313807d0322065465187b302b901f6313895712b6016c1be87a70e9a1e8c41a87e10072000c988807d09b60a9409e808b179d007e02d802702b6013424c80390006028c06e80bb013212cc254827b003e023c08b87a30f4e1e8431387e1106a1d343b8806502420274988807d09b60a9409e80eb0117379c050936a80fb11046518165031e04dc07385bd0905009e1448027005a01960ad80031ac2087c2be89c0804f1dcc3d292f11839002602080030012147c37286dd0cde0134032807d085e009433e400980fa10bc1378065004a086c020804d015e01ec0bd8171001253c40458026815f01f403280250072105a043c491022a015c14e8033010b24a484e407d84360104043407b804a0f6a032c21b062204ba026c26f00ca01341a180f5065201ec99d8bf10a02074a03dc34301ea4cec18c404d87a201940268c252b1e303a032c07d00f608ec032804d00920214607842f26760fd4ac7875e80fb01ec03280490c8206fc0388003118e1e843b8807d01ea4cec0bb87d31ac101f603880490c8206fc03d88c70f42208c11d807d015e2eca03ec07100fa17bc024807b00ca19040df88c70f5210d41b2804d0dfe190c42681ad0ce2068c61d926118ad01f60328071009219040df814a80f7019402680490c8206fc038844f063a4cec07a834300f6052c5ac87a110461ea499d80f506ca01c437f86430bde213441c812d04aa1a6c261407b8092113c1a18b590f42208c3d188350609019602e933b02ee01940018d61085e4984038805d267602f402486ff18ae0c64537813b160a137c622406587a20172026c0490c8206fc24c804d00ca01ec042406580e217c40248641037e12640268065010a4cec07a804900e20d0c5ac87a30f4220d441180af23cd01ee038804902ee4cec02e80f5068601ea026c003009a3582032c00300fa05dc6b080b100ca060418784ea80fb000c03e80490c8206fc10f806513820c940f382470ee61e945ac8c0e815f1b34412407b8dfe0de43d18835105a194a026c0490c8209bc0df806500f60134014826f09320124607831d038202bc02e818b01e902be024864104de06fc03886ff064a303c1bc879f0f2200a4192805305de0d5405e930f178e2fc49d18c5680f7000c10e8325043e01340f3804900e21bfc60783790f421dc4122406584ba09341378065043613ac08f8127024a23ec0148ab7000600942ee807b00ae0a744949081054e401203dcbf3065e0cec1d98be480cb000c10e804100f6009a030c283005101660018bbe80a7056c12e88eb09d501260388061267603d4029804901e21c5c02c827d17ea09bc59485271279016603080f104ea4cec07a807114e6242421a8c5b0eaa30f2024c0612676562c0018053043a018499d805d0072019402b8115213601642a7804922b501960018053043a079c0388061267603d437d805d00ca09d4609823b25d90196030933b1001014e030933b01ea014c03282c5018501961c0806500ad014e02982f504ea018499d80f500ba01c4609823b068609e421a87a1187a1dc43e981ec80a7018499d805d05ee056c10d824d0052563402980b703d602cc08d80ae81670bdc01481eb26760d8c178803900060a9c05980590556429205bc06105ee4cec10d815b049a5634029836300ba00e4001900920ea01641558ed280c3318417d806081670d6c0ad8039222e4724a1887972a26164c0bc8265222102be01c80031e1a3ff402c8f9e80c331840308169009e005a056c2ad053901a600286ed11350186630806900c101f66b0817680d3086c01e821b008a161c30b8da702ed01866308003114501660ad824d0ade1d12029c039000601fc08a805700ba411484d871f0eca3502027c21b007b05dc0f38003007a056c6b0821f00e203d437d805d181e0c741a1868310d500f60298a7b007a013a029c05d04de01c45938077032d013e4ba804b137d00f603480c080730894057401780060872007c221049205843b7400ba67612c430d4003801600e403b8017001e0e141c1803d000649e400686b906c100f69c08018807300e4007803d00324cec228855907e100f6005800f02b6098406b825b002e000c01e927906b225640ad804f00a650ec20b405380e2056c99d842f00ba03d4029837f195a113a029c071086a05ca027c07104aa10d42178a66807b005c0058003007a49e41ac403d8016005c001927902b6)) (q (ReplayFast.packedGroup 6 0x1f1407e801300da48ec109406d802e1f140f3821d000600840369233117a1f04569406d83ce08dc10e4021802e1f140f3821d0cd2477c1768236802f022c03683810042005c039408b825e005e03681bb1aaa005a010c1bb2861005e0368605242606eca55808b00de0e0c1c2807704de0d8490881ab03064c4c93c80211c2e005a045c605242606ec192807100de0e0c1c2807704de0d8490881ab03064c4c98681b280df079c10e81bb06c608ac11b80be80db01bc0368381005601ce0f683e1011501be097806d80da0e0401581ed011601bc039406d80da079c10e80030e51023e0ad824d125101ce7b780010432427c256919e80df0004394406d997e00a2022ca69008a131a034c2c50065018e15480ac80bb079c11c8cf0802f1954289859b0d19003e14e82a7210100160ab8005001e017400b405f80020f8200bc01705ea1c24000801902b60f841d5884308220e7c1b182bb1a5d0176002800115d5003e00780050002017436e86e506620f8202ec0050002055c02e815b00060ec428f405d800a01661378010801f0014000800f0436342c097402383761abc2af80232b4208bc1188568804706740d488df2501003e0ab800f0d4a06ec0028001000608741c0835903c60f82007c005003200a41a3811502ae0004001821d00ae09cc08d824d053a039449485db10860f82006c26f00750016007804900fa008c7428157003201f40bb8059001a000c1c080050e121c2c22482930dd6379a011c21b0c82055c74283832a8e1f14064400d82ee008c026807d0006055ca0c800d0c6608cc742405989e6008c267400f809a00ec04d807d01ea01741a6800f00ee2fc200ec01102b5006e31d873080234e6400e870b039a09ac17a825700363a140c6809900b22cbc03180110f8a39b2008c01d05ea063404c870b039a09ac12b801b1d0a4e6402c8b2f00c6373410a80110cc200a4a1b805f01d20692031c063255e01a42d081d50439018e01487c52742121c2d0886d0439004613585410052351c10e94ed290a004424387c500d1016617a8058803b007400dc01b0a31007617a801d012201660008036803b01dc01d93990ba2095c17a801d021a48ec21c80630cc20f2457e8afb157a2bb437d8508803b095c17a801900e6007455e8c03000216b40978059124500760398095003a2acc5ef94fb011d007604d86730df617441b5806f15f622e457694fb003a01b43f1877b0d92498c5728b2f03f607e411385ab264a14f42bf843f086a23c2037c0010442023c574806f0c522a3a04ac07308fa29f4000853b056901ce1118ca917c2301457e809b020a4cac000877d15d201cc548406fa4c62ea49ab403b80de056a00dc2f7003612cc447803b052901be03b806f152e4e6454a406f85ea0734037808d800604340b5812880df01bc99d808d012a127c59f93cd147206f40148b0f07e6257a04ac0030c820272037c06f00ca0bd4574406f813e000c037804904862cfa037c09f011a01bc5a0849f014e28e40de85ad012a2e8a04fc2c5011a495c0318b2b00c6257c04f804902720a8427188490e9a058c1b3409f8cc2018c51a408d963202341628a32811b146c04f8b1b01422c440de8b19011a2c5c277879b162502865898b191526018c92b409fa6762c6204ec24300910236046895e8133158c3e2923a80df1bfc37c806e80f300a436a923300f10256271895e811b0d1427184c8811701f4066408187fa0e0435e407d809a056a029c94f0c3100ce0ad804d15b1009e99d8298803f0b2c6fc8363050a0a3404a80a90e3900269dc92a08003018c000800902b5000625784b300c6056c12680390006014c0008133003e012c0e18cf900520d6c19b831f022a1b548c28057006624a40bf8990803f0004031815b00a6009c2578783003e061a000c06302b6014c01384af000200a4040818680a7000c10e84a9095e12cc031815b0932047c093805300020ecc05882810155014e031802900fa12bc0408187005204940ad80031ac202c402984eb06261b52040c347003d01f625780630006087467c800100fa0c94029801f03da061a03ec4b300c6000c10e9395005233e4340800109520bbc3778127024a12bc9da84eb19da053c8248d3d0b86009403e833b068e298a03ec29d1d6a007c64f847114fd01ae0198928800b025c0024063895e09bc001824300c601ac13784a9093201f419a808b168232a41118081196e189c04d86ff02c2003c41880ce811709bc38582f5011600a4031807d066a00e434f808d0512257c133809f1915022e0018bd280fb01dc031806b0006301460182f511a22ff401480e9011606ec02c82d302220b845dc406380d60194548806306ba296a031c26f04e60194083825904de28e499587790f2608840358a910e1600e4031820b020225a4545406380ca041c0358a9109522a241378a3904b24cac3bd85d106d61c2c01c8003151e1bfc31388d10dae19e454584f50d3e0464050806280d712a403e84af00d60194083826f147209645448a8f0c4e023c03b8a5a811f17441b586fb0ce608f4995407d895e01f4014868f19f20a24046c0e90117025c0d2407d84de09cc001941500fa16b41a6824b0ee6211c34d826680fb10d42d6834d04de12a400182f500fa5054125407d8b5a24241a6876f0ee61ddc423869b12be) (q (ReplayFast.packedGroup 6 0x1c00f400f800616b4347800b007200f4009400b8002000c032800b001b4cec060926880170004001800500ca29ba001c0010006495c01480030f8a0b140058661034a03a402a40078c92001a001c001001a004456c400180020b1400180d1001204bc01f802c800700a400082c5267625ec1b187c5005612bc14e866101d22b4a000c01900120054019812f06220024574927b00020ac4014821d001e000c11b80ed155a00844bd92930395005600e802b09320ac400c80290062000400d82151a8e008c07f8aad051600bc3308041002900be015802901d22b92011c4a9005600a43e28cf9005d006e10e82370035007601584b315b1005610a84a9003a10e40aa810b00f6008c00a401b895e12cc01584991bfe006a018c02b15b100be0438ae51bae0182016ca31039e0f92013c04d007500461268010803b093400e4015802a00ea012c24d0535008e687803a800f001c83a4021800e409a00fc0072065005e003900c8027001c83540018012004c00b8215003e00043e28d470042056c07086ed05aa20ac0e182d3262e50149ad40218f8a00a424c828b00024cec25486ed15ca03a43308135118a55a435c85ea803f2bac00bc00902b6087400182050122005c014801f09662ab200fc00700121eea00bc00902b62704097844b007e03f2009c013111e004c00b815b00520d8c1268215001200043e28cf901f22ab40d29091014a01ac8a8401795d6004e0148009043a2004003815b000608140488009155a1eea004c2f50026002403440138012004c019933b05f6001c612861b0436411a009c81f0066002617a801300021f1400482c50386047c0ad813101621c740a140138112002617a80090002126416e84af0966016c177874e80130bd408d83e1000e086c2b692810026157c02181ef00a600240e5401384e6086c10c8411000e00a400980db03dd004e003824d263202041ac86dd040e19dca028031190e3d04494900a801f270401d40078052003c00380970049001e0f3800f043a001c137803700521f1400b80210006004c00881030b0a007a003c00f0052004c00380230052003c00380250f8a004c378844a804b004c02e4007800e003c014801303ce154410e8003004a00bc3e280d1005a37540138759049a2704900803505520a7c24b9103016a42a201ac1e7006a0a8c6c0403580261ca4876402d80a2015a013c02703ce004c8e9802f043a000c01a8dd50ec21cd4336802d05460a7c88f83170d224dc2016c03503ce08740018dd50ec21cd433687b50026474c017802d055243ec92f9102805b000c00990ef21da1a4410b937121e100960f3800f002600940f3800f043a00a400980030122079c49d824f023a17c406940178042004c05282ad1e05001e00780290026001c00b8023822a0aa415190f4802f00a4009800f000e01743e281e70045001e0f3800f043a000c0148013002e00bc8e987c502b608dc12689c1000e0a8c04140078052004c0f3802f23a6011c00984130c3620ac34790f7000e429a013c01300ce0aa414f90fc802f003c014801303ce005c0528d8f053e0ab42af80451e763c0c3e28f3d008e49cc9ca8f3f0ad2117c295401783ce003c0098017004b1f14011c15b1382112a010c29f054e044200fc0131f6a0ab4877401783ce004c0148413001e034c10e80031baa1d6c39080170c82359a00bc1e7002600a449d841301a6000c6ea875b0e4200d430d868f002d003e17a83fd001e0864014811b004200b402580630aae007a010c11b001e08640148013004639346dd87b70e6e075c0104023801e00940118728804b00a410c800f0236004c63584ad0047017c03e401f8026174a007c219003e046c01480131776009c0078035011d007e00f815b004a0bec04480230c35003e009800f055e03da007c013001d018e0098f428097004c7908f0080870d8c0ad802380460d62016c01302cd00ae000807c804f004c02b82af05463c0a010cf9d054e421200fc029002624dc08d81a48027007c00984130052079c137809700ee507c013806300562624010402b85ea007a013c01f012e004c0128381025d00862098063014a04444b38035055e045420381f32241007e00f80130042009a00fc013004e157c30281bb1dde01bc00f865d0cae056c3cb820f03fd009e009804303ce009c01580fd019500ae01380130086086407e80291026015c08a8035011e4272013c013004a010c03a82ef00261044013802b03da046c01292330cb200b2010c55f00fd006e00d8ac8802701b4126801300420864039804b009a000403c86052a2639dc0c9870880f300a40f4811b1026015c0428114809701cc014802100da09bc009804b00f2477c17d861b267609c433080e91d360a7203cc1e7023601e2025c0730052008410c80130096477c6e880fb055e022a025c073005200841fe821900da09bc009809527421884025853f0c1a4ed4100831304da024c6e88a1b01f501ce177802180da09bc00981e7043a000c1028029004248cc3e291df180219a403982171056450a04acdd1114101fe9dc807f278501b6139806c81173e6c7f284ad1e1101b6009815b24d2079c10e800300d901ce5f5915c80db007456c40218052018c08882af03ce360200bc5f1077d004e00b811b002e1f141f080210dce005c0f3821d1066) (ReplayFast.packedGroup 3 0xe4004800700e2000400692570002003400180490c82009c002800b00260734168818d004a02341cc84cb044200546e68016801703d40058003007216b4007400d8022000400180650019004600080030f8a01243208027000a004407a8013039a23440c68025011a1bb444d83990996005600184210051004e00080030092001401482e1039a063404683988023000c01c868f0b5a002c007c04f003d002e00080030092001401482e101320e62002c005000f01640004005800200140059256800b00040038003000a03d46af8a6e800f01c400180490d1e16b4007804f0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35861 : (runProg 6 (evenMask 217) (s35861,get4 s35861 0) p35861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h48 h58 h68 h70 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3747,(R Z7172 u58 58),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),(R Z4883 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,(R Z5694 u48 48),Z1923,Z1923⟩,⟨(R u113 Z2943 113),Z6430,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4130,Z7321,(R u65 Z233 65)⟩,⟨Z1235,(R Z5175 u106 106),Z1235,Z1235⟩,⟨Z2212,(R Z5834 u48 48),Z2212,Z2212⟩,⟨(R u127 Z3154 127),(R Z6567 u58 58),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4472,(R Z7585 u116 116),(R u15 Z525 15)⟩,⟨Z1469,(R Z5416 u86 86),Z1469,Z1469⟩,⟨(R u102 Z2394 102),(R (R Z6027 u58 58) u68 68),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3271 63),(R Z6732 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z716,(R Z4696 u48 48),(R Z7730 u116 116),Z716⟩,⟨(R u88 Z1643 88),(R (R Z5550 u36 36) u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2669 u20 20),(R Z6223 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3553,Z7041,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3817,(R Z7224 u116 116),(R u65 Z26 65)⟩,⟨Z1025,(R Z5077 u86 86),Z1025,Z1025⟩,⟨Z1989,(R Z5736 u106 106),Z1989,Z1989⟩,⟨(R (R Z3017 u90 90) u106 106),Z6460,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4186,(R Z7387 u58 58),(R u15 Z317 15)⟩,⟨Z1291,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1291,Z1291⟩,⟨Z2273,Z5855,Z2273,Z2273⟩,⟨Z3208,Z6612,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z603 76),(R Z4526 u106 106),Z7635,(R u76 Z603 76)⟩,⟨Z1497,(R (R Z5466 u36 36) u106 106),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6130,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R Z6766 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),Z4732,(R Z7768 u58 58),(R u79 Z744 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5578 u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),Z6256,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,(R Z7067 u58 58),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3874,Z7244,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1085,(R Z5107 u90 90),Z1085,Z1085⟩,⟨Z2087,(R (R Z5768 u36 36) u106 106),Z2087,Z2087⟩,⟨Z3071,Z6504,Z3071,Z3071⟩⟩,⟨⟨Z406,(R Z4310 u86 86),Z7436,Z406⟩,⟨Z1362,(R Z5361 u86 86),Z1362,Z1362⟩,⟨Z2317,Z5903,Z2317,Z2317⟩,⟨Z3226,Z6668,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z634 15),(R Z4568 u36 36),Z7674,(R u15 Z634 15)⟩,⟨Z1514,(R Z5505 u48 48),Z1514,Z1514⟩,⟨(R u113 Z2535 113),(R Z6166 u58 58),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,(R (R Z6815 u68 68) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z766 15),(R Z4814 u90 90),(R Z7848 u58 58),(R u15 Z766 15)⟩,⟨Z1800,(R Z5604 u48 48),Z1800,Z1800⟩,⟨(R u102 Z2787 102),Z6306,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3651,Z7109,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3994 u90 90),Z7279,(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),(R Z5141 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2138,(R (R Z5784 u36 36) u48 48),Z2138,Z2138⟩,⟨Z3116,Z6534,Z3116,Z3116⟩⟩,⟨⟨Z459,(R (R Z4396 u90 90) u106 106),(R Z7483 u116 116),Z459⟩,⟨Z1398,(R (R Z5393 u48 48) u86 86),Z1398,Z1398⟩,⟨Z2358,(R Z5988 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z6692 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,Z4646,Z7701,Z694⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5532 u36 36) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2576 113),Z6195,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3495,(R Z6834 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4847,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5649 u48 48),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2849 127),(R Z6340 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7127 u58 58),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3767,Z7186,(R u1 Z7 1)⟩,⟨(R u84 Z950 84),(R Z4887 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1958 102),(R (R Z5710 u36 36) u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2953 113),(R Z6438 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z275 70),Z4146,Z7332,(R u70 Z275 70)⟩,⟨Z1259,(R Z5179 u48 48),Z1259,Z1259⟩,⟨Z2224,(R Z5842 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3165 127),Z6580,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4486 u106 106),(R Z7596 u58 58),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1478,(R Z5429 u90 90),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6104,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6738 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4708,Z7739,(R u15 Z727 15)⟩,⟨(R u88 Z1650 88),(R (R Z5562 u48 48) u90 90),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6227,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3574,Z7047,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,Z7228,(R u65 Z30 65)⟩,⟨Z1046,(R Z5082 u86 86),Z1046,Z1046⟩,⟨Z2022,(R Z5743 u48 48),Z2022,Z2022⟩,⟨(R u63 Z3025 63),Z6480,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4262 u86 86),Z7412,(R u79 Z340 79)⟩,⟨Z1299,(R (R Z5339 u86 86) u90 90),Z1299,Z1299⟩,⟨(R u76 Z2277 76),(R Z5859 u48 48),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3213,(R Z6620 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4536,(R Z7640 u116 116),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1502,(R Z5471 u36 36),Z1502,Z1502⟩,⟨(R u49 Z2517 49),Z6140,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3326,(R Z6781 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R Z4758 u36 36),(R Z7793 u58 58),(R u79 Z748 79)⟩,⟨(R u102 Z1750 102),(R (R Z5582 u48 48) u90 90),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2762,Z6272,Z2762,Z2762⟩,⟨Z3619,Z7072,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,Z7251,(R u65 Z71 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z5112 u90 90),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2107,(R (R Z5772 u36 36) u106 106),Z2107,Z2107⟩,⟨Z3091,Z6516,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z423 1),Z4326,(R Z7441 u116 116),(R u1 Z423 1)⟩,⟨Z1369,(R (R Z5369 u48 48) u86 86),Z1369,Z1369⟩,⟨Z2327,Z5939,Z2327,Z2327⟩,⟨(R u63 Z3232 63),(R Z6672 u58 58),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4578 u36 36),(R Z7681 u58 58),(R u79 Z648 79)⟩,⟨Z1518,(R (R Z5511 u36 36) u90 90),Z1518,Z1518⟩,⟨(R u113 Z2540 113),Z6172,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R Z6819 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z788 79),(R Z4821 u90 90),(R (R Z7852 u58 58) u116 116),(R u79 Z788 79)⟩,⟨Z1811,(R Z5614 u36 36),Z1811,Z1811⟩,⟨(R u102 Z2796 102),Z6311,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3670,Z7114,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4010 u36 36),(R Z7284 u116 116),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1171,(R (R Z5150 u36 36) u106 106),Z1171,Z1171⟩,⟨Z2145,(R Z5788 u36 36),Z2145,Z2145⟩,⟨(R Z3121 u116 116),Z6539,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z478,(R (R Z4408 u48 48) u90 90),(R (R Z7487 u58 58) u116 116),Z478⟩,⟨(R u84 Z1425 84),(R (R Z5401 u86 86) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z5996 u68 68),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3256 127),(R Z6699 u58 58),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4656 u106 106),Z7708,(R u70 Z702 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5537 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z6200,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3505,(R (R Z6838 u58 58) u68 68),Z3505,Z3505⟩⟩,⟨⟨Z881,Z4857,Z881,Z881⟩,⟨Z1891,(R Z5659 u48 48),Z1891,Z1891⟩,⟨Z2859,Z6404,Z2859,Z2859⟩,⟨Z3726,(R Z7136 u58 58),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,Z7192,(R u1 Z18 1)⟩,⟨Z962,(R Z4894 u48 48),Z962,Z962⟩,⟨(R u102 (R u70 Z1968 70) 102),(R Z5714 u36 36),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2961,Z6443,Z2961,Z2961⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R Z4162 u106 106),(R Z7342 u58 58),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1277,(R Z5189 u48 48),Z1277,Z1277⟩,⟨Z2237,(R Z5846 u106 106),Z2237,Z2237⟩,⟨Z3191,(R Z6592 u116 116),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z550 79),(R Z4500 u48 48),(R Z7627 u116 116),(R u79 Z550 79)⟩,⟨Z1482,Z5443,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6111,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),(R Z6748 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4712 u48 48),Z7757,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5568 u48 48) u90 90) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6232 u58 58),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z7051,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7235 u116 116),Z35⟩,⟨Z1064,(R Z5087 u86 86),Z1064,Z1064⟩,⟨(R Z2028 u104 104),(R Z5749 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3050 127),(R Z6491 u58 58),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4274 u36 36) u86 86),Z7425,(R u79 Z346 79)⟩,⟨Z1309,(R (R Z5345 u86 86) u106 106),Z1309,Z1309⟩,⟨(R u76 Z2287 76),Z5868,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3218,(R Z6627 u58 58),Z3218,Z3218⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z4544,Z7647,(R u76 (R Z616 u68 68) 76)⟩,⟨Z1506,(R Z5488 u106 106),Z1506,Z1506⟩,⟨(R u113 Z2527 113),Z6154,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z6791 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4789 u36 36) u86 86),(R Z7812 u116 116),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R Z5586 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2774 u38 38),(R Z6284 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3635,(R Z7081 u58 58),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,Z7255,(R u1 Z91 1)⟩,⟨Z1142,(R Z5120 u106 106),Z1142,Z1142⟩,⟨Z2125,(R Z5776 u36 36),Z2125,Z2125⟩,⟨(R Z3095 u58 58),(R Z6522 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4354 u48 48),(R Z7450 u116 116),(R u65 Z440 65)⟩,⟨Z1382,(R (R Z5374 u36 36) u86 86),Z1382,Z1382⟩,⟨Z2342,(R Z5962 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3239 63),Z6682,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R (R Z7686 u58 58) u116 116),(R u79 Z659 79)⟩,⟨Z1529,(R Z5520 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2545 49),Z6182,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z6824 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z793 79),(R Z4825 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1815,(R (R Z5634 u48 48) u106 106),Z1815,Z1815⟩,⟨(R u63 Z2815 63),Z6318,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3696,Z7118,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4030,Z7288,(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5154 u36 36),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2154,(R Z5822 u106 106),Z2154,Z2154⟩,⟨(R u63 Z3127 63),Z6556,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z482 u12 12),Z4426,Z7572,(R Z482 u12 12)⟩,⟨(R u84 Z1429 84),(R Z5406 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2377,(R Z6012 u68 68),Z2377,Z2377⟩,⟨(R u127 Z3260 127),(R Z6704 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4668 u106 106),(R Z7720 u116 116),(R u70 Z706 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5541 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6210,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3528,(R (R Z6860 u68 68) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z888 u20 20),(R Z4862 u36 36),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1896 u38 38),(R (R Z5668 u36 36) u48 48),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u40 Z2871 40),Z6410,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3735,(R Z7151 u58 58),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,Z7200,(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4900 u48 48),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1977,(R Z5728 u48 48),Z1977,Z1977⟩,⟨(R Z3013 u90 90),Z6450,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z300,(R Z4176 u48 48),(R Z7350 u116 116),Z300⟩,⟨(R Z1286 u90 90),(R (R Z5327 u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2242,(R Z5851 u106 106),Z2242,Z2242⟩,⟨(R Z3200 u58 58),(R Z6598 u58 58),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4514 u36 36),(R (R Z7631 u58 58) u116 116),(R u79 Z557 79)⟩,⟨Z1493,(R Z5450 u48 48),Z1493,Z1493⟩,⟨Z2503,Z6124,Z2503,Z2503⟩,⟨Z3316,(R Z6754 u68 68),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z739 15),(R Z4720 u48 48),Z7764,(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5573 u48 48) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),Z6248,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,Z7057,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,Z7239,(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),(R Z5098 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z5763 u36 36),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3061 127),Z6496,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z4297 u48 48) u86 86),(R Z7431 u116 116),(R u40 Z371 40)⟩,⟨Z1341,(R (R Z5353 u36 36) u86 86),Z1341,Z1341⟩,⟨Z2300,Z5872,Z2300,Z2300⟩,⟨Z3222,Z6660,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z621 15),Z4552,Z7655,(R u15 Z621 15)⟩,⟨Z1510,(R Z5493 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z6160 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z6808 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),(R Z4803 u36 36),(R Z7839 u58 58),(R u79 Z757 79)⟩,⟨Z1796,(R Z5594 u48 48),Z1796,Z1796⟩,⟨(R Z2778 u38 38),(R Z6291 u58 58),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3642,Z7105,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R Z7264 u58 58),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R Z5131 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),(R Z5780 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3107,Z6528,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z449 65),Z4364,(R Z7465 u116 116),(R u65 Z449 65)⟩,⟨Z1392,(R (R (R Z5378 u36 36) u48 48) u86 86),Z1392,Z1392⟩,⟨Z2347,(R Z5970 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z6686 u58 58),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z678,(R Z4634 u48 48),(R Z7694 u116 116),Z678⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5525 u90 90) u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2572 113),Z6190,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,(R (R Z6828 u58 58) u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4834 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5639 u48 48),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2840 127),Z6334,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3707,Z7123,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4042,(R Z7292 u58 58),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5168 u48 48),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2191,(R Z5828 u48 48),Z2191,Z2191⟩,⟨(R u63 Z3140 63),Z6562,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4454 u48 48),(R Z7577 u58 58),(R u76 Z486 76)⟩,⟨(R u76 Z1439 76),(R (R Z5412 u48 48) u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2384,(R (R Z6020 u68 68) u116 116),Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R Z6710 u58 58),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4680 u48 48),(R Z7726 u58 58),(R u70 Z711 70)⟩,⟨(R Z1628 u24 24),(R (R Z5546 u36 36) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),Z6218,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3538,(R (R Z6881 u68 68) u116 116),Z3538,Z3538⟩⟩,⟨⟨Z934,(R Z4866 u36 36),Z934,Z934⟩,⟨(R u102 Z1901 102),(R Z5683 u48 48),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6418,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3741,Z7168,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7173,(R u1 Z4 1)⟩,⟨(R Z941 u20 20),(R Z4884 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1955 102),(R Z5703 u48 48),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2946 113),Z6432,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4134 u90 90),Z7322,(R u65 Z237 65)⟩,⟨Z1236,(R Z5176 u106 106),Z1236,Z1236⟩,⟨Z2214,(R Z5838 u106 106),Z2214,Z2214⟩,⟨(R u127 Z3162 127),(R Z6568 u58 58),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4476 u36 36),Z7586,(R u15 Z530 15)⟩,⟨Z1470,(R (R Z5421 u36 36) u90 90),Z1470,Z1470⟩,⟨(R Z2397 u106 106),(R (R Z6028 u58 58) u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3273 63),(R Z6735 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u70 Z717 70),Z4698,(R (R Z7731 u58 58) u116 116),(R u70 Z717 70)⟩,⟨(R u88 Z1646 88),(R (R Z5559 u90 90) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6224 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3563,Z7042,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,Z7225,(R u65 Z27 65)⟩,⟨Z1027,(R (R Z5078 u36 36) u86 86),Z1027,Z1027⟩,⟨Z2015,(R Z5737 u106 106),Z2015,Z2015⟩,⟨Z3018,Z6462,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4188,(R Z7395 u116 116),(R u15 Z320 15)⟩,⟨Z1293,(R (R (R Z5336 u48 48) u86 86) u90 90),Z1293,Z1293⟩,⟨Z2274,Z5856,Z2274,Z2274⟩,⟨Z3209,Z6616,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z604 76),(R Z4528 u106 106),Z7637,(R u76 Z604 76)⟩,⟨Z1499,(R Z5467 u36 36),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6132,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,(R Z6767 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z745 79),(R Z4752 u86 86),Z7772,(R u79 Z745 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5579 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),Z6258,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,Z7069,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3875,(R Z7245 u116 116),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1094,(R Z5109 u90 90),Z1094,Z1094⟩,⟨Z2089,(R (R Z5769 u36 36) u106 106),Z2089,Z2089⟩,⟨Z3079,Z6510,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z414 1),(R Z4314 u90 90),Z7438,(R u1 Z414 1)⟩,⟨Z1363,(R Z5362 u86 86),Z1363,Z1363⟩,⟨Z2318,Z5907,Z2318,Z2318⟩,⟨Z3227,(R Z6669 u58 58),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z645 79),(R Z4572 u36 36),(R Z7677 u58 58),(R u79 Z645 79)⟩,⟨Z1515,Z5507,Z1515,Z1515⟩,⟨(R u113 Z2536 113),(R Z6167 u58 58),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R Z6816 u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4815 u90 90),(R Z7849 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1801,Z5607,Z1801,Z1801⟩,⟨Z2790,Z6307,Z2790,Z2790⟩,⟨Z3661,Z7110,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4002,(R Z7280 u116 116),(R Z139 u68 68)⟩,⟨(R u88 Z1162 88),(R Z5144 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2140,(R (R Z5785 u36 36) u48 48),Z2140,Z2140⟩,⟨(R Z3118 u116 116),Z6535,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z469,(R Z4401 u90 90),Z7484,Z469⟩,⟨Z1401,(R (R Z5397 u86 86) u106 106),Z1401,Z1401⟩,⟨Z2367,(R Z5990 u68 68),Z2367,Z2367⟩,⟨(R u127 Z3253 127),Z6695,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4648,(R Z7704 u58 58),(R Z695 u6 6)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5534 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2577 113),Z6196,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3496,(R Z6835 u68 68),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4849 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5652,Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z6342,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3722,Z7133,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R Z7187 u58 58),(R u1 Z8 1)⟩,⟨(R u84 Z951 84),(R Z4888 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z5711 u36 36),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u113 Z2955 113),(R Z6439 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z4148,Z7334,(R u102 (R u70 Z277 70) 102)⟩,⟨Z1260,(R Z5183 u48 48),Z1260,Z1260⟩,⟨Z2229,(R (R Z5843 u48 48) u106 106),Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z6584,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4494,(R Z7604 u58 58),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1479,(R Z5430 u90 90),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6106,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3294 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4709 u48 48),(R Z7740 u58 58),(R u15 Z728 15)⟩,⟨Z1655,(R Z5564 u90 90),Z1655,Z1655⟩,⟨Z2700,Z6228,Z2700,Z2700⟩,⟨Z3575,Z7048,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7229,(R u65 Z31 65)⟩,⟨Z1048,(R (R Z5084 u48 48) u86 86),Z1048,Z1048⟩,⟨(R Z2024 u104 104),Z5746,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6484 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4266 u86 86),(R Z7422 u58 58),(R u79 Z341 79)⟩,⟨Z1300,(R Z5340 u86 86),Z1300,Z1300⟩,⟨(R u76 Z2278 76),(R Z5863 u48 48),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3214,Z6622,Z3214,Z3214⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4538 u48 48),Z7641,(R u76 (R Z613 u68 68) 76)⟩,⟨Z1503,(R Z5472 u36 36),Z1503,Z1503⟩,⟨(R u49 Z2524 49),Z6146,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R Z6782 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),(R Z4761 u106 106),(R Z7794 u116 116),(R u79 Z749 79)⟩,⟨(R u102 Z1751 102),(R (R Z5583 u48 48) u90 90),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2766,Z6276,Z2766,Z2766⟩,⟨Z3620,Z7078,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7252,Z88⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z5113 u90 90),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2108,(R (R Z5773 u36 36) u106 106),Z2108,Z2108⟩,⟨(R Z3092 u58 58),Z6518,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u1 Z426 1),Z4328,Z7442,(R u1 Z426 1)⟩,⟨Z1370,(R Z5370 u86 86),Z1370,Z1370⟩,⟨Z2328,(R Z5942 u116 116),Z2328,Z2328⟩,⟨(R u63 Z3235 63),Z6674,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4584 u36 36),Z7683,(R u79 Z656 79)⟩,⟨Z1519,(R (R Z5514 u90 90) u106 106),Z1519,Z1519⟩,⟨Z2541,Z6174,Z2541,Z2541⟩,⟨Z3454,(R Z6820 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4822 u48 48) u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1812,(R Z5615 u36 36),Z1812,Z1812⟩,⟨(R Z2801 u86 86),Z6312,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3689,(R Z7115 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4012 u36 36),Z7285,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1174,(R Z5151 u36 36),Z1174,Z1174⟩,⟨Z2147,(R Z5817 u106 106),Z2147,Z2147⟩,⟨(R Z3122 u116 116),Z6540,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z479,(R Z4410 u90 90),Z7567,Z479⟩,⟨(R u76 Z1426 76),(R (R Z5402 u86 86) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2373 u38 38),(R Z5998 u68 68),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3257 127),(R Z6700 u58 58),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,(R (R Z4658 u48 48) u106 106),(R Z7709 u116 116),Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5538 u48 48) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z6202,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3506,(R Z6840 u68 68),Z3506,Z3506⟩⟩,⟨⟨Z882,Z4858,Z882,Z882⟩,⟨(R Z1892 u38 38),Z5662,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2860,Z6406,Z2860,Z2860⟩,⟨Z3729,Z7143,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3797,Z7194,(R u65 Z19 65)⟩,⟨Z969,Z4896,Z969,Z969⟩,⟨(R u102 (R u70 Z1969 70) 102),(R Z5715 u36 36),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2992,Z6444,Z2992,Z2992⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4170,Z7343,(R u102 (R u70 Z288 70) 102)⟩,⟨(R Z1282 u90 90),(R Z5315 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2238,(R (R Z5847 u48 48) u106 106),Z2238,Z2238⟩,⟨Z3197,Z6594,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z551 79),Z4502,Z7628,(R u79 Z551 79)⟩,⟨Z1490,(R Z5444 u36 36),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6112,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6749 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4714 u48 48),(R Z7758 u58 58),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5570 u90 90) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6236,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,(R Z7052 u58 58),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,Z7236,(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),Z5090,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2029,Z5752,Z2029,Z2029⟩,⟨(R u127 Z3051 127),(R Z6492 u58 58),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,(R (R Z4276 u36 36) u86 86),Z7426,Z349⟩,⟨(R Z1310 u58 58),(R (R Z5348 u48 48) u86 86),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u76 Z2288 76),(R Z5869 u48 48),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3219,(R Z6628 u58 58),Z3219,Z3219⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4546,Z7648,(R u76 (R Z617 u68 68) 76)⟩,⟨Z1507,(R (R Z5490 u48 48) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2528 113),Z6156,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,(R (R Z6792 u58 58) u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4795 u48 48) u86 86),(R Z7814 u58 58),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),Z5587,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2775,Z6286,Z2775,Z2775⟩,⟨Z3637,Z7097,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R Z7256 u58 58),(R u1 Z92 1)⟩,⟨(R Z1150 u24 24),(R Z5123 u48 48),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2128,(R Z5777 u36 36),Z2128,Z2128⟩,⟨Z3096,(R Z6524 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z441 65),(R Z4356 u48 48),Z7451,(R u65 Z441 65)⟩,⟨Z1388,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1388,Z1388⟩,⟨Z2343,(R Z5964 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z6683,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4630,(R Z7687 u58 58),(R u79 Z660 79)⟩,⟨Z1530,(R Z5521 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2547 49),Z6184,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,(R Z6825 u68 68),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z794 79),Z4827,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,(R Z5636 u106 106),Z1817,Z1817⟩,⟨(R u63 Z2826 63),Z6320,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,Z7119,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4034 u48 48),(R Z7289 u58 58),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5155 u36 36),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2157 u58 58),Z5823,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u63 Z3128 63),(R Z6558 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4428,Z7573,(R Z483 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5408 u48 48) u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2378,(R Z6014 u68 68),Z2378,Z2378⟩,⟨(R u127 Z3261 127),(R (R Z6706 u58 58) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4670 u106 106),Z7721,(R u70 Z708 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5543 u36 36) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6212,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3531,(R (R Z6873 u58 58) u68 68),Z3531,Z3531⟩⟩,⟨⟨Z889,(R Z4863 u36 36),Z889,Z889⟩,⟨Z1897,(R Z5669 u36 36),Z1897,Z1897⟩,⟨(R Z2881 u24 24),Z6412,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3737,(R Z7162 u58 58),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,Z7215,(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5074 u86 86) u90 90),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u40 Z1978 40),(R Z5733 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6452,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4178,Z7351,(R u15 Z308 15)⟩,⟨Z1287,(R (R Z5328 u86 86) u90 90),Z1287,Z1287⟩,⟨Z2245,(R Z5852 u106 106),Z2245,Z2245⟩,⟨Z3201,(R Z6600 u58 58),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z594 76),(R Z4516 u36 36),(R Z7632 u58 58),(R u76 Z594 76)⟩,⟨Z1494,Z5453,Z1494,Z1494⟩,⟨(R Z2504 u104 104),Z6126,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,(R (R Z6761 u68 68) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),Z4724,(R Z7765 u58 58),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5575 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6250,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3602,Z7058,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,Z7240,(R u1 Z44 1)⟩,⟨Z1075,(R Z5103 u90 90),Z1075,Z1075⟩,⟨Z2083,(R (R Z5764 u36 36) u48 48),Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z6498,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z4298 u48 48) u86 86),Z7432,(R (R Z374 u6 6) u24 24)⟩,⟨Z1343,(R (R Z5356 u86 86) u106 106),Z1343,Z1343⟩,⟨Z2303,Z5883,Z2303,Z2303⟩,⟨Z3223,(R Z6664 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z622 15),(R Z4558 u36 36),Z7658,(R u15 Z622 15)⟩,⟨Z1511,Z5497,Z1511,Z1511⟩,⟨(R u113 Z2532 113),Z6162,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,(R Z6812 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z758,(R Z4806 u106 106),(R (R Z7841 u58 58) u116 116),Z758⟩,⟨Z1797,Z5597,Z1797,Z1797⟩,⟨(R Z2779 u38 38),(R Z6292 u58 58),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3644,(R Z7106 u58 58),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3911 u86 86),(R Z7269 u116 116),(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),(R Z5134 u48 48),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2134 u106 106),(R Z5781 u36 36),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3109,(R Z6530 u58 58),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z450 65),Z4366,(R Z7467 u58 58),(R u65 Z450 65)⟩,⟨Z1393,(R (R Z5379 u36 36) u86 86),Z1393,Z1393⟩,⟨Z2348,(R Z5980 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3249 127),(R Z6687 u58 58),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,(R Z4635 u48 48),Z7695,Z690⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5528 u48 48) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2573 113),Z6191,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,(R Z6829 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4836,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5646,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2841 127),Z6335,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3710,Z7124,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4044,Z7296,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5172 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2203,Z5829,Z2203,Z2203⟩,⟨(R u127 Z3151 127),Z6563,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4456 u48 48),Z7578,(R u76 Z496 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5413 u48 48) u86 86),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u102 Z2388 102),(R Z6022 u68 68),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3266 63),(R Z6711 u58 58),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u70 Z712 70),Z4688,(R Z7727 u116 116),(R u70 Z712 70)⟩,⟨Z1629,(R (R (R Z5547 u36 36) u48 48) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z6219,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3540,(R (R Z6883 u58 58) u68 68),Z3540,Z3540⟩⟩,⟨⟨Z935,(R Z4867 u36 36),Z935,Z935⟩,⟨(R u102 Z1905 102),(R Z5687 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,Z6420,Z2912,Z2912⟩,⟨Z3743,(R Z7169 u58 58),Z3743,Z3743⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7177,(R u1 Z5 1)⟩,⟨(R u84 Z948 84),(R (R Z4885 u48 48) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1956 102),(R Z5704 u48 48),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2947 113),Z6434,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4138,(R Z7329 u116 116),(R u65 Z238 65)⟩,⟨Z1239,(R Z5177 u106 106),Z1239,Z1239⟩,⟨Z2217,(R (R Z5839 u48 48) u106 106),Z2217,Z2217⟩,⟨(R u127 Z3163 127),Z6570,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4482,(R Z7587 u58 58),(R u15 Z531 15)⟩,⟨Z1471,(R (R Z5424 u90 90) u106 106),Z1471,Z1471⟩,⟨Z2401,Z6102,Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z6736 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z720,Z4704,(R Z7732 u58 58),Z720⟩,⟨(R u88 Z1647 88),(R Z5560 u90 90),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6225,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3566,Z7043,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R Z7226 u58 58),(R u65 Z28 65)⟩,⟨Z1032,(R Z5080 u86 86),Z1032,Z1032⟩,⟨Z2016,Z5738,Z2016,Z2016⟩,⟨(R u63 Z3023 63),Z6464,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4254 u86 86),(R Z7397 u58 58),(R u79 Z331 79)⟩,⟨Z1294,(R (R Z5337 u86 86) u90 90),Z1294,Z1294⟩,⟨(R u76 Z2275 76),(R Z5857 u48 48),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3210,(R Z6618 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u76 Z607 76),Z4532,Z7638,(R u76 Z607 76)⟩,⟨Z1500,(R Z5468 u36 36),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6136,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z6768 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),(R Z4754 u90 90),(R Z7786 u58 58),(R u79 Z746 79)⟩,⟨(R Z1736 u36 36),(R Z5580 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2750,Z6260,Z2750,Z2750⟩,⟨Z3617,Z7070,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,Z7246,(R u65 Z69 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R Z5110 u90 90),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z2095,(R (R (R Z5770 u36 36) u48 48) u106 106),Z2095,Z2095⟩,⟨Z3080,Z6512,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z415 1),Z4318,Z7439,(R u1 Z415 1)⟩,⟨Z1364,(R (R Z5363 u36 36) u86 86),Z1364,Z1364⟩,⟨Z2319,Z5911,Z2319,Z2319⟩,⟨Z3228,(R Z6670 u58 58),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4574 u36 36) u48 48),(R Z7679 u116 116),(R u79 Z646 79)⟩,⟨Z1516,(R Z5509 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R Z6168 u58 58),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3425,(R (R Z6817 u58 58) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4816 u36 36) u90 90),(R (R Z7850 u58 58) u116 116),(R u79 Z786 79)⟩,⟨Z1808,(R (R Z5610 u36 36) u106 106),Z1808,Z1808⟩,⟨(R u102 Z2791 102),Z6308,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3663,Z7112,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4006,(R Z7282 u58 58),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1165 88),Z5147,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2141,(R Z5786 u36 36),Z2141,Z2141⟩,⟨(R Z3119 u116 116),Z6536,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z476,(R Z4402 u90 90),(R Z7485 u58 58),Z476⟩,⟨Z1407,(R (R (R Z5399 u48 48) u86 86) u106 106),Z1407,Z1407⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z5992 u68 68),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3254 127),Z6696,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4652 u106 106),Z7706,(R Z696 u6 6)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5535 u90 90) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2593 u116 116),Z6198,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3498,(R (R Z6836 u68 68) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4852 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R Z5653 u36 36),Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R Z6346 u58 58),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3724,(R Z7134 u116 116),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,Z7190,(R u1 Z9 1)⟩,⟨(R u84 Z952 84),(R Z4890 u48 48),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 (R u70 Z1960 70) 102),(R Z5712 u36 36),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u113 Z2956 113),(R Z6440 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R Z4152 u36 36),Z7338,(R u102 (R u70 Z282 70) 102)⟩,⟨Z1273,(R Z5187 u48 48),Z1273,Z1273⟩,⟨Z2230,(R Z5844 u106 106),Z2230,Z2230⟩,⟨Z3175,Z6588,Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4496,(R Z7611 u58 58),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1480,(R Z5436 u106 106),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6108,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6746 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4710 u48 48),(R Z7745 u116 116),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5565 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6230 u58 58),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,Z7049,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,Z7233,(R u65 Z32 65)⟩,⟨Z1049,(R Z5085 u86 86),Z1049,Z1049⟩,⟨(R Z2025 u104 104),(R Z5747 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3045 127),Z6486,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4270 u86 86),Z7423,(R u79 Z343 79)⟩,⟨Z1302,(R Z5341 u86 86),Z1302,Z1302⟩,⟨Z2285,(R Z5864 u48 48),Z2285,Z2285⟩,⟨Z3215,Z6624,Z3215,Z3215⟩⟩,⟨⟨(R u76 Z614 76),(R Z4540 u48 48),(R Z7642 u58 58),(R u76 Z614 76)⟩,⟨Z1504,(R Z5481 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2525 113),Z6148,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R Z6783 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),(R Z4764 u48 48),(R Z7807 u58 58),(R u79 Z750 79)⟩,⟨(R Z1762 u106 106),(R Z5584 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2768,Z6280,Z2768,Z2768⟩,⟨Z3632,(R Z7079 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,Z7253,(R u1 Z89 1)⟩,⟨Z1129,(R Z5114 u90 90),Z1129,Z1129⟩,⟨Z2121,(R Z5774 u36 36),Z2121,Z2121⟩,⟨(R Z3093 u58 58),Z6519,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4342 u106 106),(R Z7443 u58 58),(R u65 Z434 65)⟩,⟨Z1371,(R Z5371 u86 86),Z1371,Z1371⟩,⟨Z2339,(R Z5951 u58 58),Z2339,Z2339⟩,⟨(R u63 Z3237 63),Z6676,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4588 u36 36),(R Z7684 u58 58),(R u79 Z657 79)⟩,⟨Z1520,(R Z5515 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2542 49),Z6175,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z6821 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4823 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1813,(R Z5625 u106 106),Z1813,Z1813⟩,⟨Z2806,Z6314,Z2806,Z2806⟩,⟨Z3690,Z7116,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R Z4022 u106 106),(R Z7286 u58 58),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1181,(R Z5152 u36 36),Z1181,Z1181⟩,⟨Z2149,(R Z5818 u106 106),Z2149,Z2149⟩,⟨(R Z3123 u116 116),Z6548,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4416 u90 90),Z7568,(R Z480 u12 12)⟩,⟨Z1427,(R (R Z5404 u48 48) u86 86),Z1427,Z1427⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6000 u68 68),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 Z3258 127),(R Z6702 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,(R (R Z4660 u48 48) u106 106),Z7710,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5539 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z6203,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R Z6846 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R Z886 u20 20),(R Z4860 u36 36),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1893 u38 38),(R (R Z5665 u36 36) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2862 40),Z6407,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3730,(R Z7144 u58 58),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,Z7198,(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4898 u48 48),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u102 (R u70 Z1970 70) 102),(R Z5716 u36 36),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨Z3002,(R Z6446 u58 58),Z3002,Z3002⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z4172,Z7344,(R u102 (R u70 Z291 70) 102)⟩,⟨(R Z1283 u90 90),(R (R Z5317 u36 36) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2240,(R (R Z5848 u48 48) u106 106),Z2240,Z2240⟩,⟨(R Z3198 u58 58),Z6595,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z555 79),Z4510,(R Z7629 u58 58),(R u79 Z555 79)⟩,⟨Z1491,(R Z5447 u106 106),Z1491,Z1491⟩,⟨(R Z2501 u104 104),Z6118,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3299 127),(R Z6752 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4716 u48 48),Z7761,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5571 u90 90) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6242,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3593,Z7055,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7237 u58 58),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),(R Z5092 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z2040 40),(R (R Z5761 u36 36) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3056 127),Z6494,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,(R (R Z4286 u86 86) u106 106),Z7429,Z353⟩,⟨(R Z1311 u58 58),(R Z5350 u86 86),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2289 u106 106),(R Z5870 u48 48),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3220,Z6654,Z3220,Z3220⟩⟩,⟨⟨Z618,Z4548,Z7650,Z618⟩,⟨Z1508,(R Z5491 u106 106),Z1508,Z1508⟩,⟨(R u113 Z2529 113),(R Z6158 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z6806 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),(R Z4796 u86 86),(R Z7815 u116 116),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R Z5588 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2776 u38 38),Z6288,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3639,Z7098,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,Z7261,(R u1 Z102 1)⟩,⟨(R Z1151 u24 24),Z5127,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5778 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3100,Z6526,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z446 65),Z4358,(R Z7452 u58 58),(R u65 Z446 65)⟩,⟨Z1389,(R (R Z5376 u36 36) u86 86),Z1389,Z1389⟩,⟨Z2344,(R Z5966 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3242 63),Z6684,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z669,Z4632,Z7691,Z669⟩,⟨Z1536,(R (R Z5522 u36 36) u90 90),Z1536,Z1536⟩,⟨(R u49 Z2548 49),Z6186,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,(R (R Z6826 u68 68) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z811,(R Z4828 u36 36),Z811,Z811⟩,⟨Z1846,(R Z5637 u106 106),Z1846,Z1846⟩,⟨(R u127 Z2834 127),Z6326,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3701,Z7120,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4036 u48 48),(R Z7290 u116 116),(R u1 Z213 1)⟩,⟨(R u88 Z1216 88),(R Z5156 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2159 u58 58),(R Z5824 u48 48),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u63 Z3137 63),(R Z6559 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z484,(R Z4444 u106 106),(R Z7575 u116 116),Z484⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5409 u86 86),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u102 Z2382 102),(R Z6016 u68 68),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3263 127),(R (R Z6707 u58 58) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z709,Z4676,(R Z7722 u58 58),Z709⟩,⟨Z1606,(R (R (R Z5544 u36 36) u90 90) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z6214,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3533,(R (R Z6878 u68 68) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4864 u36 36) u48 48),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u102 Z1899 102),(R Z5670 u36 36),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u88 Z2889 88),Z6414,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3738,(R Z7166 u58 58),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,Z7216,(R u65 Z24 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5075 u86 86),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u40 Z1980 40),(R (R Z5734 u48 48) u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6454,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4182,(R Z7352 u58 58),(R u15 Z309 15)⟩,⟨Z1289,(R (R Z5329 u86 86) u90 90),Z1289,Z1289⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z5853 u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R Z3202 u58 58),Z6608,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u76 Z595 76),Z4522,Z7633,(R u76 Z595 76)⟩,⟨Z1495,(R Z5457 u106 106),Z1495,Z1495⟩,⟨(R Z2505 u104 104),Z6127,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3318,(R Z6762 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),Z4726,(R Z7766 u116 116),(R u79 Z742 79)⟩,⟨Z1712,(R Z5576 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z6252,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,(R Z7065 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,Z7242,(R u1 Z45 1)⟩,⟨Z1081,(R Z5104 u90 90),Z1081,Z1081⟩,⟨Z2084,(R Z5766 u36 36),Z2084,Z2084⟩,⟨(R u127 Z3063 127),Z6500,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z4300 u48 48) u86 86),(R Z7433 u58 58),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1356,(R (R Z5359 u48 48) u86 86),Z1356,Z1356⟩,⟨Z2304,Z5890,Z2304,Z2304⟩,⟨Z3224,Z6666,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z630 15),(R Z4560 u36 36),(R Z7659 u58 58),(R u15 Z630 15)⟩,⟨Z1512,(R Z5503 u48 48),Z1512,Z1512⟩,⟨(R u113 Z2533 113),Z6163,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3413,(R Z6813 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z760 15),(R Z4809 u48 48),(R Z7842 u58 58),(R u15 Z760 15)⟩,⟨Z1798,(R Z5598 u36 36),Z1798,Z1798⟩,⟨Z2781,Z6298,Z2781,Z2781⟩,⟨Z3645,Z7107,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3959 u48 48),Z7270,(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),Z5137,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2135,(R Z5782 u36 36),Z2135,Z2135⟩,⟨Z3110,(R Z6531 u58 58),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z452 65),(R Z4374 u90 90),(R Z7478 u58 58),(R u65 Z452 65)⟩,⟨Z1394,(R (R Z5380 u36 36) u86 86),Z1394,Z1394⟩,⟨Z2354,(R Z5984 u68 68),Z2354,Z2354⟩,⟨(R u127 Z3250 127),(R Z6688 u58 58),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4636 u48 48),(R Z7696 u58 58),(R Z692 u6 6)⟩,⟨(R Z1549 u90 90),(R Z5530 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2574 113),Z6192,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3491,(R Z6830 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4839 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5647 u48 48),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2846 127),Z6336,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3715,(R Z7125 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4046,Z7305,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u88 Z1228 88),(R Z5173 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2204,(R Z5832 u48 48),Z2204,Z2204⟩,⟨(R u127 Z3152 127),Z6564,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4466,Z7583,(R (R Z510 u90 90) u106 106)⟩,⟨Z1447,(R (R Z5414 u48 48) u86 86),Z1447,Z1447⟩,⟨(R u102 Z2389 102),(R Z6024 u68 68),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3268 63),(R Z6712 u58 58),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u70 Z714 70),Z4692,Z7728,(R u70 Z714 70)⟩,⟨(R Z1630 u24 24),(R (R Z5548 u36 36) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2645 u116 116),Z6220,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3542,Z7038,Z3542,Z3542⟩⟩,⟨⟨(R Z938 u20 20),(R Z4876 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1906 102),(R (R Z5689 u48 48) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2932 49),Z6426,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3745,(R Z7170 u116 116),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,(R Z7185 u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z949 84),(R Z4886 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5709 u36 36),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u113 Z2952 113),Z6436,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4142,(R Z7331 u58 58),(R u65 Z239 65)⟩,⟨Z1247,Z5178,Z1247,Z1247⟩,⟨Z2223,(R Z5840 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3164 127),Z6572,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4484,(R Z7594 u116 116),(R Z536 u12 12)⟩,⟨Z1473,(R (R Z5427 u48 48) u90 90),Z1473,Z1473⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6103,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6737 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4706,Z7733,(R u15 Z726 15)⟩,⟨(R u88 Z1649 88),(R Z5561 u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6226,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3572,Z7045,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,Z7227,(R u65 Z29 65)⟩,⟨Z1038,(R (R Z5081 u86 86) u106 106),Z1038,Z1038⟩,⟨Z2019,(R Z5739 u48 48),Z2019,Z2019⟩,⟨(R u63 Z3024 63),Z6472,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4258 u86 86) u90 90),Z7411,(R u79 Z335 79)⟩,⟨Z1296,(R (R Z5338 u86 86) u90 90),Z1296,Z1296⟩,⟨Z2276,(R Z5858 u48 48),Z2276,Z2276⟩,⟨Z3212,(R Z6619 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u76 Z610 76),Z4534,Z7639,(R u76 Z610 76)⟩,⟨Z1501,(R (R Z5469 u36 36) u48 48),Z1501,Z1501⟩,⟨(R u49 Z2516 49),Z6138,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,(R Z6777 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),Z4757,Z7792,(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),(R (R Z5581 u48 48) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,Z6264,Z2753,Z2753⟩,⟨Z3618,Z7071,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7247 u58 58),(R u65 Z70 65)⟩,⟨(R Z1098 u24 24),(R (R Z5111 u48 48) u90 90),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2096,(R (R Z5771 u36 36) u106 106),Z2096,Z2096⟩,⟨Z3088,Z6514,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z421 1),Z4322,Z7440,(R u1 Z421 1)⟩,⟨Z1366,(R (R Z5366 u86 86) u106 106),Z1366,Z1366⟩,⟨Z2326,Z5918,Z2326,Z2326⟩,⟨Z3229,(R Z6671 u58 58),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4576 u36 36) u48 48),Z7680,(R u79 Z647 79)⟩,⟨Z1517,(R Z5510 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2538 113),Z6170,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R Z6818 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4819 u90 90) u106 106),(R Z7851 u58 58),(R u79 Z787 79)⟩,⟨Z1809,(R (R Z5613 u36 36) u48 48),Z1809,Z1809⟩,⟨(R u102 Z2793 102),Z6310,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3665,Z7113,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4008,Z7283,(R (R Z164 u20 20) u36 36)⟩,⟨Z1167,(R Z5149 u36 36),Z1167,Z1167⟩,⟨Z2143,(R Z5787 u36 36),Z2143,Z2143⟩,⟨Z3120,Z6538,Z3120,Z3120⟩⟩,⟨⟨Z477,(R (R Z4406 u48 48) u90 90),(R Z7486 u116 116),Z477⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5400 u86 86) u106 106),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z5994 u68 68),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3255 127),(R Z6697 u58 58),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4654 u106 106),Z7707,(R Z697 u6 6)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5536 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6199,Z2594,Z2594⟩,⟨Z3500,(R Z6837 u68 68),Z3500,Z3500⟩⟩,⟨⟨Z864,(R Z4855 u48 48),Z864,Z864⟩,⟨Z1887,(R Z5656 u106 106),Z1887,Z1887⟩,⟨Z2855,(R Z6348 u58 58),Z2855,Z2855⟩,⟨Z3725,Z7135,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3794,Z7191,(R u1 Z10 1)⟩,⟨(R u84 Z953 84),Z4892,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u102 Z1967 102),(R (R Z5713 u36 36) u48 48),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2958 113),Z6442,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 Z284 70),Z4158,Z7341,(R u70 Z284 70)⟩,⟨Z1274,(R Z5188 u48 48),Z1274,Z1274⟩,⟨Z2236,(R Z5845 u106 106),Z2236,Z2236⟩,⟨Z3177,(R Z6590 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4498 u48 48),(R Z7626 u58 58),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1481,(R Z5439 u48 48),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6110,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),(R (R Z6747 u58 58) u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4711 u48 48),(R Z7747 u58 58),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5567 u90 90) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6231 u58 58),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3585,(R Z7050 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7234,(R u65 Z34 65)⟩,⟨Z1063,(R Z5086 u86 86),Z1063,Z1063⟩,⟨(R Z2027 u104 104),(R Z5748 u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3049 127),Z6488,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4272 u86 86),Z7424,(R u79 Z344 79)⟩,⟨Z1305,(R (R Z5342 u36 36) u86 86),Z1305,Z1305⟩,⟨(R u76 Z2286 76),(R Z5865 u48 48),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3216,(R Z6626 u58 58),Z3216,Z3216⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4542,Z7646,(R u76 (R Z615 u68 68) 76)⟩,⟨Z1505,(R Z5484 u48 48),Z1505,Z1505⟩,⟨(R u113 Z2526 113),Z6150,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R (R Z6790 u68 68) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),Z4767,(R Z7811 u58 58),(R u79 Z751 79)⟩,⟨Z1765,(R Z5585 u90 90),Z1765,Z1765⟩,⟨Z2771,(R Z6282 u116 116),Z2771,Z2771⟩,⟨Z3633,Z7080,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R Z7254 u116 116),(R u1 Z90 1)⟩,⟨Z1141,(R Z5117 u36 36),Z1141,Z1141⟩,⟨Z2122,(R (R Z5775 u36 36) u48 48),Z2122,Z2122⟩,⟨(R Z3094 u58 58),Z6520,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4350,Z7449,(R u65 Z437 65)⟩,⟨Z1381,(R Z5372 u86 86),Z1381,Z1381⟩,⟨Z2341,(R Z5960 u68 68),Z2341,Z2341⟩,⟨(R u63 Z3238 63),(R Z6680 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4621 u106 106),(R Z7685 u116 116),(R u79 Z658 79)⟩,⟨Z1525,(R (R Z5517 u48 48) u90 90),Z1525,Z1525⟩,⟨(R u49 Z2544 49),Z6176,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R Z6823 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4824 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1814,(R Z5628 u48 48),Z1814,Z1814⟩,⟨(R u63 Z2814 63),Z6316,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3691,(R Z7117 u58 58),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z194,Z4026,(R Z7287 u116 116),Z194⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5153 u36 36) u48 48),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2151,(R (R Z5819 u48 48) u106 106),Z2151,Z2151⟩,⟨Z3124,Z6552,Z3124,Z3124⟩⟩,⟨⟨(R Z481 u12 12),(R Z4418 u90 90),Z7569,(R Z481 u12 12)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5405 u86 86),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u102 Z2376 102),(R Z6008 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3259 127),(R Z6703 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4662 u106 106),Z7719,(R u70 Z705 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5540 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6204,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3527,(R (R Z6847 u58 58) u68 68),Z3527,Z3527⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4861 u36 36) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1894 u38 38),(R Z5666 u36 36),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2865 40),Z6408,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3733,(R Z7149 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R Z7199 u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),(R Z4899 u48 48),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5725 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z3012 u106 106),(R Z6448 u58 58),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4174 u48 48),Z7349,(R (R u70 Z294 70) u86 86)⟩,⟨(R Z1285 u90 90),(R (R Z5323 u48 48) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,(R (R Z5849 u48 48) u106 106),Z2241,Z2241⟩,⟨(R Z3199 u58 58),Z6596,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z556 79),Z4512,(R Z7630 u116 116),(R u79 Z556 79)⟩,⟨Z1492,Z5449,Z1492,Z1492⟩,⟨(R Z2502 u104 104),Z6120,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3300 127),(R Z6753 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4718 u48 48),(R Z7762 u58 58),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5572 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z6244,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3594,Z7056,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7238,(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R Z5095 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5762 u36 36),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3057 127),Z6495,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4294 u86 86),Z7430,(R u40 Z360 40)⟩,⟨(R Z1314 u58 58),(R Z5352 u86 86),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2295,(R Z5871 u48 48),Z2295,Z2295⟩,⟨Z3221,Z6656,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z620 15),Z4550,(R Z7651 u58 58),(R u15 Z620 15)⟩,⟨Z1509,(R Z5492 u106 106),Z1509,Z1509⟩,⟨(R u113 Z2530 113),(R Z6159 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z6807 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z755 79),Z4801,(R Z7836 u58 58),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),(R Z5591 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2777 u38 38),(R Z6290 u58 58),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3641,(R Z7104 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R Z7262 u116 116),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z5128 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),(R (R Z5779 u36 36) u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3101,Z6527,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z447 65),Z4362,Z7457,(R u65 Z447 65)⟩,⟨Z1390,(R (R Z5377 u36 36) u86 86),Z1390,Z1390⟩,⟨Z2345,(R Z5968 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R Z6685 u58 58),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,(R Z4633 u48 48),Z7693,Z671⟩,⟨Z1542,(R Z5524 u90 90),Z1542,Z1542⟩,⟨(R u49 Z2551 49),Z6188,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,(R Z6827 u68 68),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4832,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5638,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2837 127),Z6330,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3703,Z7122,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4038,(R (R Z7291 u58 58) u116 116),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5165 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2160 u58 58),Z5825,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u63 Z3139 63),(R Z6560 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4450,Z7576,(R Z485 u12 12)⟩,⟨(R u84 Z1438 84),(R Z5410 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u102 Z2383 102),(R (R Z6018 u68 68) u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,(R (R Z6708 u58 58) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z710,(R Z4678 u48 48),Z7725,Z710⟩,⟨(R Z1627 u24 24),(R (R Z5545 u36 36) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),Z6216,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R (R Z6880 u58 58) u68 68),Z3536,Z3536⟩⟩,⟨⟨Z917,(R Z4865 u36 36),Z917,Z917⟩,⟨(R u102 Z1900 102),(R Z5671 u36 36),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u88 Z2900 88),Z6416,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3739,(R Z7167 u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,Z7217,(R u65 Z25 65)⟩,⟨Z1023,(R Z5076 u86 86),Z1023,Z1023⟩,⟨(R u40 Z1981 40),(R Z5735 u106 106),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6456,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z314 15),Z4184,(R Z7361 u58 58),(R u15 Z314 15)⟩,⟨Z1290,(R (R (R Z5330 u36 36) u86 86) u90 90),Z1290,Z1290⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z5854,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R Z3203 u58 58),Z6610,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u76 Z601 76),Z4524,Z7634,(R u76 Z601 76)⟩,⟨Z1496,(R Z5465 u36 36),Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6128,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R (R Z6763 u58 58) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z743 79),Z4730,(R (R Z7767 u58 58) u116 116),(R u79 Z743 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5577 u48 48) u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),Z6254,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,Z7066,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3873,Z7243,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1083,(R (R Z5105 u36 36) u90 90),Z1083,Z1083⟩,⟨Z2086,(R Z5767 u36 36),Z2086,Z2086⟩,⟨Z3068,Z6502,Z3068,Z3068⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4308 u86 86),Z7434,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1361,(R Z5360 u86 86),Z1361,Z1361⟩,⟨Z2312,Z5895,Z2312,Z2312⟩,⟨Z3225,Z6667,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4564 u36 36) u106 106),Z7662,(R u15 Z632 15)⟩,⟨Z1513,(R Z5504 u48 48),Z1513,Z1513⟩,⟨(R u113 Z2534 113),Z6164,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R Z6814 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),(R Z4813 u90 90),(R Z7845 u58 58),(R u15 Z761 15)⟩,⟨Z1799,(R Z5601 u106 106),Z1799,Z1799⟩,⟨(R u102 Z2782 102),Z6304,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3649,Z7108,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R Z7271 u58 58),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),(R Z5138 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2137,(R (R Z5783 u36 36) u48 48),Z2137,Z2137⟩,⟨Z3113,(R Z6532 u58 58),Z3113,Z3113⟩⟩,⟨⟨Z455,(R Z4378 u90 90),(R Z7480 u116 116),Z455⟩,⟨Z1395,(R (R Z5381 u36 36) u86 86),Z1395,Z1395⟩,⟨Z2355,(R Z5986 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3251 127),(R Z6691 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4644,Z7699,(R Z693 u6 6)⟩,⟨(R Z1550 u86 86),(R Z5531 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2575 113),Z6194,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,(R Z6833 u68 68),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4845 u48 48),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5648 u48 48),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2847 127),(R Z6338 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,Z7126,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4126 u86 86),(R Z7306 u58 58),(R u65 Z232 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5174 u48 48) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2210,(R Z5833 u48 48),Z2210,Z2210⟩,⟨(R u127 Z3153 127),(R Z6566 u58 58),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,Z4470,Z7584,Z512⟩,⟨Z1452,(R Z5415 u86 86),Z1452,Z1452⟩,⟨Z2390,(R (R Z6026 u58 58) u68 68),Z2390,Z2390⟩,⟨(R u63 Z3269 63),(R Z6731 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4694 u48 48),(R Z7729 u58 58),(R u70 Z715 70)⟩,⟨(R Z1631 u24 24),(R (R Z5549 u36 36) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2658,(R Z6222 u116 116),Z2658,Z2658⟩,⟨Z3543,Z7040,Z3543,Z3543⟩⟩,⟨⟨(R Z939 u20 20),(R Z4879 u48 48),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1911,Z5693,Z1911,Z1911⟩,⟨(R u113 Z2940 113),Z6428,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3746,(R (R Z7171 u58 58) u116 116),Z3746,Z3746⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35861 ok35861)
