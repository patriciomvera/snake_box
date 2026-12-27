import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s31891 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 8560117987306438590472) (lf 57349)) (node (lf 1400995) (lf 1117024662070427760) (lf 8117450201319434911804) (lf 1400995)) (node (lf 98531217821735768226848834) (lf 981880382318805038) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274535) (lf 105014500835364) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520453) (lf 3285391) (lf 882782498147827724) (lf 11342520453)) (node (lf 6862972516324592599178) (lf 117653516124176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071978770998051014) (lf 1117024657037197376) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211049) (lf 1098983323848310826) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 8117450179329202356244) (lf 14161207443)) (node (lf 1089973376418857106) (lf 1008892084881031196) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12544308438262509879364) (lf 9150593984532266614870) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445854497302812360888) (lf 1004423675799896124) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521677) (lf 107214866579514) (lf 9002812839971183280166) (lf 51129505521677)) (node (lf 103916399648939) (lf 8264925065921484406828) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294605) (lf 860288693293219852) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293443) (lf 1044950569250971730) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3375437) (lf 9002920909869565952008) (lf 1335435)) (node (lf 127005875364007) (lf 954855485616750608) (lf 909834882237677636) (lf 127005875364007)) (node (lf 57729259986953) (lf 954863182198439990) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 111057050353700) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 3416479) (lf 8117513225325939146764) (lf 1155085)) (node (lf 12684992683) (lf 981902372551442448) (lf 12684992683) (lf 12684992683)) (node (lf 62127843418185) (lf 1008923970718318664) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846315731) (lf 97862910869554) (lf 16846315731) (lf 16846315731))) (node (node (lf 954848892909928580) (lf 783720904101576748) (lf 846767993437601828) (lf 954848892909928580)) (node (lf 7852204069) (lf 774711499985092648) (lf 7852204069) (lf 7852204069)) (node (lf 134705007206549) (lf 115461539487826) (lf 134705007206549) (lf 134705007206549)) (node (lf 2105589) (lf 990899676537126980) (lf 2105589) (lf 2105589))) (node (node (lf 121506840682637) (lf 123158389325888) (lf 8560136020396645777450) (lf 121506840682637)) (node (lf 4094124077) (lf 8855274919476792344620) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1004418175020449804) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 6789032397843495747592) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3277139) (lf 846753699786424332) (lf 9463472261)) (node (lf 57727112241161) (lf 819750793317302288) (lf 1044943972181082182) (lf 57727112241161)) (node (lf 129207314800843) (lf 102259682246714) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 134155384815652) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 102265520603152) (lf 9002758786880050085908) (lf 1171471)) (node (lf 8781505959233624260750) (lf 6862963500321660567580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63227757764691) (lf 1008922871206674508) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130791) (lf 882806688410271800) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237141) (lf 1080958479508570156) (lf 1044932977064558628) (lf 1237141)) (node (lf 101717107957911) (lf 92364077531176) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101255893) (lf 1004403881100640264) (lf 15101255893) (lf 15101255893)) (node (lf 2105595) (lf 990900782491205702) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 116561319460940) (lf 9002920932959310135346) (lf 188431)) (node (lf 516143) (lf 954857684640301100) (lf 516143) (lf 516143)) (node (lf 12987084341976450695200) (lf 860280997248581652) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162411) (lf 7748299118475156291592) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 9002812825677532119052) (lf 11208302727)) (node (lf 127555698237606) (lf 102258876825616) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132458639373) (lf 113254932774976) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 1099000915765919782) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 131954482479120) (lf 7748461254658811691028) (lf 44531361882121)) (node (lf 7583670289) (lf 837755297430192156) (lf 7583670289) (lf 7583670289)) (node (lf 8929206034056162730178) (lf 8265105228598277226574) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259417144) (lf 1098983324787834936) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959660571) (lf 1080971124630487086) (lf 107757508788260) (lf 3959660571)) (node (lf 66524279136297) (lf 1080956277062467624) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961242) (lf 1044909887320743944) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034801) (lf 1044946171204460618) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826959) (lf 1008922875703066708) (lf 9002893914660080746552) (lf 1826959)) (node (lf 1613893) (lf 8855256906177794457646) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 909808494965243924) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 6789149491433807593480) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 846751502105542664) (lf 155659)) (node (lf 1368103) (lf 85766202163216) (lf 8560181066288524214332) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 8855392014166615818286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 122607492284452) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033271307) (lf 3506545) (lf 9002893890470824935436) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 113254932774928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 119852807848008) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 860290894866645042) (lf 17248952553) (lf 17248952553))) (node (node (lf 7748434236364146507923) (lf 878301994170105896) (lf 8560181044298291658772) (lf 7748434236364146507923)) (node (lf 3825623061) (lf 8043708243428550230044) (lf 3825623061) (lf 3825623061)) (node (lf 14295916693) (lf 122605479125012) (lf 14295916693) (lf 14295916693)) (node (lf 2056435) (lf 1098983325056270396) (lf 2056435) (lf 2056435))) (node (node (lf 51131384569869) (lf 1080966176089964602) (lf 8560118003799113007142) (lf 51131384569869)) (node (lf 138001394393259) (lf 819749695013699628) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767837) (lf 1004406080392364044) (lf 53332555767837) (lf 53332555767837)) (node (lf 3211529) (lf 1099000918718709842) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 9003001974662858768392) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1116985074618007568) (lf 945863679390908484) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 1116992771199696950) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803303) (lf 14965932068) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42334217805837) (lf 3441023) (lf 828743699055018004) (lf 42334217805837)) (node (lf 1433647) (lf 1080987063388209168) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 1080983764853276744) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 990896933328093234) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 878304193461829676) (lf 846770192460890148) (lf 5838921751)) (node (lf 7852236821) (lf 9150359772062875484200) (lf 7852236821) (lf 7852236821)) (node (lf 47834326425623) (lf 630578720997998600) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007229) (lf 1044957722250641476) (lf 2007229) (lf 2007229))) (node (node (lf 121508719730829) (lf 136352529055808) (lf 891806190077001770) (lf 121508719730829)) (node (lf 4362575901) (lf 954857684640202796) (lf 4362575901) (lf 4362575901)) (node (lf 778331) (lf 1044940126306500620) (lf 778331) (lf 778331)) (node (lf 3440927) (lf 630578719991365640) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 1044912086343516172) (lf 13221601413)) (node (lf 31338833158153) (lf 95662612267024) (lf 990902974870585418) (lf 31338833158153)) (node (lf 1053955576127045770) (lf 1008908577555447866) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925291) (lf 1004403883113906214) (lf 1925291) (lf 1925291))) (node (node (lf 5301985295) (lf 13086818320) (lf 6936777493816350752788) (lf 5301985295)) (node (lf 7583686701) (lf 7600833263271384809500) (lf 7583686701) (lf 7583686701)) (node (lf 102157552558725185994768402) (lf 1008923970718318668) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880247) (lf 1004411580903374904) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805747849) (lf 878301994572759086) (lf 101160438923300) (lf 10805747849)) (node (lf 135801968418983) (lf 1008898681950699560) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843415) (lf 1004410478170505224) (lf 1843415) (lf 1843415)) (node (lf 2105535) (lf 1044957722384859206) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 123158389325900) (lf 9002956961756329164850) (lf 1319063)) (node (lf 4362575929) (lf 1080958476085723180) (lf 4362575929) (lf 4362575929)) (node (lf 1153045214564941984) (lf 860288693830090772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359023) (lf 747672307484622856) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 828739302619283468) (lf 11208417415)) (node (lf 127555698237576) (lf 4832362512) (lf 127555698237576) (lf 127555698237576)) (node (lf 44535523139655) (lf 123151745384512) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 1004406082405629994) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 878297595318222876) (lf 7231970434992514236436) (lf 1204243)) (node (lf 7583834129) (lf 85766739329052) (lf 7583834129) (lf 7583834129)) (node (lf 8929206034056095482002) (lf 8265105231896812109908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130793) (lf 882808887433527356) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361547) (lf 107214598111286) (lf 1098986069003108388) (lf 10537361547)) (node (lf 66524816023593) (lf 8855401018067335692328) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733373595) (lf 860268902083624972) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657969217) (lf 1099000918181838922) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830173) (lf 1008923975214694486) (lf 9002902921859335503928) (lf 6509830173)) (node (lf 97926681079912863791333380) (lf 8855274920576303972398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 122605479264276) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 6936741458422261956616) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 882780299124572168) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1116978477548142608) (lf 1044938474622943292) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 100060390490166) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 122608163455012) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3375481) (lf 909804095912099852) (lf 11476770955)) (node (lf 3020251149) (lf 123151745384464) (lf 3020251149) (lf 3020251149)) (node (lf 44535523155985) (lf 963883575726948424) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 882803389875388466) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046450943836164) (lf 107213658587176) (lf 1044916484390387732) (lf 10182981046450943836164)) (node (lf 7852236851) (lf 8043744272225569259548) (lf 7852236851) (lf 7852236851)) (node (lf 14832804037) (lf 105015306608690) (lf 14832804037) (lf 14832804037)) (node (lf 16846315739) (lf 1004411581708681284) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280076) (lf 13086851136) (lf 1044926379995037734) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 8043600165833586163756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105180088500219139439820828) (lf 891789698409218060) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3195149) (lf 1098999263142862940) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 6936642381429482881036) (lf 2483101701)) (node (lf 31338833174565) (lf 94562832187408) (lf 8117513256112264724548) (lf 31338833174565)) (node (lf 50033081294923) (lf 8265123229802647207990) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549880550) (lf 120959097602084) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 95118293049483) (lf 107212852920336) (lf 81369229459476) (lf 95118293049483)) (node (lf 96218744414351) (lf 6862945485923151052828) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 1117024657037197384) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662549) (lf 1044932977064927282) (lf 16443662549) (lf 16443662549))) (node (node (lf 1761431) (lf 107213927055404) (lf 93463857414180) (lf 1761431)) (node (lf 11363716799950965997588) (lf 7822203205952626606120) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 14430134471) (lf 1004384089891045384) (lf 14430134471) (lf 14430134471)) (node (lf 1056891) (lf 909835982755938374) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939724) (lf 117660831105096) (lf 828760193340211250) (lf 8117414157133615939724)) (node (lf 12685107373) (lf 1080958476085624876) (lf 12685107373) (lf 12685107373)) (node (lf 1827035) (lf 1098955282677751820) (lf 1827035) (lf 1827035)) (node (lf 3195173) (lf 6272559592575707807752) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 6789167508031340363788) (lf 1006706695)) (node (lf 7046897705) (lf 1008901980485435408) (lf 9002956974950468698186) (lf 7046897705)) (node (lf 51132727140427) (lf 8265105217603160948794) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250155) (lf 1004411579695415334) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 113262784528400) (lf 7748434233061047418900) (lf 13892706439)) (node (lf 4362461201) (lf 8264916049926136627228) (lf 4362461201) (lf 4362461201)) (node (lf 120410953392339) (lf 1080983764853276748) (lf 120410953392339) (lf 120410953392339)) (node (lf 9150697582724241866934) (lf 122607895183416) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220745) (lf 107214061240366) (lf 891816085010481188) (lf 1220745)) (node (lf 9076653869361651826838) (lf 927833887450136616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040021) (lf 1004413776705437704) (lf 2040021) (lf 2040021)) (node (lf 2056383) (lf 111063492853834) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 963883583041880142) (lf 846777890384609336) (lf 1269911)) (node (lf 565315) (lf 8855392013067104190508) (lf 565315) (lf 565315)) (node (lf 876647) (lf 1004406080929234964) (lf 876647) (lf 876647)) (node (lf 3309873) (lf 846751500763168776) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3162467) (lf 7231970430594467725324) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 117653516058640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100948774286038799349235726) (lf 1080977167783411776) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194287) (lf 1004413778987139114) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422773267) (lf 107212853313564) (lf 7748479269057321205780) (lf 3422773267)) (node (lf 3959873587) (lf 85767007830044) (lf 3959873587) (lf 3959873587)) (node (lf 51132995624981) (lf 8855419056655101018196) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018101) (lf 909830485197799484) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111123) (lf 963877534855512118) (lf 111056043720740) (lf 14698111123)) (node (lf 16711622825) (lf 6715398563727063498796) (lf 16711622825) (lf 16711622825)) (node (lf 8191345281055680184474) (lf 76972189581324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105569) (lf 120952655151184) (lf 2105569) (lf 2105569))) (node (node (lf 1319069) (lf 1008926174237950042) (lf 990893079265935416) (lf 1319069)) (node (lf 13222035588) (lf 954858784151830574) (lf 13222035588) (lf 13222035588)) (node (lf 7047258181) (lf 990873288258060308) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 8560054936911655288840) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 891787498379329544) (lf 1204359)) (node (lf 127005338443943) (lf 92363272028176) (lf 891820483728162884) (lf 127005338443943)) (node (lf 57729259987013) (lf 100060658991158) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 108864469516324) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476885643) (lf 3506553) (lf 945832893065330700) (lf 11476885643)) (node (lf 3020201997) (lf 1008919572671741968) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192783) (lf 981901273039798344) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662547) (lf 909832140035276850) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 963877533915988008) (lf 9002956945263654748180) (lf 10537312389)) (node (lf 4094107685) (lf 6715389554328785485864) (lf 4094107685) (lf 4094107685)) (node (lf 14295802005) (lf 122608834625599) (lf 14295802005) (lf 14295802005)) (node (lf 16846119099) (lf 122608700489796) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186381) (lf 117658683621440) (lf 7231970447087142141994) (lf 103914386186381)) (node (lf 1548349) (lf 837764093523214380) (lf 1548349) (lf 1548349)) (node (lf 14832853205) (lf 105012756348940) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 1099005867393450088) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 9002677717688710758412) (lf 4630618117)) (node (lf 2751782921) (lf 963864884028997648) (lf 9003056050843736145988) (lf 2751782921)) (node (lf 99739700883462732043010058) (lf 954865381221597242) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549880488) (lf 127550328922148) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 94567463469188) (lf 95668450738192) (lf 1098959680723779604) (lf 94567463469188)) (node (lf 855780147877691534) (lf 8264898035527627112476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 101553901350691461298487312) (lf 1008919572671742028) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147479) (lf 1099000916571226162) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 963877534184423468) (lf 846774590507466788) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 9150404808059149271080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 1004393985495842824) (lf 14430036119) (lf 14430036119)) (node (lf 1007727) (lf 122608834707526) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 131952334995528) (lf 882803388868755506) (lf 270351)) (node (lf 1564735) (lf 1008900880974020652) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 122605478903828) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 7231790284410349322248) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 765688907835981836) (lf 4764917767)) (node (lf 128105521160359) (lf 100060390408208) (lf 1098999263142838352) (lf 128105521160359)) (node (lf 51132458688525) (lf 117653516124224) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925293) (lf 1004418176765280294) (lf 1925293) (lf 1925293))) (node (node (lf 1140973581) (lf 119859854393360) (lf 7231952420594004721684) (lf 1140973581)) (node (lf 3020234769) (lf 783712101364776988) (lf 3020234769) (lf 3020234769)) (node (lf 133605361377491) (lf 1117024657037197388) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 1004423675531460664) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1515681) (lf 963877534318641198) (lf 990895278289027108) (lf 1515681)) (node (lf 3825655849) (lf 927833887450169384) (lf 3825655849) (lf 3825655849)) (node (lf 51133398278219) (lf 945830694914506760) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 1004418179181199434) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 1080977171206242382) (lf 882806687403638840) (lf 1237135)) (node (lf 1614019) (lf 9150666019036560490540) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 891817739512496148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 74772159692808) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205152082650513412) (lf 3178857) (lf 8560136003903971360780) (lf 9740205152082650513412)) (node (lf 102815948431499) (lf 136347495432208) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 1080981565829988416) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 990885382885965866) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 981870486713819164) (lf 7305793440084505690132) (lf 10403094675)) (node (lf 133603213598867) (lf 927827290380402716) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045637) (lf 8265123247394833252438) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249018089) (lf 122608163618876) (lf 17249018089) (lf 17249018089))) (node (node (lf 8043618171440365453450) (lf 1080971125167358006) (lf 990907372917112868) (lf 8043618171440365453450)) (node (lf 94902964506261946789871642) (lf 783720898263105580) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810525) (lf 765688908842614796) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 134148203995216) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 1080987066810892384) (lf 9002956965054864048184) (lf 319523)) (node (lf 47834058006599) (lf 1080959575597252654) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 1044957719029415956) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 7231952413996934955016) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 9002839845076273135624) (lf 90117)) (node (lf 1466531) (lf 774704900767711248) (lf 8560172059089269456956) (lf 1466531)) (node (lf 98530627489893313900199942) (lf 1008901980485681198) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 122606686879780) (lf 6912794663) (lf 6912794663))) (node (node (lf 92368171745412) (lf 3441009) (lf 7748515293456293724172) (lf 92368171745412)) (node (lf 8633913991695816810658) (lf 123151745351696) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 999912930287337614) (lf 113254932774984) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584161873) (lf 1098971775352168490) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 8560172037099036901396) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 1080949679992700956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832804051) (lf 9150666042126304673878) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 1044940129527726140) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 927848738104918074) (lf 7231952430489609371686) (lf 33537050976269)) (node (lf 103916399648923) (lf 8855220876281263800364) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294557) (lf 1004403881369075724) (lf 51133398294557) (lf 51133398294557)) (node (lf 3318163) (lf 1044957723190165586) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3391821) (lf 1044909887320621064) (lf 1597579)) (node (lf 6715398561535624495238) (lf 963862685005709328) (lf 7748542345840383574084) (lf 6715398561535624495238)) (node (lf 57729796874309) (lf 981884780365316150) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 122609103093796) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 24740957921293) (lf 3359103) (lf 9002956940865608237068) (lf 24740957921293)) (node (lf 11611234445) (lf 1008923970718318608) (lf 11611234445) (lf 11611234445)) (node (lf 44535388905489) (lf 1080981565829988424) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315699) (lf 122607492530226) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 878297596391964716) (lf 91264834125860) (lf 1237015)) (node (lf 7852204053) (lf 7600833269868454576168) (lf 7852204053) (lf 7852204053)) (node (lf 134704470204565) (lf 120959097626716) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105565) (lf 1004423676336767044) (lf 2105565) (lf 2105565))) (node (node (lf 103914386137229) (lf 131952334995520) (lf 7305793452179133595690) (lf 103914386137229)) (node (lf 4094124061) (lf 94562832351276) (lf 4094124061) (lf 4094124061)) (node (lf 1008927827197329564) (lf 990896930777956364) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3490077) (lf 6936606350433440595976) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 882782497342259212) (lf 10000343173)) (node (lf 3825541157) (lf 837765192095219728) (lf 1098987168514834502) (lf 3825541157)) (node (lf 120410416439435) (lf 954865381221662778) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958123) (lf 860285396503117862) (lf 1958123) (lf 1958123))) (node (node (lf 3154255887) (lf 107214866432016) (lf 6936741465019331723284) (lf 3154255887)) (node (lf 3154485289) (lf 774704902110019612) (lf 3154485289) (lf 3154485289)) (node (lf 63228026216531) (lf 1080980466318344268) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 1004410481391730744) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416376969) (lf 1080971124496269356) (lf 1098976173398310948) (lf 12416376969)) (node (lf 135802102669491) (lf 927833887450071080) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711868629) (lf 846751503112175624) (lf 16711868629) (lf 16711868629)) (node (lf 2105591) (lf 990900776048754758) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 117660831105100) (lf 990889780731052082) (lf 778263)) (node (lf 1564859) (lf 963864884029259820) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095471648) (lf 1004396185324437524) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195179) (lf 8117233999950018412552) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 6936804511016068513804) (lf 13355786375)) (node (lf 127554691580040) (lf 102259413696528) (lf 127554691580040) (lf 127554691580040)) (node (lf 12249052440094493458444) (lf 116553870311488) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7584210991) (lf 860285396771553322) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 136352529055760) (lf 8117396136133673811988) (lf 5435957261)) (node (lf 4362412049) (lf 837755297698627612) (lf 4362412049) (lf 4362412049)) (node (lf 8043744303020015894674) (lf 8265123242996786741326) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710125199416) (lf 1098979471933562936) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107144219) (lf 1116999921649516590) (lf 945863679390810148) (lf 6107144219)) (node (lf 4362543145) (lf 8265069178910537269288) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608357357895706) (lf 1098983321566609416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034785) (lf 1044957722653294666) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 1008922877850550356) (lf 891813886658396216) (lf 8191210140627507527822)) (node (lf 46734412161093) (lf 9150404811357684154414) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 1004413777510744084) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 747672310303211528) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 8560136001704948105224) (lf 77978150488493595035746308)) (node (lf 56627600613383) (lf 85766739034128) (lf 909830484191166524) (lf 56627600613383)) (node (lf 127008023109831) (lf 8855401021365870575662) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 105015708942372) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033517067) (lf 3195253) (lf 891789697402585100) (lf 5033517067)) (node (lf 1417261) (lf 116553870311440) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 123151745384520) (lf 44535523156041) (lf 44535523156041)) (node (lf 140753663541480) (lf 846774592856358962) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1220629) (lf 878304193193394216) (lf 9002902902068126203924) (lf 1220629)) (node (lf 7852204083) (lf 8043735265026314502172) (lf 7852204083) (lf 7852204083)) (node (lf 121510330785941) (lf 105013293342740) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056427) (lf 1098981670956818492) (lf 2056427) (lf 2056427))) (node (node (lf 85835946946058649289785356) (lf 1080971125435793466) (lf 882796791798988838) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 819749695282135084) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555702301) (lf 882782499154460684) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293449) (lf 1044956072647655516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3440975) (lf 9003056017858387312648) (lf 1089541)) (node (lf 8486322024707295297670) (lf 783720896249823248) (lf 990899676335702084) (lf 8486322024707295297670)) (node (lf 12101424440460528091144) (lf 8855392018564662329398) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132506789404841) (lf 115461539381284) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 846758097832935444) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1117015860944044048) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 1117012562409111624) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131093) (lf 990889780932476978) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237139) (lf 94568939257900) (lf 882798990016725028) (lf 1237139)) (node (lf 7852040213) (lf 783718698434543656) (lf 7852040213) (lf 7852040213)) (node (lf 12618104422856248672326) (lf 1004379691844468744) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443482301) (lf 1098986074036666436) (lf 16443482301) (lf 16443482301))) (node (node (lf 6936696433977169445004) (lf 13086851144) (lf 8560181056392919564330) (lf 6936696433977169445004)) (node (lf 35738221912093) (lf 963864884029161516) (lf 35738221912093) (lf 35738221912093)) (node (lf 778327) (lf 1044912086343999500) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 8559919828922833928200) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 1098955282677268492) (lf 13221666949)) (node (lf 57728185999397) (lf 927837185984806928) (lf 1044946171204337738) (lf 57728185999397)) (node (lf 1053962173196812426) (lf 1080966172667117626) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 1004406082137194534) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 10939367440) (lf 7231925398996240449556) (lf 11745222795)) (node (lf 4362461225) (lf 7822194192156302082076) (lf 4362461225) (lf 4362461225)) (node (lf 102158438002440724053245970) (lf 1080981565829988428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 1004413779926663224) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458901) (lf 878304193596047406) (lf 1044936275599491108) (lf 12416458901)) (node (lf 7010591510958326464662) (lf 1080956277062369320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040023) (lf 891817738707189768) (lf 2040023) (lf 2040023)) (node (lf 2056439) (lf 1098987173548294214) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 131952334995532) (lf 9003001997752602951730) (lf 1319055)) (node (lf 4362543137) (lf 1116987273641558060) (lf 4362543137) (lf 4362543137)) (node (lf 843877) (lf 1004403881905946644) (lf 843877) (lf 843877)) (node (lf 3408175) (lf 765686706262540296) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 8117396131735627300876) (lf 13355901063)) (node (lf 1400875) (lf 5100797968) (lf 1400875) (lf 1400875)) (node (lf 61028331806791) (lf 131948912148544) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194347) (lf 882810541734133802) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 878301993364799516) (lf 7305757411287486660628) (lf 3422724115)) (node (lf 11216124835161132335144) (lf 85767007764508) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1744981) (lf 8855401042256591503444) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 1004410481660166204) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643867) (lf 107214598144054) (lf 108857020432420) (lf 12550643867)) (node (lf 12416639145) (lf 8265123222106065813544) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855819) (lf 666609717040283660) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657838145) (lf 115455096930384) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346513) (lf 1008923977362178134) (lf 909828285167910968) (lf 4362346513)) (node (lf 97926681115941660810297348) (lf 95662343979054) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 945860935041040404) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 7231889363602151653384) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 7748515291257270468616) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 774711497837576208) (lf 1098981670956695612) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 100060658925622) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 107764957872164) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3424633) (lf 7748542315054057996300) (lf 13624254603)) (node (lf 33538124898341) (lf 131948912148496) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412361) (lf 1008919572671742024) (lf 53331750412361) (lf 53331750412361)) (node (lf 7718199347) (lf 1004410480989077554) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312403) (lf 107213658619944) (lf 1098959680724140052) (lf 10537312403)) (node (lf 3422855189) (lf 8265105201110486532124) (lf 3422855189) (lf 3422855189)) (node (lf 16443482325) (lf 105015709261880) (lf 16443482325) (lf 16443482325)) (node (lf 16846315707) (lf 909834883244310596) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 113260637044800) (lf 9002956955159259398182) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 8855256905078282829868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839352759550854397980) (lf 1004411577950584844) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3244301) (lf 1099000919389798492) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 7231790286609372577804) (lf 4630585349)) (node (lf 22542605918217) (lf 94563100622864) (lf 8560235113882099269700) (lf 22542605918217)) (node (lf 58829979639883) (lf 9150666024534118629430) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465768) (lf 120952655151140) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 95118293049477) (lf 107213658325008) (lf 945837291111481364) (lf 95118293049477)) (node (lf 131403384971431) (lf 756690503600504860) (lf 131403384971431) (lf 131403384971431)) (node (lf 101553901350691461298487368) (lf 954876376337989708) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16712114389) (lf 1044957721042681906) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159251) (lf 927836092177694764) (lf 1044928579017981988) (lf 12282159251)) (node (lf 1499191) (lf 8855220874082240544808) (lf 1499191) (lf 1499191)) (node (lf 16577650899) (lf 105012487553032) (lf 16577650899) (lf 16577650899)) (node (lf 1056887) (lf 1004413780866187334) (lf 1056887) (lf 1056887))) (node (node (lf 8117414155484147122316) (lf 119859854393416) (lf 9002839868166017318962) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 1116987273641459756) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 1099000914021089292) (lf 1827031) (lf 1827031)) (node (lf 3227941) (lf 6567707497755597504520) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 6936741460621285212172) (lf 1543577607)) (node (lf 7046766601) (lf 1080959575597105168) (lf 1044950569250865232) (lf 7046766601)) (node (lf 44535388921869) (lf 5100863552) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772246187) (lf 1004413778718703654) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 116561319460880) (lf 8560090972305744085012) (lf 13892968591)) (node (lf 7583834159) (lf 8855211860285916020764) (lf 7583834159) (lf 7583834159)) (node (lf 133605092925651) (lf 1117012562409111628) (lf 133605092925651) (lf 133605092925651)) (node (lf 2039929) (lf 945857083193573432) (lf 2039929) (lf 2039929))) (node (node (lf 1515669) (lf 107214061273134) (lf 909830483788398628) (lf 1515669)) (node (lf 9076653868811560468630) (lf 1008898681950765096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040033) (lf 105012487913480) (lf 2040033) (lf 2040033)) (node (lf 2023663) (lf 111057050402890) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 981897981551394894) (lf 9002857885863061717048) (lf 1269903)) (node (lf 581699) (lf 8265105209906579554348) (lf 581699) (lf 581699)) (node (lf 942183) (lf 882810540257738772) (lf 942183) (lf 942183)) (node (lf 3424565) (lf 882780298319003656) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 7305757406889440149516) (lf 40134926016521)) (node (lf 102816082665643) (lf 119852807749648) (lf 102816082665643) (lf 102816082665643)) (node (lf 100949364644900102929465358) (lf 1008922871206674496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 105014769614890) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570256915) (lf 927848736091652124) (lf 8117414150532183326740) (lf 5570256915)) (node (lf 102816619585683) (lf 981870486714122268) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158341) (lf 9150566961834990714964) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114409) (lf 1004413780195098684) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550627467) (lf 981891933365026870) (lf 120952453726244) (lf 12550627467)) (node (lf 136351858475176) (lf 6862972516317008347180) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029675162) (lf 122604942032908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 122610311200848) (lf 17249018097) (lf 17249018097))) (node (node (lf 15100813469) (lf 1008926176385433690) (lf 1044936275599687736) (lf 15100813469)) (node (lf 116561454579844) (lf 963865983540789294) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047258149) (lf 1004423673115541524) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 9002776794681489833992) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 8560181037701221892104) (lf 1335431)) (node (lf 100616656707719) (lf 92363808899088) (lf 8117459212916736180292) (lf 100616656707719)) (node (lf 40136939708425) (lf 954863182198407222) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 108858027065380) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624369291) (lf 3539321) (lf 990868890010124300) (lf 13624369291)) (node (lf 4094009357) (lf 963886874261880848) (lf 4094009357) (lf 4094009357)) (node (lf 53331750412305) (lf 1008922871206674504) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 909824987639660594) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295474325) (lf 981891932425502760) (lf 9003001981259928535060) (lf 14295474325)) (node (lf 4094107669) (lf 6862963506918730334248) (lf 4094107669) (lf 4094107669)) (node (lf 16443416725) (lf 122609103093823) (lf 16443416725) (lf 16443416725)) (node (lf 2056437) (lf 945863680263340100) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230797) (lf 117660831105088) (lf 7305757423382114566186) (lf 121506572230797)) (node (lf 4362575931) (lf 7822257251347178405932) (lf 4362575931) (lf 4362575931)) (node (lf 121510733455517) (lf 76972189941772) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178773) (lf 5460866824533992112136) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 765688905285795852) (lf 2483200005)) (node (lf 7046766631) (lf 1008900880973791248) (lf 909835981749305414) (lf 7046766631)) (node (lf 99740291179273090748661770) (lf 981886979388473402) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 127558314950692) (lf 1925227) (lf 1925227))) (node (node (lf 94568470126730) (lf 107214061027344) (lf 6936723450620822208532) (lf 94568470126730)) (node (lf 1071961176664260774) (lf 8855193845887406506012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 101553901350691461298454544) (lf 1080977167783411788) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147447) (lf 860290895269298232) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 981891932693938220) (lf 882803388063301668) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 837761893963087912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650839) (lf 860285394489851912) (lf 16577650839) (lf 16577650839)) (node (lf 1007711) (lf 945864786217418822) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 131954482479176) (lf 9002893911361545863218) (lf 778273)) (node (lf 532543) (lf 1080958476085690412) (lf 532543) (lf 532543)) (node (lf 70925010313249) (lf 860278798225293332) (lf 70925010313249) (lf 70925010313249)) (node (lf 3211559) (lf 7305577260705321746440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 8560054939110678544396) (lf 4765048839)) (node (lf 128104447402121) (lf 100060658843664) (lf 1099005860212703312) (lf 128104447402121)) (node (lf 51132727140421) (lf 123151745351744) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974445) (lf 1004423674323501094) (lf 1974445) (lf 1974445))) (node (node (lf 1140973577) (lf 123156241842192) (lf 7305739396888977145876) (lf 1140973577)) (node (lf 7583670313) (lf 783712102170083356) (lf 7583670313) (lf 7583670313)) (node (lf 120410953375891) (lf 8265096221399022469198) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515496) (lf 1044940129259290680) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1515657) (lf 981891932828155950) (lf 1044938474622779428) (lf 1515657)) (node (lf 8120639543) (lf 954855485617045544) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278171) (lf 1004418174752014344) (lf 51133398278171) (lf 51133398278171)) (node (lf 1958079) (lf 990902975072010314) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 1080977173353726030) (lf 7748515317645549535288) (lf 1564823)) (node (lf 1630403) (lf 819750793988456494) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 891794096455729172) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 990866690986508296) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205152083120300038) (lf 3211625) (lf 9002857861673805905932) (lf 9740205152083120300038)) (node (lf 129205167038635) (lf 5100863504) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813078204559) (lf 1117010363385823296) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1004423674591936554) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 7453367392674450538516) (lf 12013707411)) (node (lf 837769598262853778) (lf 954848888547278876) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995510293) (lf 8855419057754612645974) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956185273) (lf 945859282216828988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 102265520652346) (lf 1098993765584617508) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 7600842279266732589100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 860285394758287372) (lf 53332555817045) (lf 53332555817045)) (node (lf 3219847) (lf 990907373118521426) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 1080987068958376032) (lf 7305793462074738245692) (lf 352291)) (node (lf 56630687899719) (lf 1116988373153087534) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 1098983322371915796) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 7305739390291907379208) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 7231970428395444469768) (lf 155653)) (node (lf 3020234789) (lf 783712100156669968) (lf 9002893916859104002108) (lf 3020234789)) (node (lf 98531217785703672605851654) (lf 1080959575597350958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 105014769303588) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3457393) (lf 8117450174931155845132) (lf 1138699)) (node (lf 8633859947400709554314) (lf 131948912115728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978770998050958) (lf 116553870311496) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323209296) (lf 860288695843356722) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161240211) (lf 878296496611885096) (lf 9002893894868871446548) (lf 14161240211)) (node (lf 4094107699) (lf 1116978477548535836) (lf 4094107699) (lf 4094107699)) (node (lf 14295916741) (lf 8855446081551400173658) (lf 14295916741) (lf 14295916741)) (node (lf 8255266907) (lf 1044938474623066172) (lf 8255266907) (lf 8255266907))) (node (node (lf 51129237020685) (lf 981891933633462330) (lf 7305739406784581795878) (lf 51129237020685)) (node (lf 138001394393267) (lf 9150368781461153497132) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398229021) (lf 860290892316508172) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326211) (lf 1098993770618060882) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1098953083654373384) (lf 1335443)) (node (lf 8486322024707362447522) (lf 1008898681950502928) (lf 8117477227315245695044) (lf 8486322024707362447522)) (node (lf 44535120437257) (lf 1008906378532192310) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 12818448420) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 42333143965709) (lf 3383707) (lf 9003001976861882023948) (lf 42333143965709)) (node (lf 12684992653) (lf 1080981565829988368) (lf 12684992653) (lf 12684992653)) (node (lf 62128917192781) (lf 1117010363385823304) (lf 62128917192781) (lf 62128917192781)) (node (lf 16309182643) (lf 945860937054306354) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659603) (lf 819749701120606252) (lf 1044926379994693668) (lf 5838659603)) (node (lf 4093943829) (lf 8264916056523206393896) (lf 4093943829) (lf 4093943829)) (node (lf 9003002017000365523092) (lf 127556167467103) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105533) (lf 1044942878508122180) (lf 2105533) (lf 2105533))) (node (node (lf 121506572181645) (lf 131954482479168) (lf 882798990822244394) (lf 121506572181645)) (node (lf 33539064438813) (lf 94563100786732) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 990868890211549196) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 7231754255613330292744) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 891789696731217932) (lf 13221568645)) (node (lf 2751766537) (lf 95661806960656) (lf 9003056051943247773766) (lf 2751766537)) (node (lf 1053962173398212802) (lf 1080966172667084858) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2056427) (lf 1004400584578973734) (lf 2056427) (lf 2056427))) (node (node (lf 5301739535) (lf 10939269136) (lf 9002776801278559600660) (lf 5301739535)) (node (lf 4362461229) (lf 774704902646890524) (lf 4362461229) (lf 4362461229)) (node (lf 50033618214931) (lf 1117009263874179148) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 891817741928415288) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237129) (lf 1116987276527599660) (lf 846777889042399268) (lf 1237129)) (node (lf 135802102669479) (lf 954855485616947240) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761493) (lf 1004406080123928584) (lf 1761493) (lf 1761493)) (node (lf 2105583) (lf 1004423676470984774) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 119859854393420) (lf 1044932977064804402) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 981879282807177260) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450596896) (lf 860285395295158292) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3309867) (lf 8559955857719852957704) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 7231952416195958210572) (lf 11208351879)) (node (lf 1044936279962468488) (lf 102259682131984) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249052440094493409292) (lf 117653516156992) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7449960527) (lf 860288695306485802) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435957257) (lf 774708756574732316) (lf 8560117993903508357140) (lf 5435957257)) (node (lf 7583834153) (lf 8264979100320919928860) (lf 7583834153) (lf 7583834153)) (node (lf 8929188018558074372242) (lf 9150566958536455831630) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554793) (lf 1099000916973879352) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107389979) (lf 100066497396790) (lf 990899676335603748) (lf 6107389979)) (node (lf 8120705081) (lf 8855392010868080934952) (lf 8120705081) (lf 8120705081)) (node (lf 121510733439179) (lf 1098953083654496264) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034753) (lf 1098989372571549770) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830097) (lf 1080980471888609364) (lf 7748524324844804292664) (lf 2214830097)) (node (lf 97926681115943860034904130) (lf 837765192497971246) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 105013293219860) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 8560036922513145774088) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 9002857859474782650376) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 85767007469584) (lf 8117477222917199183932) (lf 88858040197222780681601030)) (node (lf 1035945575865442498) (lf 8855446057362144362542) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 122607894986788) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3277173) (lf 8117459182130410602508) (lf 9597722763)) (node (lf 3020251173) (lf 117653516156944) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412365) (lf 131948912148552) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 1004406082942500914) (lf 1990771) (lf 1990771))) (node (node (lf 5704425491) (lf 92369916002344) (lf 9002920916466635718676) (lf 5704425491)) (node (lf 4094058533) (lf 8265096193911231774748) (lf 4094058533) (lf 4094058533)) (node (lf 134704470319301) (lf 122606687084582) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056411) (lf 1099000917242314812) (lf 2056411) (lf 2056411))) (node (node (lf 85837127537679366701088780) (lf 10939334720) (lf 7748515307749944885286) (lf 85837127537679366701088780)) (node (lf 138001260109979) (lf 7600878308063751618604) (lf 138001260109979) (lf 138001260109979)) (node (lf 51132995575837) (lf 1004410478438940684) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326217) (lf 1044956066809110620) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3457359) (lf 666609713080860684) (lf 872488965)) (node (lf 1384489) (lf 819749693805658128) (lf 1044942872669454404) (lf 1384489)) (node (lf 12101532530700077023240) (lf 8265105215404137693238) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835915945) (lf 115455096930340) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 882786895388770324) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1117024657037197328) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 1080987063388209224) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724918087124272316500) (lf 1004423675128807474) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1237127) (lf 107213926957100) (lf 891806189405683748) (lf 1237127)) (node (lf 11363464596172407341076) (lf 783718698971414568) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 12618104422856248672278) (lf 860268901815189512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1810621) (lf 1098986069003329604) (lf 1810621) (lf 1810621))) (node (node (lf 8117288054694580748428) (lf 113262784528456) (lf 6936804531906789441586) (lf 8117288054694580748428)) (node (lf 4094009373) (lf 981879282807078956) (lf 4094009373) (lf 4094009373)) (node (lf 778319) (lf 1044957718492545036) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 666607514057605128) (lf 3522847) (lf 3522847)))) (node (node (node (lf 882786900221427845) (lf 3473751) (lf 6789149493632830849036) (lf 882786900221427845)) (node (lf 57727112224777) (lf 954858784151683088) (lf 1098989367538090058) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 8043735281518988918842) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 882796792805621798) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 13086851088) (lf 7305712375291212873748) (lf 13892706443)) (node (lf 3154452497) (lf 7895981168451274506268) (lf 3154452497) (lf 3154452497)) (node (lf 102158438020455122562727954) (lf 1117010363385823308) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 105015709139000) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319061) (lf 95668450885678) (lf 1098979471933243428) (lf 1319061)) (node (lf 9076653869361651925158) (lf 1116985074618204200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950549) (lf 1004411577682149384) (lf 16711950549) (lf 16711950549)) (node (lf 2056431) (lf 1098987168514957382) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 131954482479180) (lf 9003056040948131495986) (lf 1564833)) (node (lf 8657575993) (lf 8265069181109560524844) (lf 8657575993) (lf 8657575993)) (node (lf 876645) (lf 860290892853379092) (lf 876645) (lf 876645)) (node (lf 3211569) (lf 801715503818375176) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 8560117989505461846028) (lf 13356032135)) (node (lf 32438747504683) (lf 113254932676624) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 136347495530560) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 882798991828877354) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 878304192388087836) (lf 7453331363877431509012) (lf 5570207763)) (node (lf 11216124825265393434640) (lf 1008892084880932892) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 51132995625029) (lf 9150548947436481200212) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130745) (lf 891816086688284732) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698127515) (lf 927848737836482614) (lf 1044943972181000228) (lf 14698127515)) (node (lf 136901614297257) (lf 8855446054063609479208) (lf 136901614297257) (lf 136901614297257)) (node (lf 120410684874907) (lf 1004384090159480844) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 122609640030288) (lf 2105593) (lf 2105593))) (node (node (lf 6509830161) (lf 1080981569252753494) (lf 9002920936257845018680) (lf 6509830161)) (node (lf 97926681115943859833552900) (lf 95662612414510) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1089999768120737954) (lf 945837291984273428) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3440961) (lf 7305676339897124077576) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 8560172030501967134728) (lf 1597573)) (node (lf 100617059377319) (lf 783718697226534928) (lf 9002956967253887303740) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 1080963973643763766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 107758515421220) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3449251) (lf 8117477196528920117260) (lf 11476787339)) (node (lf 24741897609229) (lf 136347495530512) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 1080977167783411784) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 891817741525762098) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 927848736896958504) (lf 8117513229723985657876) (lf 14295408787)) (node (lf 7852154917) (lf 8265123215508996046876) (lf 7852154917) (lf 7852154917)) (node (lf 14832803989) (lf 105015977697340) (lf 14832803989) (lf 14832803989)) (node (lf 16846250203) (lf 1004413780731969604) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186389) (lf 113262784528448) (lf 9002812842170206535722) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 9150404810258172526636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 909804096918732812) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 1099005865245966440) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 666609716033650700) (lf 1409392645)) (node (lf 57727112241189) (lf 927836086473162768) (lf 9002956971651933814852) (lf 57727112241189)) (node (lf 58829174300683) (lf 102259413745722) (lf 58829174300683) (lf 58829174300683)) (node (lf 131957033582760) (lf 122610311200804) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 774704907278172292) (lf 94568939094032) (lf 990873288056274964) (lf 774704907278172292)) (node (lf 131403384971407) (lf 756690504137375772) (lf 131403384971407) (lf 131403384971407)) (node (lf 101553310987325458780586000) (lf 963883575726948428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136355885498580) (lf 1098983324385181746) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 14429642899) (lf 927848737165393964) (lf 1098971775351734308) (lf 14429642899)) (node (lf 31339772796967) (lf 819747495453573160) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134423) (lf 74773166325768) (lf 14430134423) (lf 14430134423)) (node (lf 1056879) (lf 108864469598278) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615890572) (lf 123156241842248) (lf 846774591849726002) (lf 8117414157133615890572)) (node (lf 12684992669) (lf 94563100852268) (lf 12684992669) (lf 12684992669)) (node (lf 1827023) (lf 105013292859412) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 6789068426640514777096) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 7231889365801174908940) (lf 2617319431)) (node (lf 57728185999369) (lf 1116988373152940048) (lf 1098993765584617552) (lf 57728185999369)) (node (lf 51132458688581) (lf 113254932742208) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974507) (lf 91265841102886) (lf 1974507) (lf 1974507))) (node (node (lf 927837190347636870) (lf 117660831105040) (lf 9002812830075578630164) (lf 927837190347636870)) (node (lf 7583686673) (lf 9150359765465805717532) (lf 7583686673) (lf 7583686673)) (node (lf 133605361361107) (lf 1080987063388209228) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440393833) (lf 1004418177973239864) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416458889) (lf 927848737299611694) (lf 103359462211620) (lf 12416458889)) (node (lf 1515577) (lf 1080956277062434856) (lf 1515577) (lf 1515577)) (node (lf 136354475983060) (lf 74773166686216) (lf 136354475983060) (lf 136354475983060)) (node (lf 2023647) (lf 122609103142986) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 1008919577168183374) (lf 7305793459875714990136) (lf 1564827)) (node (lf 614467) (lf 8265123224305089069100) (lf 614467) (lf 614467)) (node (lf 942187) (lf 882786897200971796) (lf 942187) (lf 942187)) (node (lf 3359031) (lf 891787497707962376) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061023700435124228) (lf 3309923) (lf 7453331359479384997900) (lf 9740061023700435124228)) (node (lf 96218878664843) (lf 123151745286160) (lf 96218878664843) (lf 96218878664843)) (node (lf 100949364644900102929432590) (lf 1080980466318344256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 93464864358442) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 954870333855924252) (lf 8560136008302017871892) (lf 5570453523)) (node (lf 133603213631667) (lf 1080949679992668188) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 8855446078252865290324) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641238713) (lf 105015977574460) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111115) (lf 1008913531129298998) (lf 127550328799268) (lf 14698111115)) (node (lf 1531963) (lf 783720897457799212) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1004393985764278284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 127550328922192) (lf 17248952545) (lf 17248952545))) (node (node (lf 1843361) (lf 1080983768276009050) (lf 1098979471933440056) (lf 1843361)) (node (lf 116561454579844) (lf 981880382318706734) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852564549) (lf 1044940126843371540) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 8560090965708674318344) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 9002902895471056437256) (lf 1597575)) (node (lf 127005875314855) (lf 92364077334544) (lf 8560181070686570725444) (lf 127005875314855)) (node (lf 57729796874311) (lf 1080963973643829302) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 122608834625572) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 3187075) (lf 1044912086343876620) (lf 13624500363)) (node (lf 33538124849165) (lf 1008922871206674448) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 1080980466318344264) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 1004413779524010034) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 1008913530189774888) (lf 9003056024455457079316) (lf 14295408773)) (node (lf 7852236857) (lf 774711499179786280) (lf 7852236857) (lf 7852236857)) (node (lf 134705007206597) (lf 111063492976714) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056413) (lf 1004418178778546244) (lf 2056413) (lf 2056413))) (node (node (lf 88521223348365) (lf 119859854393408) (lf 7453331375972059414570) (lf 88521223348365)) (node (lf 35738222026797) (lf 8043618180232095678508) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853149) (lf 122604942393356) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 630578717038575624) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3195219) (lf 801717702841630732) (lf 4630683653)) (node (lf 31338833174537) (lf 1080958476085461008) (lf 7748542346939895201862) (lf 31338833174537)) (node (lf 99740291233316286277107722) (lf 1008908577555349562) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960523) (lf 134153237332004) (lf 7449960523) (lf 7449960523))) (node (node (lf 774704907278172292) (lf 100066497314832) (lf 7231871355800711905300) (lf 774704907278172292)) (node (lf 1071961176664260750) (lf 6420241642551826022428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 963886874261880908) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1004406083345154104) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659209) (lf 1008900885470511148) (lf 891810587452260388) (lf 10134659209)) (node (lf 93696104730988573316399126) (lf 8855274917277769089064) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 801715506838388744) (lf 135804116164807) (lf 135804116164807)) (node (lf 974959) (lf 945864779774967878) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 113262784528460) (lf 891810588123512882) (lf 221207)) (node (lf 516155) (lf 1116987273641525292) (lf 516155) (lf 516155)) (node (lf 12987084341976450695248) (lf 747678908379611156) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3227943) (lf 7453151213295266594824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3244381) (lf 9002776796880513089548) (lf 9597689991)) (node (lf 128105521160329) (lf 1080963973643681808) (lf 9003002015344788996178) (lf 128105521160329)) (node (lf 44535388872717) (lf 131948912115776) (lf 44535388872717) (lf 44535388872717)) (node (lf 16108044460) (lf 1098983323579875366) (lf 16108044460) (lf 16108044460))) (node (node (lf 18143082815497) (lf 123158389325840) (lf 7453313349478921994260) (lf 18143082815497)) (node (lf 4362444817) (lf 8855220867485170778140) (lf 4362444817) (lf 4362444817)) (node (lf 133605092909203) (lf 8855392031758801862734) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515448) (lf 1044936275599810616) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 828750302433935496) (lf 1008913530592428078) (lf 1098981670956531748) (lf 828750302433935496)) (node (lf 35737953558569) (lf 981877083783921704) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978123) (lf 990866691188293640) (lf 67626206978123) (lf 67626206978123)) (node (lf 1827007) (lf 1004423676739420234) (lf 1827007) (lf 1827007))) (node (node (lf 1826967) (lf 963886881576763476) (lf 8117450199120411656248) (lf 1826967)) (node (lf 1663171) (lf 7822239238048180518958) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1004411578487455764) (lf 1990887) (lf 1990887)) (node (lf 3522871) (lf 1044909887320260616) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205152083120300036) (lf 3309929) (lf 7305793435686459179020) (lf 9740205152083120300036)) (node (lf 102816082649227) (lf 113254932742160) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 1080983764853276736) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 1044940128319766570) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 882786896194338836) (lf 14161191059)) (node (lf 1089973376620322978) (lf 963856087936237596) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045589) (lf 9150566962934502342742) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018041) (lf 1004418178241675324) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237069837) (lf 107214866481210) (lf 1098999263142838308) (lf 51129237069837)) (node (lf 94905178124558541550600218) (lf 7822203208151649861676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817037) (lf 801717705861644300) (lf 53332555817037) (lf 53332555817037)) (node (lf 3227907) (lf 1004423677276291154) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 1117015865977405536) (lf 7453367414664683094076) (lf 417827)) (node (lf 47834057990151) (lf 95662612480046) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986815079) (lf 1098959680724262932) (lf 7986815079) (lf 7986815079)) (node (lf 3293509) (lf 828737103596027912) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 7305757404690416893960) (lf 155655)) (node (lf 88255274378863047984037892) (lf 837755296490422288) (lf 891816085681651772) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 8043735274921919152174) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 105015306240036) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3482023) (lf 8560172032700990390284) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 136347495497744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1071978770998018190) (lf 117653516157000) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194345) (lf 1004403883919212594) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161436819) (lf 878297596123529256) (lf 891794095449096212) (lf 14161436819)) (node (lf 3825623077) (lf 7896134290838605381660) (lf 3825623077) (lf 3825623077)) (node (lf 16443416787) (lf 105012756471820) (lf 16443416787) (lf 16443416787)) (node (lf 8255135803) (lf 1044957721713770556) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 1008913531397734458) (lf 828753596270444582) (lf 51131384569877)) (node (lf 103916399583387) (lf 819749694476828716) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767885) (lf 846753702135431180) (lf 53332555767885) (lf 53332555767885)) (node (lf 3178761) (lf 1098993765584724050) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3359055) (lf 9002956938666584981512) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1080956277062172688) (lf 9002920942854914785348) (lf 8486285992611741450374)) (node (lf 57729259970569) (lf 1080963973643862070) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 6375997476) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42334217707533) (lf 3408255) (lf 801722100888141844) (lf 42334217707533)) (node (lf 103365704237196) (lf 1008926169741606928) (lf 103365704237196) (lf 103365704237196)) (node (lf 53331750395921) (lf 1008926169741606984) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 1004418177570586674) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175943) (lf 878301994438541356) (lf 828755793682972708) (lf 3691175943)) (node (lf 7852236837) (lf 8855211866882985787432) (lf 7852236837) (lf 7852236837)) (node (lf 1761367) (lf 134153237332063) (lf 1761367) (lf 1761367)) (node (lf 2007261) (lf 1044942872669577284) (lf 2007261) (lf 2007261))) (node (node (lf 121508719730837) (lf 136350381572160) (lf 8560172049193664806954) (lf 121508719730837)) (node (lf 4362575917) (lf 927836086473326636) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 1004423672578670604) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 7305541231908302716936) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 76971182948364) (lf 10000375941)) (node (lf 7046766629) (lf 95662343831568) (lf 945866977925791818) (lf 7046766629)) (node (lf 981897982089117834) (lf 981886979388571706) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925323) (lf 860288695038050342) (lf 1925323) (lf 1925323))) (node (node (lf 5301723147) (lf 13086752784) (lf 6789203541226405904404) (lf 5301723147)) (node (lf 3154485265) (lf 774704902915325980) (lf 3154485265) (lf 3154485265)) (node (lf 102158438020456222141603906) (lf 981902372551442508) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 891813887665029176) (lf 16577880279) (lf 16577880279))) (node (node (lf 1515671) (lf 1116999921515298860) (lf 882806686598234148) (lf 1515671)) (node (lf 100617327796375) (lf 963862685005905960) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950551) (lf 882780300131205128) (lf 16711950551) (lf 16711950551)) (node (lf 2105567) (lf 1044943972181205062) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 123156241842252) (lf 1098976173398556722) (lf 1319067)) (node (lf 1564847) (lf 1008900880974053420) (lf 1564847) (lf 1564847)) (node (lf 15101304993) (lf 1004400583371014164) (lf 15101304993) (lf 15101304993)) (node (lf 3326251) (lf 9002677715489687502856) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 7453313345080875483148) (lf 13355835527)) (node (lf 1044936279962468488) (lf 1080966172666970128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 119852807848000) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 860290894329774122) (lf 7449927759) (lf 7449927759))) (node (node (lf 82209907356971112272592904) (lf 878296495806578716) (lf 9002839851673342902292) (lf 82209907356971112272592904)) (node (lf 7583637521) (lf 8855274910680699322396) (lf 7583637521) (lf 7583637521)) (node (lf 8929206032956583854226) (lf 9150593980134220103758) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130805) (lf 882810542942093372) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361555) (lf 107214598045750) (lf 1044942872669356068) (lf 10537361555)) (node (lf 8120639529) (lf 8265105207707556298792) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139083) (lf 1099000913752653832) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969249) (lf 1098989367538212938) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 981902379597906006) (lf 8560181064089500958776) (lf 4362346525)) (node (lf 97926090784102505085681668) (lf 837765193303277614) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 81370236452884) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 9002758780282980319240) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 7305793433487435923464) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 1080949679992307728) (lf 990895278289190972) (lf 88859811120685952419553314)) (node (lf 963883583311200390) (lf 9150666020136072118318) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 105015977410596) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3252619) (lf 8560181039900245147660) (lf 10403029131)) (node (lf 4094009387) (lf 119852807847952) (lf 4094009387) (lf 4094009387)) (node (lf 62127843434573) (lf 954876376337989704) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852679251) (lf 882810542271004722) (lf 7852679251) (lf 7852679251))) (node (node (lf 5704491029) (lf 107213658521640) (lf 990873288056635412) (lf 5704491029)) (node (lf 4094058517) (lf 8855392004271011168284) (lf 4094058517) (lf 4094058517)) (node (lf 134704470319253) (lf 105014769737770) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056379) (lf 891820484734795844) (lf 2056379) (lf 2056379))) (node (node (lf 85837127663781805736280084) (lf 13086818368) (lf 9002893904764476096550) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 7896026213243641315372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839366271999406669900) (lf 891817738975625228) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3178765) (lf 1044957723861254236) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 6789068428839538032652) (lf 1409359877)) (node (lf 2751782949) (lf 94562295316496) (lf 1098986069003206724) (lf 2751782949)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 122609640030244) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017453136196747268) (lf 89620666875920) (lf 891794094777729044) (lf 81000834017453136196747268)) (node (lf 91277957943849737030778894) (lf 6346436651858344083484) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843385361) (lf 1117015860944044104) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712114419) (lf 1044940128856637490) (lf 16712114419) (lf 16712114419))) (node (node (lf 1499287) (lf 107213927022636) (lf 909820588183601188) (lf 1499287)) (node (lf 11363716799950966112276) (lf 783718699239850024) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12618104422856248573974) (lf 666607518017028104) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058959936684220) (lf 1099000917779185732) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 8117414157133615939732) (lf 116561319460936) (lf 7305739413381651562546) (lf 8117414157133615939732)) (node (lf 103916399599773) (lf 1008900880973955116) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843423) (lf 1098983321835044876) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 6124985639985762959368) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3490135) (lf 6936723446222775697420) (lf 1105927)) (node (lf 3825541129) (lf 963865983540641808) (lf 8117513259410799607882) (lf 3825541129)) (node (lf 44535388921925) (lf 8265096210403906191418) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250187) (lf 1004410480183771174) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 113260637044752) (lf 801722102901522452) (lf 11745222791)) (node (lf 7583686697) (lf 8043555121041219354652) (lf 7583686697) (lf 7583686697)) (node (lf 102158438020456222074355730) (lf 1008926169741606988) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577650871) (lf 101161445752888) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416360585) (lf 107214061174830) (lf 882808885621522468) (lf 12416360585)) (node (lf 9076653869361651925142) (lf 92364077596712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843413) (lf 909801897895477256) (lf 1843413) (lf 1843413)) (node (lf 2056415) (lf 1099000917913403462) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 954876383787122766) (lf 7231970454783723536440) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 8043735273822407524396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942181) (lf 846758100181942292) (lf 942181) (lf 942181)) (node (lf 3244337) (lf 828737101985251336) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 9002839847275296391180) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 116553870213136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43435743043599) (lf 1008919572671742016) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 909820589593149482) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570224147) (lf 107212853215260) (lf 846758099175309332) (lf 5570224147)) (node (lf 1466419) (lf 1080949679992602652) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 8265123246295321624660) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283625) (lf 1004411581171810364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 954870335600754742) (lf 1098987168514752548) (lf 12550627475)) (node (lf 16711622839) (lf 9150666016837537234984) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 105012755988492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 120959097602128) (lf 2105585) (lf 2105585))) (node (node (lf 6510092321) (lf 1080981571400237142) (lf 945857082321141816) (lf 6510092321)) (node (lf 14228693186) (lf 927837185984954414) (lf 14228693186) (lf 14228693186)) (node (lf 7852597349) (lf 1004418175557320724) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 765686708812726280) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 9002893888271801679880) (lf 1138823)) (node (lf 96218610196615) (lf 819747494782369808) (lf 9003002003250161090620) (lf 96218610196615)) (node (lf 44535120453701) (lf 1116992771199598646) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 122608700391460) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3473785) (lf 9002920912068589207564) (lf 13624270987)) (node (lf 4094009381) (lf 963883575726948368) (lf 4094009381) (lf 4094009381)) (node (lf 44535523123217) (lf 963886874261880904) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 1004411580500721714) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670547) (lf 954870334661230632) (lf 8560235087493820203028) (lf 117108525670547)) (node (lf 7852154901) (lf 6420241649148895789096) (lf 7852154901) (lf 7852154901)) (node (lf 16443416773) (lf 107764958093380) (lf 16443416773) (lf 16443416773)) (node (lf 16846250171) (lf 107758515519556) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 116561319460928) (lf 6936804527508742930474) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 837764092986343468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977949) (lf 1004413776973873164) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326221) (lf 1099005860212703327) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 7748299120674179547148) (lf 2483134469)) (node (lf 3825541159) (lf 954857684640038928) (lf 9003002007648207601732) (lf 3825541159)) (node (lf 99740291233317385855918146) (lf 102259682181178) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136355080093864) (lf 127556167467044) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 85771370446980) (lf 107213926793232) (lf 1044916484390027284) (lf 85771370446980)) (node (lf 131403384938639) (lf 8043537106642709839900) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901283135817486237712) (lf 981897974504865868) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023543) (lf 1098976173398679602) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 954870334929666092) (lf 828760191729549348) (lf 12282159239)) (node (lf 93696104730989123407855654) (lf 8855256902879259574312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650887) (lf 122604673597448) (lf 16577650887) (lf 16577650887)) (node (lf 1007735) (lf 108858027147334) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 123158389325896) (lf 9002857882564526833714) (lf 270359)) (node (lf 103916332482716) (lf 927836086473392172) (lf 103916332482716) (lf 103916332482716)) (node (lf 1843297) (lf 81370236092436) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 6936642379230459625480) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 7305676342096147333132) (lf 4764803079)) (node (lf 101716168335497) (lf 100059853537296) (lf 1044956066809086032) (lf 101716168335497)) (node (lf 42336231399437) (lf 116553870278720) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175161517) (lf 122606687223846) (lf 16175161517) (lf 16175161517))) (node (node (lf 9346855575561) (lf 119857706909712) (lf 6936804515414115024916) (lf 9346855575561)) (node (lf 4362444841) (lf 6862972507520915324956) (lf 4362444841) (lf 4362444841)) (node (lf 133604958691475) (lf 1117015860944044108) (lf 133604958691475) (lf 133604958691475)) (node (lf 70926621122665) (lf 990896933730746424) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1319049) (lf 954870335063883822) (lf 945859281344233508) (lf 1319049)) (node (lf 4362543159) (lf 1116985074618269736) (lf 4362543159) (lf 4362543159)) (node (lf 1794139) (lf 122604673957896) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 945866978798223434) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 1008919579315667022) (lf 7453367412465659838520) (lf 1826971)) (node (lf 680003) (lf 8855446056262632734764) (lf 680003) (lf 680003)) (node (lf 876579) (lf 1004410478975811604) (lf 876579) (lf 876579)) (node (lf 3408183) (lf 909801896485879816) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 846753701128798220) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 131948912050192) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644899552838074382) (lf 1008923970718318656) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 1004418177033715754) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 9002857866071852417044) (lf 10134659219)) (node (lf 133602945163411) (lf 1116978477548503068) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158293) (lf 9150666041026793046100) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114361) (lf 103360469008444) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698373275) (lf 1080963977066709046) (lf 134148203872292) (lf 14698373275)) (node (lf 33539064487979) (lf 783720897994670124) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 860280996711710732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 127558314950736) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 1080983770423492698) (lf 8560235107285029503032) (lf 303139)) (node (lf 1630279) (lf 1008901980485582894) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1044916484390510612) (lf 7852564517) (lf 7852564517)) (node (lf 3195205) (lf 9002812823478508863496) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 909801896888844296) (lf 1204363)) (node (lf 100617059360903) (lf 927833887449874448) (lf 9002902928456405270596) (lf 100617059360903)) (node (lf 44535120453641) (lf 1116992771199664182) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 111063492804644) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 1098955282677628940) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 1080980466318344208) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 981902372551442504) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 105015306485810) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 1080971124227833896) (lf 828753594659684388) (lf 117108525670533)) (node (lf 3825508373) (lf 774711499716657192) (lf 3825508373) (lf 3825508373)) (node (lf 121510330671253) (lf 122609640030271) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056381) (lf 990899676335603775) (lf 2056381) (lf 2056381))) (node (node (lf 103914654638221) (lf 123156241842240) (lf 846770193803214890) (lf 103914654638221)) (node (lf 35738222026781) (lf 8264979109117012951084) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304989) (lf 945832893937762316) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 6272523563778688778248) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3227987) (lf 828739301008506892) (lf 4630814725)) (node (lf 57728185999399) (lf 1116987273641295888) (lf 945864778902536262) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 1080966172667019322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 134148203995172) (lf 8255266891) (lf 8255266891))) (node (node (lf 94568470126724) (lf 107214597963792) (lf 7748380189865518874644) (lf 94568470126724)) (node (lf 1071961176664227982) (lf 6715389547731715719196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 981901273039798348) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 882810542673657912) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416376981) (lf 1008913530458210348) (lf 97861903990820) (lf 12416376981)) (node (lf 101717107957927) (lf 92363809095720) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 860288693024784392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 1004418178912763974) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 116553870311459) (lf 9002902918560800620594) (lf 778267)) (node (lf 516151) (lf 927836086473424940) (lf 516151) (lf 516151)) (node (lf 12986944728738600452128) (lf 1004393986301149204) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309863) (lf 666607517010395144) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 6936777489418304241676) (lf 10134560903)) (node (lf 101166412513416) (lf 1116992771199516688) (lf 9003056058540317540434) (lf 101166412513416)) (node (lf 51132727140365) (lf 136347495497792) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 1098969576328912934) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 131952334995472) (lf 828743700665794580) (lf 1140957193)) (node (lf 7583834157) (lf 819740899189112860) (lf 7583834157) (lf 7583834157)) (node (lf 133605361344659) (lf 8043744299713359953998) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872496543863466164280) (lf 1044957721445335096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 1080959579020197934) (lf 891820483057057828) (lf 1269787)) (node (lf 66524816023607) (lf 1008898681950797864) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694859) (lf 1004423672310235144) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445859000902036996286) (lf 1044946177043005514) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564815) (lf 981901280086278228) (lf 8560172056890246201400) (lf 1564815)) (node (lf 1728707) (lf 7896026214343152943150) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 909832138022010900) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 1098953083654012936) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11342520455) (lf 3342697) (lf 7453367388276404027404) (lf 11342520455)) (node (lf 129205167055019) (lf 116553870278672) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 1080987063388209216) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1044928579018416170) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1080953531236483100) (lf 7748515297854340235284) (lf 12013723795)) (node (lf 1089971177395601554) (lf 981870486714155036) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 8855446079352376918102) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712016057) (lf 990895278490615868) (lf 16712016057) (lf 16712016057))) (node (node (lf 51129505521685) (lf 107214866546746) (lf 1099005860212703268) (lf 51129505521685)) (node (lf 94905178124557991190806554) (lf 7895990184446622285868) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555816989) (lf 1004400582834143244) (lf 53332555816989) (lf 53332555816989)) (node (lf 3285391) (lf 1044950575089516626) (lf 3285391) (lf 3285391))) (node (node (lf 1368227) (lf 1117024659922944112) (lf 882808886426894396) (lf 1368227)) (node (lf 56630687883271) (lf 1080959575597318190) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274567) (lf 1099000914557960212) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 7748461248061741924360) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p31891 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e7604a8b9c85f7080c17d42ff84060bfa274c3df09d1138e1ef84e2844707fc111441387b6104a29fc5b30a7d0d2e1e2834a869f0f141a7430384060c0a17ec20305f90c06101830085130804144441187b61042206c3db0819103e1ed840e88930f74224444b87ba112a273c3df09cd15de2d885768ae716c42b945718b6215c22bac5b10ae917262d785c8882b0f6c20a534786de4d1a991c3df26454c2e100930aa583080c96052ab878a4aaa9abc0492511148e0258522a6ab19c43455353832a078a9a8c03d07d5213e436884e8fb322543ec518f82d606aa85ed0bd231d4d3e32a85eca69b05d494d42b78ebe0adc0f1441580da185420a534b819e032c01443eb87a20faa9a4c5df003a089a9a3c3c50d8a04bc1a7518d8b4e1dac2e050bf85b20b6c53b44e587be139285ed0bd217e13fc8c650bd89ee13cc85e418f83ce0e7c0b0818ea46713fc27b923290931d8c2d59343097e214c42a88a51142218c42485c1036e14b29a2c7630b1249740f4886f031e1e963f987a4a687059438384bf0ac145e63878390a2cb45e48b190ad09e245922e2c5a70b890fce02283f2a68316cc2d78554a67f182c31b533d8cda19ac2f6533b878a04bc1a5533983d216242d387630b821b6c99bc86711272254449525d8b4e07a42c485c08c67182c3195193a23648dc27a925c89cb1a94272518fa182464c27a918ea66b37fc7c484f51e5d485687b921509ea4812272c10709c94cce3b792c7264217b21c9c3c307254cc60e381d102b91f1e3f487c6a65f073c0ee815ca65b4c74995c1f103a206ba994c0fd09cd4c9e990932580c208a2991c5b10b661382990c6130c1e1d7a98fc27307214c760f8815ca6370b545fd531987be03f427253178e1e0e4a8bcd179216613b485a517989f613d48bc52c78ede4b1a98ac3df09c921f62ff80570c4e01e443e878b90c21e2a989c12f06a14c461ed8609082108960ff860b04490e561e18394a61f0f0c3878394a61b05ac0d8530b8ca6027414342bf878e0afa984c5f10c4d4c1e15d93058cf219d42f643e787a20f9a138c1fb010e09c2981ca7b15e2028c5da5301884e17c41f552ff88be11742299224a5fb038c0728fa0a5f70f0c34b869b07214be60fd808b04e11ff643087fc8f3b1fa43ce4b9f8c2a2e7a97bc10f031d4bd63058708a5e7169c3b384b10b85499e058926700ca00a2978c45d01c22a42977c7090eda1d7a976c3db0b6a16cc20a52eb8dd61bec3af52e9811609ba973c2cf05ca2912972c6af0bd94b8e08384e886730efc19c47898f121fda970c03307d14b7e014813305ee0d3a96ec093088d4b6e2d98c3b0052059c0f147c9914a1f220c6c5a70b86063496cc8650f4322843d047098e161c242f652d78afe2f1205fc64b0cf902ee05d800f017d089e0ff8226a5ab024c2244b9f83fe2e7a242c5b501a61212969c09308954b4638884d50ae54b3e323865ca59b1fbc435c86d10d54b2e383816506f54b261e18717258f19ac3af52c58b620f0c38c875ea5871acc39752c18d4a041c17f41b58d2a17b436086b4836706cc0e381b4a57f180c02d8406a57b08cc95dc20700ee4ae63d88789913e1e2295bc05700f14ad6387875ea56706a405e52b1849a081a957c7790fe94ab6123828d040d4aae367813b069d205640a889d0fe90fc6011800f07e14aa60a4813d03c54a9e2fa803d09fe0fb2952c6890d0e1d7a951c6a30e320c02950c1e9038a17043d388a510c54a7e37286ef0ebd4a7633882bea5371c342b952998c624a5e37492958df21d7a420c3dd0ca6027422440f98e2e0e4207bc0f901ee078a3dcc8410f71121633d8484857b0f1c15e52938b6a19ec24452678326067405881e301ee07fc05b802903260674933528384064a0a948c5b50909201e43088069003227440a47798ef22002420c89d10f1209644388248a470f6429147c1913a1f023bfc77f108121ee2ff84048ef71dec43d48038ef6200a40ec819111e20fa3e1c7830f89148e29183f285730f1c15c47838f0620723ddc7bb113e1f0a947c519251b0f641f9528b913a1ee2944c3d907e14a1e07e850902414a164348799910e1e6261dc135027200a2099c137026600a261cc12d025600a260bc70d02da15ca5cfc06d04512ce607d82fe966b2cd41b2835706c62ce259acb35182e0d645a64b3586b60d9c59a4b9d83fe0ac41404b9b98720e9c1cd8b9d173e15ec5cd4c39987230ec1d08bad0af62eba61dcc3d0af630ea61ccba9074230e2941c0fb0d360bfa940c1c903a206c293fc1ff003a177c115527b8396074c0d8420783ee081a93ac1ff0bba0bd41155273a4ea49ec939505fa0be410418a907aa4f749ec8ae8307236d49d693a831d060a0c648a1527d938a12fc4e1527b86160c8489c5279a4da269446382d5129d49b6936896105a22382939d27324eb49d41888327226d49d68a6830d2365290e16982e9148549ce8a291ad062a474a937d27324de49d493bcc8b096229ea93ac4ab092a32e2939d27319aa2a4c2568c8ca4e72a64938ccad094e2a1254cc49f0946122c54c526f894212942478c92a4db0b4c17488baa4d71d243a3926980ca499e03481e2a4cb0b4c1748a5487eb01241fa5263808e04827cdd2631f3600b4018902c9f37498c7d680371f35498e017803500763e72930c1ef079d) (ReplayFast.packedGroup 6 0xf0c0b581e2a83705ac1ca54198e261c5c2f654178cf6034c24353f182524fc29b6c39d04da4db2a0ad3f924e5504e04894118c920a129dfc3b3277d503e24684a7093e29f2a06c16b262d502e1ab8a5ea8131a6c35a53c782d64f1aa03c1290d7a07143ed8338843f033c10f82bea80b045408e8028816b010405a53ffa7fe05c417d53f38cf64fcaa01c2b903b20d4a9ffd2c127fe0bf2a00c651050d4ffe3518572a7fb20b443453fb85e24b2a9fcc0fb05f54fde9a582bea7eb0f7c1ee8570a7e7034c15f53f18d7a0ce2985c48526164ba29c5d38b105520c63d48830a7df1d043a293ed8aea4fae0e99290a7d31d0c3a293e2a7cf011c05a478584ea0af2091c3bd0fbe1e141bd812305de0d3a2b0c1630ac14f960e98574a7c3085415d82b90ea64f829f1c215057e4f860ec8350a7bf09cc974c0d325d14f763bd87f683e707cc9cb53db813a0a129d9c3c327654f66021805d00514f5e2f186b4a7ab0a8c1ca53d39096219a9e8c85510c94f3e3d187eea6cf1dc49b353cd8e9a4dba9e5d379108e218c2e253c9826214fa179c21f05e600a29e3c273261d4f160b3816900514f0e0b781e2a783215441453bf82d64c3a9dec167022e06ba9ddc113035d4ee6363875ea76f10c49dac66908e54ece389839327631a7c3af53af8c4e4eb63bd87b0a73705ac9cd53ab8cb602ea9d4c27326de4e9e0e9930ea74b05841cf8190a747219c406842ca7431e1443185bea73f0a8c05d539d84e61d043a2839503a64dba9cdc27326de4e663a68394a72f1dd42e453958c920a0a82cc29920b14e4e0f7876b0b894e464078868a71f096c0ae538d8232044c014538b909614ba9c4c2b9057e19d414353878f6e1ffa9c2c1d902b94e0e38384310ac54e060998350a6ff032423a537d83ea17229bdc7190aed4de61fc93778d7a04a42975375825e0d3a999c66126654dce02380b6a6e31c4c0b782f9072d4dbe13982bca6db0594383837ca6d703040f153698c16089a9b3c1f30b3e17229b2c72d0b914d8e0b68574a6c31984239522989ee48a29afc61508254d760f8811b03594d6e3f7886b0b894d6696c8190a6874b342e15333818a11ca993c09301794c7e0c892d90b854c4e33083f908e94c1e1fc842ca603017404152f58ce20af2974c67b05791eb63bf87fa80bf1f1c3d6405d80ba017c0f152e7838a21da970c66f090d4b7e337868aa58f032c15c52c38ce20aea95ec7df06f54ab608386a506014a8600680190241499e0ff9332a4c3011c93342b7878e0ada85fc3c525bd22b62d392a090931ae442448ab878a4c4a454c3c7260d21f6210887c914f07fc993418d83d20632452c0312579228616b90be913f16a49a1489d80664c02385c70b258d22561e3931e911f0b9c973488d83fe4bd2443c3d125c121ee32092e890db0f4c43d48618eda4b0a42cc5f3255909be0fd826e887f0f5421f45c38b4e170a200c3d30801101e1e9840686770efc19d421383f2084a107c1f9041d08460fc8210841b07e4106443b87aa10ea19ec3bf06790cde1df8336855f0f0415747f3877649821e7c3bb079d0fa61e883e887cb0f441f243ed87a20fb2265c3d70995100e1e98402880b0f4c202440987a61022263c3d7098d133e1eb84ce89930f5c26445638b52158a239c5ad08e51ea63f987a88fe31fcc3f847e78fe61f9a3eec7f30fb9071643681c4908b21b442247a390da1e8a417c86d105d204643688588fd321b4408400b8fd2002a3dbc7e90f6d1e5e3f487968f1b1fa43c6478190c21e023cac8610f2922164438884905b221c416480f910e203a3e9c8950fa5212e44a884a901b2254406485591422152411c8a110451f8645087e090e722944394785914a1e12429c8a510a5211e4528846904f229441347df914a1f7a3eac8a50fa92206440888c90bf220442f485d911e217241bc88f106d206644788188f9f223c3e74793911e1e4a41ac89f10691f3644f87cc90e322744384777913a1dda41dc89d10751cfe456873e9147229c39f487791561cfa43ac8a90e7d21ce451873e8bb321cc2ec487190e217623d6c8770bb11eae43a85d8838b1eac0e247a98f5a07123d3c7a903891e163d381c480171e1400547818f02002a3bec77d00151dde3bb800a8a3f012c28f928c86ff0ef41bf4379877a0de21bdc3bd06f50df61de837c8ac316a42b0452b8b5614aa296c5ab0a5914be2d5852e88e316b423844778b5a11da23ac5ad08e910e61ea8438887b0f5421e443787aa10da266c3d7099917062d385c08b7b169c2de45bf8b4e16fa9a6c5b1269946360f7918ca2f30f0c8bc43f387b20fca94dc5b125354c960ff932487eb0f641fa531787864c5a994c3df26514bce0f692f2a5f3190497c52dd87ba4b72971c6a525c54b4e1ee92d2a54f0f4495352a384064a8a965c3bd25954b561ee92d4a57f0f4c95f52d18b624b4294ec3c7253903e61e180f8982f167460b528f80964a3a15dc3c705750b061e382c0891316d4244428184020a02142c20105090a0e10082828adf16c42b743ef87b20fba226c3dd0899111e1ee8446888b0f742224b3984062ce2241c5b5090512062da8480890f16d4243434d878a0d321a8c3c506a10d4e1e2835289c30f7c270439787860e5a1c8c3c307210e3e1e1838e845307fc114422b83fe08aa143c201050d)) (q (ReplayFast.packedGroup 6 0x96ca358d3b1c3234cc71e841b1e96383c1e49473016e069462983c5078e49fc0ff875103aa38c422a8e1f28ca191c2b986990bd951ce1e48d33290a29a27a5c3c52506381c69983c3290e068c0d394851ade38c42308a6505e2296a69dc3c5078e182c1158019009e0034112822d04b651ac2fc8319060e51ec7448f4b1a763ad420d9487034651cc6bd54878a360482a41d2f91c860a041e28e131e564a0c1838e8e9d7f1bcc3184e43878a0f1c112825904b63afc7215481a56e1e241f54ebf85023afc1908e12a8ff069405b4ebf878a0f1c305822b002e013c0068225045a096412d946b1d7e51fc27c83211c6151fe2fa947f2902519ca418321290b037c6b754838d520f0c1e280b703465052a40c41b06423862a3fc3211a653afe1e283c70c1608ac00c804f001a0894116825904b651ac75f947f034a145409054678066519aa3fc5f5064238646998d6f0066106c06f946787d61e2403b4ebf8d520f0c1e284eb0242069ca0a4d3f854e19241444281878a0f1c11282591d7e0f141e3822504b2096c69f8e0b007e08b4a358ec50836182c115804f0bf20a0410387b50f1601dc0728ecc85030a2c14682811cc94be61e283c7044a096412d8e4280bf190402f92f8a8831ad4369930885030f0c1e283c70506519c1404e638446398c792cf250be617c47094f259e4a17e471b4e638446398c6dd4f3b962e0b4458e4ea585d20b545f84e958cfe1892742c64725a9398ea3d8e631c263a3ca3f830d1e561ca47734e63a8f651ac7318e371c32381c20c8e951c163a94699803300ae3a1471e8317062236d47079441045a1cb471884f91e760faa742ce6328f6381c74a8e0b02a636d41878e849d771a6407e850f26293a5618583051c7a3a163948e0e9cc73a14731830d06260c1c74a87291d76054c6e64ea584ae50f274acdfb02a63b82731d47b28d63ad47a58eaf1cc608b4126943d1a75398e731803f1d2a081a731c28b1c8e398c14987291d113a5620c87b50f621ff43bd83eb289a13ac36986b50d321c9c75284ed1d513a1601f947b28d61aa418a832b06423a1474a8eaf1b8a1064a20822d29021ed43d887fd0ef60fac355944ca903081c42c828b1c8e398aa20c3c5288151fe709947d862a3a3aa3dc3c3078a0f1c17e82fb0bba00641154f4b87860f147a5547987860f147958e011d1d3d2e74a8e011e9551de0488288a8eb021c056546d9e760fa2a07c0571e754ae679d889c9eff0f0c1e38f418ca602741444f3b8ffe1e3403c4e99a572081a6f2c22b1b1f0034944422384464a3c94483ef008a145c6968d330656358a620c6410875306617482d517d90c0e5358a4905a62a4a111d40f0b56088c6dd946b07861d6c0ef83b9039a07541e283c7251e4d5c94483ef001a003c00885050a2251b411581ad0bb61774305844b0606122474c8d8f1efe314c6208bfd183232245788c830d7a04a40b2870703ce19a46f287db10ee0f3419d4d8f839a07540d68f411e76363c7c5c55915fd3dfe1fc8421196e3dfc2ac8f8aa81f01c41118dbb28d6076c0e681d5251e4d5c1f7815d0a2251b42a2854f06aa06b46638c871992503c57e8d8f0afe10847c54dd988d22a226c7cd8f1bb206147a0540f878a0f1c112935704b2360406f8a8c844736eca0783ef04464a2295cd2b900f151ce06f8299257551c695c82069bcb16b406481c4844751ac1e183c5078e003400780110056012c0228049044608ac11685db0bba17ec305830328e237946ec8e1906263a526f2cde507860f1418194731a660c4c69d547387860f14181946d08963a6422c808928ea51cc21085111f1551ce0fb805707a60f0c1e2830328e61de43bb840701da03ac29384e91d4951d62888e30a8e71e1c3d78077014e081c18985f31d5d503ea0783ee9d33377c70f83131d3151c66b48d7b062635baa07c1df0eb651ac2438749039a324c28885c89927503c54c8c9309222a0aa37c75103aa143428e8572a8db1d440ea85050a2215caa35c3c5078e51a630a806d0455519e2ed80170455519632392d2a8c7005c05b546181121ed43ca80ae880317fc200545f8aca4b4aa2ec53128b7018c20954598116190421e54578a224a32a2ac51d07e9513e1e183c5020e1a941814e5d87860f1ca274e4787860f1c9ca4e4383b607340ae4e018d360bf26ddcdbb1c011e4e3c987b29b77397472183131b760c1c723545389d60fbaa28c1a524c5513e0488280a89b10642ff9308a8971a6427586b4a893054412f54478a624c62a22c609082539761e183c505fa4fe434d8dbb06563972a20d44106e5510e0229288a8831d243ab943f82a61c02723c1531c8d50f61e283c700c2088aa1dc7d50fd54e1e9c3820689bb177420884dca87308040ff82ba89bb137429f53b18d464ec2a1bc6bb05e20d6c19b5435a1be47d419591488f0b00a49a58784832302940f281908db71ae436d53b581924ed2426c0c5109a211c416886308ea1cd4a15543380aa00cc03c878907cd50c60bb87190ae550be1d8930ea85b15f4218848d249149ae3a2926b057d50ae0f684ad0b890cee35e812906751f8e3ec87e2a8531f844515427a84e094c122914aa84f40041238fcea84b07a40b1857f26b34d642e05423827614fa082c6b90db90406082810103c5508630f842ca83f003400b80bca83b) (ReplayFast.packedGroup 6 0x1cb47e187c508b2156440f881b0f06526c3e3877f0f5609c426385fb0d46149c2b7841319120fec7dd486d8c163a3a3c0c0ed00960114005805f06423ed41938fb710021de400780f51f6634c46968007002212f439687251f861f147de8449089650c418085dd27621e043378c4d1f891f16a4d8ff28f03112423384791f7e3eec20e886c84170a2c14e82951f6e524c7d8405f80160fbc022804b0056004431d864700be03d40768fb31f5a3ef410587af10023fcc1ffc5111f8509c619383011f6e0dd41c08fb1052a09c2105c5f70bc60c9c190830105fe3edc7da8381067e3ec47d782951c55017e1f7800b0c8e178c31d868f09d60114025802b002200341eb8e891f5a3ef40fb85f701120ffc3d78d63064e0c8418082ff1f6e3ed41ba8381067e3ec47d7829504e2081c02f87c504161e021ffc5db0c760f5c41d88710eee132c29383ff29393a2600583ef06560114323863b0d1e3f5c7f3883f10323a247f9c08908b251ea7f3c4eb008a13342ac8e898a223f6a6b1cd63062a0c5c7d64d639f660cac7e6400b808a3f9c8108fdf00963f1c07683ef09d6004400784bd0c8e112c2ab800b0f8220ec2668dcd0baa1a347fb8325201a5254a508ff304e20dd4180400b87de003c0228fe72042191c22585571fbe07dc0258fc701da358c6b384eb0056004c008800d07b20f5c25e87af06260c9418f8ff7201a400ca5092a3292a52147448ff3205617342e78087099a210c3e3800b04e252941ba85ed05f61a7c95294a306da18c27f3c0451fbe012c7e38325201a40a422c8fe6a053003c0228fdf00963f1c1898ff7064a4034a50808907de00ac008800d20523a242e694a90f1e200421e8559294d52a6015804507de012c7e38fdf001e0c4c7fb8325201a528404494a8a05302243da8795015e06147f3c72d20513a2618f9003064a40341898ff71ac6359ca428207205608b4a5186870d124ec4744822f1fcd52a60578185294f144481454a58c1618247f3805b2039528e31a86390bba1814180838525d5528614582951fe6527e3249492a93b104c7dd549b8c7619047d882a1050e0e0418a8fb2a933132c0038406a92f19040438295087a207c3e387970f6e09bc05682cd040d523e25e8579291d525632482a10e5a50c4143549387020a1aa48c70d0add523e2b7855908b232faa46c559197d522e324865ca9131b2c2f654858be6081c189831f045a08d47fb90031fce0cfc74485dd045151e63238448a89f194c2255423a75a081a0acc159028e078a994c16d0aed3e1600380789e1317fc210805708093a3e19f82289d130c7c17f833f20053a0619f82fe9cbb1b3ca1147bd8f9e1ef271ec047024238c600f80bc9c5708bc1034e1f8aca4ca25eec765079e2f7436e4e07803e02e25f1c1a917c5371673582ab044536d66da8bcf03f237126f5c6990de61ad26efc531090d2f8e1e18be29b8b377c3948dc506563ad26efc729062a0c4c6fd4dcd81ea1a4c2664db5979e07e46da8e89062637326bdc30d1af536d65e781f91b6937060fc8dbb861a3a3a6dac325061a37126d7c6f70d69313637f863097bb1fc444d4bcf83f2381c5ee8bcf1b6a0c3c7074bcf83f2384c5e781531c152f760fc8e071ade0f0c5ee8db503462f8e15283b697bb0c5c3948e3c979f35bc5e78e0717ba0c147074bdd9c0e2f8c7158bdd1c621cac1858e3c97bb13ec6da804717b92f8e27984ed1c7a1cac7184bdd83464a1a5e7ce07179e35bc6da8223066a0f0c1e283c7060a0c2c7078e3d03460edc14f8e0505562f6c5ee83650d662f8a603c60928b92f3e1848e0683f307e46b7944f07860f141e382fb27f20bf400f85e30d360a247028daf1c56384c6da84f507861d741e382a5076e06a460b8e310a4a519470f8559189a301c1368bce9b5f38f46da83291c1d35a6945821083f30bbc0fc85f90bee51e20fccdbb257252140fc8daf290a4ae46dd81f9065635a20fcc1f906560f0c1e2832505f651dc008801f1e120a9405c43b9802e02e2106c22f044507e61e183c51bea0bf4a278deb1cba3724a3b8dfb0d1e13cc17786ff0bc63a046e085dd1b92342c01f822303f20ee411782ab051a081c3d787b30f824a2c41d87cf10f6377c96986310c6e155c33f825d099a131c7c282ed1a5a001c07981eb01b6501c1064e5d9cba0c646e64e5da89e0f0c1e28e011bd637ec2798223078e0a9472e80bb1b8206a4155828d0a4a2df26d7d4771b5d521e2129466a8ef0f0c1e28e00a5730f0c1e293f89f0b0aac1754e8187860f1ca3b4dbb87860f149fc9485289e0f0c1e28e811bd636ec2798f849b7700fc1e88223046a36ec6968055084e4ae26ddc3c3078a36ec7c2ce011bf536ee0ad8dba9ecb004400f80b69d03521401f82230c02513c1e183c5078e0cac17d82fd01d2007c34685e30d360a246d78e811f0a13d442c83d1044607e43d7883b10e21334320855728ca3d92a42c2ef07860f149fc94791ba70cac6e9548387860f1c3249476a8f7156421e5473885217fc02b862500ee127420252f98bfe107493fc6830c493d2e16382dd17f1398e2ff86249c871e3c400843a9b770c841958dc89a770f0c1e38d3e8503106c2128f34844736ec1e283c70446398c112825b0502390c97c94831a7600fc0198d329a770f141e3860b0456006400b800d044a))) (q (q (ReplayFast.packedGroup 6 0x16d465e8cbf19660fb42628433009e1fd27e2c04b251937e63a387551bf1332e0fb8e34978716cc2da86010bfe143672d84151e890a763cd850d292a148ca4e948f053a3c8a4dfc1511abd013e40083d5009e10ea14ec45700721e6c2f88fd71efa02241ea85b30b6216d414e8cbd197e32cc4df83ed0986131421987f5009f1ddc438804f07fa3f1214ec4571fae3df414e8bc31fae3df42d785b10b6a196c66584bf199e32dca4d8cd0999716bc2d985b5199232d4665949b89323dca5e1c5b30b622f1425f8bc2853b38d414e94978e523c02a47d49d0e9e525ca4794a129353f6e2d785b10b063f6aa50cfd7007217c422c80890b5e16c40a88d5b084e0fa43ff8797294252947ed80aea9371164050949aa91f13b4a47549788b23f5c050874f0b5e073c0eb85b11e3a1564a478ccf0b12525c57f54a588b202247eb85590b063c74a5085f1007202bc3cb87ff07d2109ca51c1511ab5528614c8e2ea93b3f5c0508f591eba3c5423084ed293716bc0e781d70b6232fc660857f15f6525e39481b0a92b3f5c05081cf03ae16c46f98de3035a37bc2ac9495161613b46eb8af387e62bcaa4acde31be63f5c6f7855908b21d3ca4785af0b623f6e2c48cce8a1b1e6c275851b1be6378c22c80891fb6525c2868dd70be200e47bb87ff0f2e525405754979be602840e781d7035a11642d88def0ab2526c6dc85f3292e37440c48afea92f00dc15094971b85526e2d88acf292b06243948dd09fb7146c7ed54558522370a7edc729053637426e6c5591b993f162fd92ed1e893e6634d8f8f81f60c02765cef3061a394c7658e9d067e4a0a7c1c5b10b6a32da7b1d4550b5e073c0eb85b10a463f127a4c05b0c061012794c04928ad3c1e99b86e09dbf212c3d34eb38a123f0a71dc06325d937e60a98701268136b62828b098b6216cca424af3a65e2a3637b934091f316cc2da8e888f371e6c76f88f90a2e3ca247ccedf0f3613ac7d88f630a36144c6fc8f8f007a115447c83ed0bf238ea47cc79b1dbe141c7c185131f1e146c6fc803d01da13ac3ff879d0222061c3948f068f3716cc2d8879b1f060f7c9718fc31fae3acc6fc83171f311e6e3cd8dad0b5e16c45468f9911f23e3c2d1872d034a3c1c1948df891f32a347cc8fb11ec6156427788f8951b1c9c7c78fb11ec6156447c84f109da3f6c6fc48f98f3636b47d88f630b624d5c65f84551e511e6e7d88f630b623b7c3938f8f08b25254794879b1fae3e0c2ac84ed197d1e6e3cd85071f051e6e39394950a363e3c7d88f630ab202840eb935d09d63ca401c808907aa2a342d985b10b6a37e40c280ed11f22c240888af30f360fe43bb8f49009e103aa4ac5170e4e3ec47b18f8f08b202842d981cf03ae16c49468523002237e40d684e3030a3e2c7c15493814216bc0e781d70b62168c39681aaa90b4a3400884e2a8e314441f74edf9f323b7ca388df89dbf3e6471d832102a63b7aa3dc1dd0b661d542da8415081a0d442ee82fea8e30cac71d54298b6616c42da8447088a007c2f184e8a6bf16c42da809d0ca61132991c69b06014ad62d885b5088e003c94652a38e6a170a814c8930dc140862d985b11f7940361c083b69fcf00fc9c383ec9eef11841f64a8d951a3dda7edc5231e512a362d785b30b6a3f6c5518a8d091a2a5a7edc5b30b6a3f6c24d84a719693f6e2d785b30b6a33842488cc89f771c1ca1493fa9f6706dc2e24fad805a037c14c8d93a8e201f26c7cd8f081d34b61558210908736b47d685f1108636247d98d931ada00f47ed83eb0ffe1fdc3ce877b1a5a1b4c9a08fbb1fce36cc2898da7030e04427f3c3291b113eee2d985b101d203b40758da11afe1a942744d939b5a40346c98fe71f8636847d98fad0be23eec3c687ff07d613b43938da69b2740347e18da11b5a3ecc7d685f11b663f9c2798d929f8716cc2d88fc2a01b36b47d98fad0be213ac7f38d939b260faa7f3c03302a234aa7edc4eb09fe13d46d98da11faf1a649914fc58356168a7e1c0fd09c53ef61ef92e29087210c7d9c2471ae5210e4218fb31ada1ca46d9832b1ae53ece7d68fb30be20fa46c9c7ff0f1a3eea6bacd751b253eee2d985b502a234ac95b80791b2601546bac4151ae93ece01f8d7290873ec4421872d1b4d3ec62d885b51f5f191c2224fad8b6616d421384191a56364c744c063081d34b62f885b30b6a51346c984151aea18043138427081e018c695484388aa11846cb47c58e3205dc1ca47ab854a02ea3c1c1ff04c11e06036935e8d474cdc36e43ff8ede4ad2105c36b06a1017e9ee862480170114025802b001e0fbc275800b0d1e017c1058fad01da14447ed81850d463f5c225855707fe1332351c04500963eb42888fdb030a03b434784eb00563f9c1ffc8430f3a04421fdc33f24ea0bfa105c00b0656082a138c05b0421082e00580450096358c00580450096082c1908fb48417003c025804500be082c138800b0bee1a3c1f784eb0056004400683fb040e1ebc41d84cd0aae112c7de855907fd0fee11686a31d1e0fea351c5dd05fe0cfc1fdc22f1f5d09c600585f700be0fbc2758045009600ac008800f001a12f407a80ed1f66082c3c087af040e0c9c1908fb71f6a09c4225872d045a50c418082fb0bba0cfc7d782351f8a0f5e37f863684e317dc1938fb703ee1a3c1eb84bd1f7a) (ReplayFast.packedGroup 6 0x16c428780c71c5e35cca3285230e4e388c70b8e350be2115427683e50fea20ec6e68e091f32083c17985d5054a4f522eac74f03ae504c394839485e74a0c19f875903c20afa107c05925063e6410180091ae6011c3cd87590e9e07740eb87551c1a0d443948e11072a19241518091050a0bcc9f182510792243a063c059018e083c39381531db20c1c18c8ead1e020a4e07d81a30a36498a107c059001217546d340c78f3617cc02c80090b62176431e94650f2e1b540638f15007e13b41f587f50ffe4a2c3db87a90e523b2c7798235061a081c74e828b05264a0c73883330c92024410782848f530c643948ef2841f0aa410747978a1e146c0a98ed5060e0c647538efd0e0b03ec36bc1a324c51b562ac80590b5e16c428d8c99194e161c64446658cca0c1c18c8e8c8ccb3af41868e868c7f13b422a948c8a1f143c7e1463d908636322ecc52300b300243cd8d6d1b7201642ec85f300b24d5c6eb803f0c7a1fdc3bd87ff0f6e199442c8dc28c7b16c4a328de307d211543938df280b301649ab8dd68bb337fc31e85b1001235b4a328de307aa1e6c6dc85f303ee03cc6f4863f0bb21dec348c5f3048e49fa332c5f301e6192415182471d2a197231fc5b1001235b4a328de30eb21d1c31d86411b860a8c345865c8c7b16cc2d8868f0d2237bc7de8dc68baf14542d145d59086147c6c645bb8a0e3f5a2dcd3dd261102ae02a88a480b3016420c8ddc80133ec400480ab0a2a1c9c6fc455d806e17cc14c8247040d14760a88d4888ef11a47a4446f987e0b545f2443d884e221a219c60100aa090410843fd8be64ac214ec5f3040d060635d887282fb19241434125884e10642118f3911f2355a08ac6010bfe03be70184151c3902ae6f180ef015503c628e872b1ec503be3cd8de908a611a420e85b5190502ae6ee80ab009e375a055c00929261e6c6ee80590be216d42d984151b7e13ac11d88f91a620154a3380e11bd101662d985b5084e103c0318d3080131e6c2d985b5053a00246f98de31bfe17bc0558dd7007213e47bb87ff0f1a01646ee841511f236fc6988055084e090403c40599bfe37cc6eb84f90bde00e47bb87f51002116404480a1039e075c0d68059087a18fc31e85d70baa10e41ea85b30b62106423780f1193e13e42f780391eee1fd41fe80ef0eed03c66ff8df31bae13e422c85b1097a149465f40ef824a13e42f780391eee1fec42f88811a1216cc2d285b11bde0f7c9718dc701e203bc35c86ac81df14b4428884b0f5221d40c085bb0b21016607984f90bde00e47bb87fb11021fd43bc83d51a1216cc2d285b10ab215746f783df25c6371c0fe869101de1b5436b88710c7a10cc43b884f022a14ac296841900b2101208ac5af0b6616d4670857f160d03ce2d985b50c0217fc6df84151bb903be34886ac81bb2c142bf8cd681af2bdc2bf8cae815711642d985b10b6a36b46f78559009e37746638cb707f23222027c5b30b6a363a004c29d001214646fc4009809e0a743cd8eb3022a0f442f8803908c200240558f591ed213b434783ed0fea031c43881f71c45031e2d985b50c0217fc72984151e6502ae23080390f3617c41e88eb30b6616d40638f89015613e4213889d0ffe1e3412992b71e7e1054a198e58818f118401c84ed1fe620541f640ab9d66528a004c04f053a04543cd8eb30ba200247ac8f89011218f431f94a31d66037c23084f9018e00e42f883ed0ffe1e5c06e84270fee1dec68f85a5015605f4717824d19ca519c36a86d700a64b9a063c4270be2014406b9467049a38ba004c5d5009e0a7408a846100721e6c2f885a509da0fb43fa87ff10761e5c4df8d1b1ed205446a88427018e1334004800701de03cc7c1866508ee03742dc80d728ce093471145b9906211ca06ec4610072060406e80aa88ef038453d40c7884e118401c85f109da0fb43fa87790b6616d40638f091e66105472982412865031e2138d1b08c2169466586650ab61c1423080390be213b41f687fb11021ffc3cb87f510761de42ea86ad0daa1b5c439887710c620bc06384770b7214a465940c78372031c65585c48b7320bc0e285b908e5332e2d78c8a996717542e894989957118401c857f093602aa4dfc04f053a045423080390f3617c427683ed0fea20ec2ea8559099a001c4df8e41195605446b34cab8ffe1e3401c8cb2937f175414e804f022a13b423080390f3617c41f687f5107615642668007137e05446658321195533962f88427049a189a655c79b0e8e1d542d881530e0235042138caa999717c41f687ff0f1a1b640a98d411967109c1268078937f054414e804f022a11843cd85590b6234dc2138c88822b1e6c78a8f2f022a1b640a98ec2911716cc2da86010bfe393c20a8f10822b3cbc7598f1d09de1a3c3cd85ef022a385c4df85d10d5a222c3bd82470c4d26fe277868f0bde3fcc40d88810d5904567978eb31e3a13bc2ac87470eaa50fc2d985b10b6a33946798cfd07f204540a98f111d8651ec1858e92898b16cc2da8e61082a3d3a027c29d009e3d743cd8f93098a146479184570bde13ac1f687f70ef626fc36c81531db126fe3cd8f23137e2f0c2f7862702a2094c6af49bf884e26fa262c0390a323c8a027c04f007200b479183f31abd013e7c98fc31efa1a3c3cd85ef1eba02246658fc51e4613cc22b85b30b62)) (q (ReplayFast.packedGroup 6 0x185c06b80ef021a016406384210a39043607780d71c2e0c943948eea81df145c077810b15e503be30b85d881af035c07784070c2e04340048d7306323622086c31f01e70c6c70840d781de101c30b810d041e044417980ef0986101c03c84190be2035c01e80ed07d61ffc3ce831f01e50bce0a88058841f01e420c8617018e00cc03c84190be2035ca4041118c2e34ac69b831f0011043612880ee81e7044439580f281df185c107815300b2035c01e8079083217c41f587ff0f3a130c07680ef021a0444203872b048e03ce6b981851c6903be30b820f02a6016437b810d045a03bc07982f2841f3834123810d880e01e420c85f10c2e083c01f810d1b06002406b83eb0ffe1edc2ae410d841e00fc2038079083217c407786170dee054c02c80d707d61ffc3db8313098a15746bf810d1a551316107803f0be201e420c861702a6016406b83eb0ffe1edc02887f70ef61894103805705c2519a107c4071ae6383403c84190be2185c004803501ae0fac3ff878d02b6083a261c40700f210642f885bb0c2e3684004803501ae0fac3ff87b70aba38ba260c8471121101e03c85bb080e130406b803d098610642f883eb0fee1dec12892f91ed9130e03c8407098200f406b85bb1daa130c0ad8d5a898710642f883eb0fee1dec3ff878d0fea1de412994731ed9130630b80591d661e5c717440780f2106430b80c700f2106420384c10e4e38d2260c5b128ca13047114407848e00f403c84190be2035c1f587f70ef61fec42f80ef00a216c431386d328ca1ca41798727080e0c7c192940f1d7a04346a244079c4638d4203855908aa164a21ac7632849101e71a81871c210bce1798e09064a3a32179c313061e3842107d2b71a6d03be30b80ef00b2380c1078e610642054c724420f83ba1d540a98e4906a20c1c58340ef898a140473080ef0d1a083c36986b4841f10d472785f101ae01e420c80ef0a023984262820f07d61fdc3bd84071cb216cc2d8944d05e633b42618cf285e707743aa86f71c920d441ac8c1a81df035c03c84351c9e106410785f107d60bcc3ff879d0222035c03c84351c9e106410785f107d61fd441d82f3080e396426685011cc203bc26280d70b5e15fc2c28cc08a030cac70144c5898a396c2898e6106521cb472544c580f210d47278419080e396426284c18b62156422a8c88886b101c72c84350a22396c03c8e57098213167d88e52898316c42da84690ab2114465b443581ae01e42da8e57083a4ad47298469191d101e2d985b107be4b8c72284350a0e101a21ac5b30b620f7c9718e451fae101e18b8e6085e716cc2d880ed01d639647de8e44841f00fc701410d84ae03ca078c273285d035e06b80f1021a0c9410784eb1fae13ec27a8f7d0e563bf2107c4eb1fae3c7477584f10e563c8a086c0f101ae04341958f2e821b03c406b810b0b6616c427f933507be4b8c1898eb881e3035c0788e1709fe3902078c0f101ae13ac7eb8f1d09d63f5c27d87271ef903c606b84f509e213dc79787271e45035e27583f309d601e42d985b101ae0fd4a42810d1ab613dc0788d66821b042c7cd84eb256a0f840868e2f09ee2bcc720410d80ae10842bc83d300a207dc2f9824d256e21f43c3878d0ef221fc78484070c4a1ae43b0832b064a0c7c08686dd0eee22644228501098221c421a8f690e563bca06bc0d709d6042c579820f1f2613dc7be420f89fa13c47c440d789d62c2203cc07901ad03be3938e5a81af16cc2da80ee80f301e4262861706560c84107850e80f3185c06b800900b20bcc28d815300f2143a06bc3250e52035a265c3b30e5d01e60238319060e035c03c81a3022b03ec09040f3867e0dca06bc5b30b6a21d2029c1a327cd014630b85fb0c0217fc02885d51c76035c02c80f300f2014c0a9850e81e7185c2fd86010bfe01442ea8e3b01ae0164079850f19561c1428d84c481e738ec48740d78c0217fc02885d50bf6394408a8313063e01e4452850e80a70c1c08a40518c2e1ea410785ff0c02014c26286d51116109c01989bf0bfa172c2e985a509fe0c5c1f587f50ffe1fec41d879d0f1a220403c9021102a03b42658111099a058c02886190d5901e62d985b51061014e30085ff00a6141c40a85131786174c27587a902a603cc07686d51116109c01985cb07d61fd441d84cd0ab6132c3ff878d0f3a1bdc4df85fd0b5e1694088817b00a2186406b40538bfe18043d4815301e61b544458427006626fc2fe85cb0ba616947eb881509ea03b41f587f50ffe20ec3ce878d09961334088816300a2093408a405180fa01e40f2805300a23b7c29747a98bfe18040ee85b30eaa16d430b850f195613143d48059022a146c1838705082a0d44583d2831c891ea603887a88dab17fc30085fb0daa2c1c2878cab098a145c382831f02291c162ff86010c2e002402c82f3022a0c1c18c8e970e0a3bba655c32102292c1e30b820f0bf61b542ff8601160e131428b86f70d6a1a6c74b831302292c1e1958114937f16cc2da8d19082a3432487ce51114b095c0308e8e90eb3bbc20a8e4a908706942d148319d2e105472248158b6616d472c84151e7d1ea6085932e8dab16cc2da840c8bab16cc2da8d4d082a34e2287c5b30b6a3b2420a8e4885e716cc2da8d74841f054c02c41158b6616d408a40c780b200243cd874f03ae) (q (ReplayFast.packedGroup 6 0x2dec5bc4b2396462c825dfc493177d2e068ba822f23212c8e592848d16452dee5bd848d17014d16123823b22454d0e1298239048a449299bca75266b0b1452853158b3a4d8a989cba505a22de2984cba705a22dea97ccbaf05a22e02973ca351466123451d4fbb8b523eea971c7630b894b360528ac49e77126c2538bbe85873cec96692e305ae0b0c52252e3945e0b2c51552cd9e76284c50a82c514313cee79d82d905c60b345ba4f3b9e760b741638b2a9b07224c6c152b58b16029484d52b18ba617542108d62a28304a42964d1b8956346a3dcc7b927113eee1df8fbaa26b08541304e61a26a0a448254e5184a6091472845d38ba63946730914122fd17662ec917721620c5c89f4d639ac6394284ed09d0db2427a828d2b1207e0a3482852b185320a4489352858522410a68dc61b1a35220e34288830dc5450618b832b228149fe20b91669fb712ac7ed47bf8f7e09c2935d38b08e9498630c9174a43b168439747e9892a1d8430d86850fd24c1a8d4c35f1a7146961f1858d210945be2fe922e8c3318648b0513d8aa62f62866d0cd04a6091c7ec50d38aea15bc0b89314a19b45d41229022a17f0e9c6ba50af8b164d0c3f950298ece1712730c5d3216d17562ea8e60a03716542ba50198d561b7280ac3a91ae9403e0e084749a9b0b246a68b829fe7109c210915e9fdf3f648b0842722e904e609c822a9fb7186c7c14fad892635d27cdc38b03c531ee63d861b18b13e0e3b388850b89364e0188d929eef0ea46ad44098c0610226b3cd67040d2e0e51e8b8305a22ec27b1c13b06a13d660ad82609e9f03945184d699ad21eba3f4c7e911113d2e1748a329e2300fc7884d679ace1eba79cc1ed0b8a3cce94280e684e3180c1384f2fa3b23ff420d91e29e3b46948d4841b1fdd1f363e687b1040d3c469c3890e9dbf00dca3a87938f26081a6b1cd631f8e0c4c7fb4d2b821e4d12676c8a11a562c9c6768a3c9d97394c036867b0e093b261ad8a569d670b7c1708a6e9cb30b7c1708a789a1b010472c80411a1a0ae259bcb4b06be2cda71ec251046e4492164ce3d05be0b841648a4480d301a41144e979d2a400411d8fe09d2b094c11c91889d27093c11b8fc89cc345bc85783172279391672282df05c229a2698c0930171228669888a105be0b8450c4e59819602e272bce5705be0b245f54e4b9c960b7c16482db1655395e5ff82c518b9394e03682269b1f3f2411d8fdc8f73032c6c744338c0210cc3dc86249ca3358c7ef4e039fb2380c8b04e4fa03a40ac20c90169c97392c51382c314a5392e16382d91665392603585390825391654282dd18b938f67a58a77058a294a698cd311142289a71dd177061644fa403cdbf172a0d5c5d947bb8f7608423dfc7bf100e4afa70ec08f033202f2701c41b22d537e69c885c49b9b0394a434dc3879e40a43f64dbf86b60d945c34dad83de35226c7c091057136361fc852e9b071aec36e4d7583de355a6b3c7c103f5356e8c692cd0fe5355e3b5935b0fe535461748a3e9a9b353416a82d3145d35365ba82e9145506a60d480ba9a933c1c2e24d45842a082a69cc6bb0dc11e2601987889a6f018c9884d3185ba0b645a54d2b9a5628bc1728a129a570b9c1748b1c8f1301dc3c488869a3f4cdc2e24d1b8ec21aec34286e11107224c441488590d222143424d198dfe18e2686c091017134260d28e3c9a03010405c4cf380c6104202fc05f07d133b61718bb099cb02641424ccb83fe49823c2d4390f0932ce2d59406995f17a485f4cab848a3eb2426c4971099229ea1e88a6991f18143cb456983d215a2086c5f102190ffe1e183fe983700e47bb4c17819e49aa5e1c0c9276d2c461d7939a961305949c14b07892a4c4a487c5f9121d21d612d88748c4f04dc31343fd80620ff257ec58d1fb5082e097820a95e71424a23489d87624f1a43dc3d1113907ee0fd887a8fe71dac3f94a998546504a4dfc5b1182d243e01f83e8914b0a5c14691a091170a5c146919e91031074211915e887b17c421e487fa84e090c1288fdc90fb159422548758de64cfa438c6050c0e1d7a422c6bb06711f161d782730f89165e2cb81f29063024404682bc902b170c3d4d3fd08e91e760b6857289bb177c31841c983a207240d64135803204d426e47978c8617b2382c60d08211b5603381e28d5b2a643568a91092e32e2356c4ad09262a22339c673095a12ac24f8a928ce719cc55484a1152119ce25784a319a9189e10d83508b83093ca1345bb85c20ba45d145938c4e164c2e084210b75164e31385932022107480a46278ce6170431385ba8ce7164c80746278b8210a490c45bb8b7648b22e0c4250b81186620c842322d517f62fe8419082e496a2fed2450846490a2ecc5d906260cac8e345d9a2260c5486745d58baa0c54189910a8bab433419591be8ba7174c8e6832b21a5174e18a831322391706213841b248116ee214841f2439164e2c99023083240622c9c423082e406a2b4c57f0b81156e2d385ab1a011476329809d0b3a112a287d10f22e60cac92c45018ce617b2266c5c9038e072c2ba874d25211316062849d0cc211d2261c09b0ad2112a203c091050d0bce0f393a4841f1d8c082411186560c5c704410d88324d42077c5b30b62162c2bf8cc681af16bc2d985b115fa2c442be8b12818f0a8c05c407980f2) (ReplayFast.packedGroup 6 0x31bc634848b18b5222e4459155051e44c25c2c1d3072d29565c28a5505ba2fea5c2c2c7058a29e23f1c7e306f12e0e2c5931e96ff19349ed4b71802e033c9c4459b8b3651ca43fc6bb0d4517f697186b91e0d0cbe10081ff0406500a113c227065e17f431787530e8a0dc438086af10fd2c8e3a98627255604ec38289450a7d21fe197866d0cd621fca234a398aa62f5a493cfe3048a448a33ac6050c69089e33a8b85044e153c197866d0cde089c2a2840d0ea617f433a865f25f2249451c87631772249c1b5937511462dc45bf8151164621fc1b2869b28692c8e5ba8ba7145e0fe459193fd26fd2dc635c87630c2e2e0c0f783651a91249e33a8a390cde197c5b88926970719bc4968ba7171a4cf424983f90d3645ac190924296ff17f41b5826896e321fca3d8b7094732eac51c82d116fd2dde06484932321089e33a822717092c5e2ec8d63083e17521c8d3131465089e33a8227065e24945be866f0cbe1aac2a483911b7e2dda1c8c32f0bfa089c3a9865f0cea19bc4928b7d0d5615245c188a326ea19b4206839106ca24b45d38bab145e4cf41fc84970d36490a1c8c75326ea189c10581f50cde19b42a4840d0cea24943a285c9171a21fc93a869b0b3e0e4458b4b8d974e2eac51783f9092e478a5c1c35506d62dde5bb8927974e28bc24b892696ef1d945b886bb0dba22644278b7726120b44a268b7e96ef28d4a268a38964b079c1d483ce924f2dd45d38bab26a22e1a492cb77174517f633a82c2866317f48b7432fa92a19d45c14227844e19d45c242278cea4be41979481295219b4337866b0cea1d4c113835506ca36fc451937516ea24b45d389450bda0bd45cb89bf175a2e942bd8b09091a4d8a113c227290252a4355832f0ec619bc33a833103de2c9449385c510ce218c44988270dba083c35d8925171e2e445c64b7196e20b445164b25a9021d4c097836b069e19bc43f869b1e7647d2198c6ab0cde2e9c1988b870d762e9424686a2964707b424d85c4866324ac336866b125a17b43378753025e0dac1a789450d3626fc22294a323d9089ea4094a90d560cbc3b1866f0cea52ac113833103de2c8c2e2886711264e6a198d4ab170e4f7435d86a31749089ea558675295219bc19881ef1646355c1cc839b2932089c5b94331a95619d43b1866d0cde19ac5ba892b125a2e9c2f693dd174a161c35185bd0d72218c5d5882717222f0c5d6432fa90252a433a83310cda19ac3a68753065e0d541b28dbf26ea228c313892d1586082c2f68ce524ea34ac0b08b96865f1aac3b1832f164a2afc56186bb0dba226443592e723192c9635587630b12360c92e432f8d5619b4335874d0ea604bc1b5820b069e228c31382ef065e239c56185ed07221a6c93a8b17876e474a197c6ab0ec61624087925d1eee219c49687d30bda339419743318ec619d435594ab162e2c942c4925d0662360e7bb88671b062e1a592cabd05962b0a198c6ab0ec619ac33a874d0b12043c92e8f7710ce24ac49687d311264cf436f8ce5048e0cc258bcaaf163a2c5c2c483a9164952ae1b38365163952a633a8b7c9eef0d947bb4b7985562de2a53c5dd0bc619f242ac5ad16121c1c42a487f8cda19ac33a887f294e0b4449054a78cda19ac33a887f267a52961688922a9472e9c5d2843117592df65d48b7d05a228daa50c59925a12e4626c89be971b2dc45c68b8b1722521e2468bc287232b041cc866b0e9a0e44a4383a911cd521e3ad874d0eb21d4c99e92670402080ca434ac187520e6c5604ce587320e8c1c88b96844f0b2c58d4137869e0d3409b822687230bd41c88ce50725527611790c0924f19bc5c04925924e249499e5487a90e0d4aa4dc58b17912e165c28bb2a93319ac3a6816b28360e4c100828505ea008c99e54958cfe5202a49c22b04bd523e1158266a91b05841d192f6a90f07441cb48a383fe080c1a6485590aa228aa42c6050c615206321865c8a0319dc280547b83de1dac1af85c50dc6219aa39c4d50f39519e355810f014a40e2a26c1291b191b8e44986e30d52041280ac357202924e61ef83db127239744935447925624b42f6494584060f7c35285ec927f25144a385ec926724cc49a85ec927b24f449f85ec8ceb19c433a865c9ca339446b146e38d7a04a43a6875310961f64371543fa2da106c8b3543d892e509e06291908dc714b49f884bd05de1a9a36fc6e30e661b7a43fc8b7116a17b22e0c5c110fd5096a0982c5276d504e5f582c714d12e1651f82d117092dde5bb82d114614be697c8a3aa81f4cdc1638bf6a80f2fbc2498beaa7bb2e9c2498ba285e702a417953b590d620bc2de925d276a15ec504842f262a29ca9eac0d503c54f1e0f48a088d471d8c35585870d454f061cd8d749e7716dc79d53b797d60b74523501991264062857c1ef075242ba9d2c6bb1a720bc46a48891036e1f54422539b8dc61b7435d8b890c422c62973c5870b122b1a79dcf3b25cd4e460549424a71702541424b258596356c592538396124d8e9e08bc2a6b715dc0e8853ea6a303248c8c12923214d16218920aa4d7123424f8c5496b32d3c2498b58a3230fe435e926a977f091c1178fe497032e045dc8bcd09162f1a5dcc49f177d2ede8f991e3083247622fec5fd2472107490f4b8197722edc2468bb48d471a8c2de4b7ba68a2e02591cb230596))))) (q (q (q (ReplayFast.packedGroup 6 0x29bc54f82d3149903560f692e2818707bc2e240b1a4d64aec3b1916b01421ea43ad875924f248743c180d5018602cc05881f124ce30e4602807100fe00a479c816726d5030e06a8c0501aa07b490e92bb0ec645ac05085c51aae21a43cc931306ca2fe406180e700e209a2989c0d522d648746ab81ed25761d8c2e288690f3221bc3f880a104d201c407380c317f22c9456e4d5781aa4aec0f6865f1fb62f0a06ad16b243a1e0c93c92bb0b6e1ea43ad8759262602cc05881f11872499c03f8a7100524e340b381e301aa11fc3398a71263629dc1b281ef1aae2edc1cc9457035d4c6e53893090c36444418f9174a4cf02cc3c180b118721d6c3ac9266a6274c4c95d931b06ca29da98dd2bb22de197c7ed8a70a62716dc98d916f25761d8c2e2886f0fe2464495d916b243a4c26538861b23e5487695d916b0f520d541b5931317b61aec0f687450ec61d349848c050b8a219c4498d390dba1aa4355931f243a31d42d083b50e5d48760f6874d0e8a0b446ab8c0907324872984cc0503da1d8c05085c510ce21a444987991a724c7c99b8bf90186039c0389308a66f0b4480a8adca63f0ba416a861b17d54c4e98985b7263719cc5385313a5761ea498d83550e9a4c4c53b81ef1aae2f841cc82a328354c4e1b58a4106aa1d8c3a693131132224443587d5205206dc0f7884505de0bc4530816b075e0e4a989c36b14820d54989531ba57645bc1b58a4106aa1d8c2e2886f26361fc48c8531b90ce224c989cd390c3629c2984cbff172d4b9e17482d11aae0e6c5f44be19aae0e6c5218a66905309a4130806110512f6e5ed82e917c1499e933931d04ce006466552cb84d2098403f822aa15f1dac85752bb981e49ae32d87a89e673ccc2e145fd8ec617f2933c0b1271a4c72502c2d314094996801841b23c147b67018321182b48bc921841b20492f6e5ed8c149d9347b47648a78a3db0d94a0551b599261ab453d4c7195de2b6616a8ad894bb1aec1af8c708813016c2044a4194ae290452e4bdb85aa2f6a8b5c687290935260f68d48a0331f549f84dad8eca36b26a4c763095a35225efc6bb17bd403e0e385c898f32544168898e981b1d943b08a769817237c16988c497c30b445f04a4185a62902602c4a709622fde60282d118d52f0e8078bc297e7079c8b54a7194d240645424a4f954a29c45274a5197e62942552caa505aa0b4463c4bf3981a0ba45fb4aa597e60ba46054a5194a22aa2538ca7105a62a92606cc7f05a2303280cc2d3148d303e80c91b519020b4460751b5a4ca4c6a80cd0191559464653b8b25141d2fde16a8bf6a2df07bc9e3516b875231c2528ca5105a629d280cd26514f1403e17482d517d500860098021016d2ffe006946297872ffc1688c5c97732ee45e189ad093e26f27f1c74d0ea64d6a7d9c4191cc53cee20c85d49bf30e8c61a409f84f2027a3b4c769079d307e04c8c1e885b37e42164f0785e230926e1c765079d36fe2bf8c669b1b471c18691769b0745548da83152425339628385729107186c3b08882995f1a6c17f4bad975a30fc1d18aee98f71d8c3b28c7e98e31d946e14c6f80624aea617c6b90d7630ba60fc64d05112e9e306840c819331c45fc80c9174d2fee3138cae97eb0d9460f4bef8eca1da4658487f982a31ac63f887f18e92f9636f810518f631e25e1c493091a26aa5dcc9c913ae122c4db47cb83ce0ea459293cf031504b609681470f952b5e1d4839b15ad2eb61d4839b15cd2e5e3ad874d0eb21d145cb48298eb61d343ac874510512eae3258448974f31c463c8c15232231725cbc26904c60dac41447cb8f96523a415c3f908ea20ac413884b10c63ecc6c64b918eb61d6452ac08f011a078a3d4c7a914aa19c4450822696ef28942498a1e8707040c1c182fa80cf019c2084a558f520b0a525c6b907f2403c2974a458c9a0a124a2c2f127e120a6990822a8f97181430782668f53520411387530cde19c4336866b0f522954a128549081a2ddc105836b025e228c1a787cb05ba0b145d38a4b149e17b41fc869b06ca2e5c8f447cb8cd619b43a9812f069e251417788a30ce2089ca12866f0e9a1d1432f87cb174e29145f78bf30bda125c06283f905ea1a6c23a8be510520e843f092cb17ea16544df83b70e5d1f2e3e5822696ef152433894250cde2ddc16e82c517221d945208a4b149e1aeca268847112204145cbc6710a9e1aac5264b778ce25094337865f16ee29145ed8bef287a2fca5bbc671284a19bc32f82c714da295c53880c92322122c5354b238fda2c923d4c6710cde089c3a98a5516ee082c1b587cb172e4edc3d482dd14960e9c1b28fac8f5319c4522866f17de126c06287630cd619b4113865f16464edc5f9942b07f21ea23e5c66b0cda1d4c9ba894505de0824337875b0e9a1d6432f82c7058a29b446380c924ce0bd453083a104da0abc3e587e125960de45398161137e28225bbc22716ee19c45cb866f276e2eac16e8b91171e292a5d5c7630ce219bc32f8a4517b62eaca15835b0d761514433901917e12dde3388227058e0b1499b8a570d760d6c3b1866f14da1d3432f8a6909262ddc538854514de1aac9da88990db92eae5228bef17b62eaca038bf69757509c5f94ba7929e0b7445d4b9794a20b74a074b9185ba0d7c5204b8f874e3eb25c6cb8d24d631842498c52971b) (ReplayFast.packedGroup 6 0x8bc1219188a39f07fc160401b8026006c04151a5825e05725dbcbb72221464634c84e0a2ff097c3058630975317743184a37946e2ea417482dd17a128de51b8a6e8b77391451885bb17753ace55682dd17b128de54f82df146d1b8630d86e097532ea47598c749f573eac91c517b9766396464047e98cc21fa28b7c5dd00cd458e031808297b71fb43f587d90fbe2f6c19c5125a6ce2a9c2528a8ea22b18a438450e18c561c2203cc0790f3542f631790b78ee61a2a859c6090c693afe12c8d188c0b181475f4bb7a1fa1064883489b976e226c8ef841723cd21262bd884898f71d8463d501b8e1a406a09ac6c70269166e388859aa13b1c3498a4f638d9e3d8a729c6151ca542461d9940c9d97183c765508f8d0e19d2813c46108b641a280cc9ef13ee12fc4f2464b8c9611121c5cb5516a612945a7417981320e2c0818178a027018c3824fe5882e108c904485d8c1a11e4679458f8b1e21743fc4fc988aa42427e0c5850b1633ba7dcc4f721053eae92f84f5223930367d58c0d21713eae27984ff216522163b388850b853e9e22b8f109dbf2c74594835f16313a967d384191f553a56213841b248931060458c409c6311bc5d84d8fa29e115c8a94d57a69a51e25f4d0bd04662fa25dfd343177e363a68dc5f522fd08fe86c90e709e6438211ec36906c22e1a118c23d04623f747e4823f1f9d08c668d824b04623f9268dcd1b200108f674a8255047a09248924d1b846a3f8263ecc7d09fe13d48fc4c7da3c213dc8ed4c7198e23ee47e084f31f8d31c663884ff09ea409a638d01709ee404a606c4f522f530160088e3097d342f4120917f246642da5f2d163215a13dc8b44be1a792155259bcb3716dd2f7e5ef849f0956272a5efc9c7094227e25ccc39f14b92e0e8ec8ffd084e47ca591cb2320164014211900896472c8c214842723fd2c8e9018425242129161598a44817f11e405f43ab87562ba45d183a518692b9e2bf8cbe948732c41af8c1c8757290c1d5839f1731290e562839d15c1226e5db8423083a4752237c46f15a60e745734883a22a13cc880487f8bf23c42414c6bb066d1e5e66a83e319e914b620d908e83171e8c0c5446f87560e7c5d042f5852a3b7a13cc27908b611448fe4279a41a113c90040c984e605ac1d7839481631ea432d80b10ea6082c10e836b11464dd413c80c9181e49e4a4282af0a922f0c3c0854f0f2e4a343cc869b0d560cc2058c7a90cb609e40648643181e52142a787990d5602c4a53867d0d6a18345e183ef066102c63a28c0f04f203240fa8a410a9e1e64355835b0d761524527812901620bd423782f127e21f6c3ea884f112214b45f284bf0ec231f43e4c5950b910bd61ad82e905a22f7c5f4889105e24062058cc0f04f203245e18549149e1ea40588a41290a153c1f787990d560d6c93c931307623ce428082f518e21f245f2876118d602941f191a50e4e42223e4c8910faa0cec10488290dc7056c13142f586b60ba43b282d115ba1b8c59142798f52196c13c836b0ea64dd4105821d114603246079279290a0abc53887970a9e0c0c946869b01ce0f8c35591e124720d9430d8a7684f31ea432d87a901923b246078a410d76355c60692790162153c18180e70d5629c41f783e305ea1b7453b889b0fe2464413c859f076a290c0d981530736473a17aca710606128432f888314e103263d4865b01910abe0408268819321fc1b5875326ea1ea493c88a30416087432f80b101920bd43cb869b14a230140f68209181e1d8ca428bc30b8a3f6c43187c917060d94157909c970730140f6820925ce41a4157cbf918d6036415780a504d631c41da82a6954b115c8f542f590fe1d4c105821d06d6228c9ba80c924f21e5c34d87a914a2303c32f948514e219cc17a836514ee186c7ed925b22de0c741da921085eb29c43398a5126120bd243fc0c9154a29446028a41181e0d6c0f687630cbe2f0c97385c51a3611bc433887f05e21f649714aa59482032432f8ec914a2303c5388d1b0ce60bd653b81ef17c1032693c86430ea603241b5820b26ea0bd4451821d0bd903266078a5124f202c43d48a4117064c4c5528c050d760d6c3b181ed0b8a219c44986dd0d56197c5e18d1b266e3a942a280c8954b19dc55253138e9a09e41d7820128352a965208c0f170629441ad86bb0ec649e432180b10f52197c5e184ad1a3650ac433889307621b7479c85ed0d5609e43719337154a15147524b8394823b245289279181e02c43d4865f14e2346c46f8a7704f22e0c3399014a007400c06f906e9a3f1d8c68f820ea5c74fc42a28aa49d4b3a9463a4c1f8eb61d643268289183e02540f1473f877a1aec1ad82f10e7e1f743f3884517b706f41bd42798e9a1d643a981f102d60ebca0d81ab072609e408c8113271a30e4a0e806501a2082ca5382fe97072f6c5074a6783da2e0a521ca4314cd4aee468848d11992e0e0528b82a4d723bc16888e8a4cf41a406f8ffca43b10c48484f3984020a9a109c05b04252f6e5028a089487290c5304a4197b62902058c7a90cb602c2503c3a90736281a5efc2d10eca04145ef86dc972f010405b4b918b022152096c2e905aa12a45f640b1816229449b380b114a245ac0fa8b97172204bc0a2812c972f2ffc05b8081172d355e60588b898130c9488947999d4a31d41688c0881cf)) (q (ReplayFast.packedGroup 6 0x14cc98c40f98bde20cc7ab80f910120fac3fa85030ef2139420085311e6103e61cc8e6f1d3603e41bb8503188520ce3d68809807e3882347cd1d0b4a19743b7872d1de21a3c40493b106223a6a404c671153220cc737468f8cba16b434786710cde19b454c8933051e39ba347c65d0ede190630b868a89bf17bc2d283dd0c8e519496a865d0cde1dbc69880130056011c3d68db509be1894320945f269a38cc2f68611101119062d585a71ef637b42ca859909fe33a225dc5a51b2a341c6d286470cba1dbc396871d1b0e190425d868f0ebe19c45bf8d7910670a3c113468f8d3e0c446be46418ede341c2d285ab0b4e19b43af86110d9619042438097089621f42ca85991b3e13cc67446418b5a16ac2d384450b2a338225dc3dd0bda080c6b8830d1af910de01785ad0b4e12ec259867f0cba18ec2f186470c8202ec98184368c8316a42d39367213a333a21bc5ef0b5a16a46ca8437102e200440187f51c3d12ee2f785ad0b5220cc41a877910021fdc20083e9110e4a9c1f2802b000600e42798439097634c46cf8d651b2234a42ee945c8977353c0a88de0887f16b42d3868301c612ea045c5ad0b52022c320843e8c4b1974337876f0e1a1d7c3639488800f3adc0178e151d06351c00383fd05160c9c1958ee91baa34240d180ba800f38541268031005e17bc2d587af0f6a1ec43bc878b0ef6100478780071e3614c464387811c9a180402a8625095201da003c7b50f161ebc41d85a90b561a3c267800701ca01da771c5db0cb93ade21184290016351c741c02f02a23754191815b1d81002e944935728860fbc694800b0a0a356273cc47b00cd34266c585ad0b4e1a0c2ae80e31a11397e0238dd490b3011c9db4809807e3d0ca0b84011532202473c87b710b1243e48783e509f238ca71fc5ab190d387e20092a707ca13cc6b24dfd854a3bc4a2f8efa9b6316b42d4940a9acb367c6b58af31b21349e0a88df6907316a464c450b8a16387a3d6c4f307d61eb42a1c5a90b561a3c26343e780824ed2055c1511bd900be01783e71e5900be055802f1a4e16942128423082e117422d844f1aca3e5c7a68db11f223d9c3048d3708f2516ca3285370ace1c8c3af40ab805e02ac6fe85a90b560f9c796803d08ba116c2278db11f223d9c323945f1f0e03b427a84c90efe1feca0183ea87cf00bc1f793570a2236c422f8f90805f0f9c796802f28863592017c5430b5a169c973802f1dc6150c41c878d01ca093c0004805811a024c948402f805e20149ed8f96805f20147cb80ab1bfa056c6b2802f10721edc71f855d10b20ff46d88e8305160a5c18980911e16527c75b4805815637f40ad8d65005e150c2d685a7100a08b412c8e5f01ca015425a80770f1a20e2402c15b1aca150c2d685a7257e201441b92e781ca12d295fc5430b561bfc97386371cbe182495f8f4c880316b42d58400a7b7150c2d385ad27b5506e1f487f7281b20d49ed43e7815637f42a1803d0b52169ca068f9109f60f9c3fd885f0b2205ec0c281871b621eac785540d8a8616a42d38c890b2a322aa05c0890871501e3d693dc8a8702ac6fe85431e5a00f42128423082e35947cb8f4d0c12516c2988f8709ea4f743bf87fb07da500e2fc8e3e8a8702ac6fe94431aca10a420f8f971e9a1824944800d0092104c6d8853101c23e1c2a1945327b9150e2d685a7107a20d425c867f0c62150c1f753dd8b5216ac07684c8a7b71a0c25940ab81563cb47e280ab0a323cb29cdc057080502ae2d685ab1c7e17e40a88d65273602ac7a6805708061de43fa888708ba116c2278db11f223d9c9e7c047034a4ed604980b6815738fc0a88d65273602ac07293b4a76f068c99340ab9c7e05446b280ab1cbe01b41ed81ff08ba116c2278db11f223d9c02381a501264c9c01482a501f63c2c1868eb6a76b16b42d3890f0ff212d2684c4bb106e1eca055c5f9273608cc02a80e51b9a02ac3c484eb05160a6422d8db11a123e429cdc425251e3cb2715c5f91c5546d68da8c931916126c64153898d5e14029bfc3c50d8a1d7a9b5c6570bd94b3633890bca4d30274a2751a780da4daa8d1c6290bd941763ba866f0b92072c2434e619cc20a64146905c9c0f004470350cba4d208aa856d0ad06560c548654feba346469c2108feaa277029c9664ff3a2763fcca1f536b8c2a104289dcfdd1fa610647ea438987125002856d0ad062e44ea98dc671253a4c6c15d53638bb618da9add3b105f94d4600b80cb04524a720c8c16303214d36350869d0ebd4d0e363875f0d4214fa99bc2a503514c7e06582bc8f9b0a643e6531b81960a1a98ad3110c12019c036929c8f9b1f3417553138c1608a23fcc8370ff14c2634b86950ebd4b9e12c933e8d831c3c1cb4653a5a61c5c32983948d7f1b0435f85eca5c719642f652db8ee64d3c35f86af0e0149961b788aaa4bf1b146a24b2b8ece2caa599c0a103552cae0f684b10b89137e3b7870b0ebe1c34969407d835a02846da407b89be15da000c07d000201ea3cccb2b1666289c1688b4a81cf1e64073524587b6018c04092daa41b18443af51fd90e218c25e1c35b148129c65e18a70a3d349948f44b2b96560ba41698a1496572cac16a8a18974f1e0415f867b174d47e608c8113078e4d2c0f18169271947aea1c80292696018415f4b6f969a28a41748b6ea313) (ReplayFast.packedGroup 6 0x12cc00585ad0b56169c2a384cd19c2336c26885992921133626685470966002c2d385450adb278464d89e307ca19bc26d4547896616a42d585a719f2151467744fd936a236c25189c689b733d42508cc089b3136428044cd8b56169c25986ac88871dc422144b99ec2113c79344b38a9212e42ca85a90b56327c66385ab0b5212ca25cc5490b5216ac2a3800b09724fbc26644b98a9221f2221c595201e406a1f2c481252214c420581d3015615da17ac5370ebd0b3e7f1848081571c4438a85ec801724cc2a489330156000c01785a700163e3417a8f2708b613e416742f58016000c54b80ab0006002c7c6802f0b4e117c17a8f810a0a330494684fd009637da17ac5a70156000c0058f8d08be24cc01784ef059f1514660400b9266002c2a283ee80170f7449985a7001602ac01782cf07ca0bd42d685a7197216a46678443138e24cc05583dd005e169429884db0ada134426c8cc10a02217c27c84871be2348c6d281cb25e24f646ae43e58b5a169c65c85a9199e271c25c853109b6134426c8cc107ca217c27c80471be112e62d382f58a8a330427984f91ef50b3e005893301560f740178f21059e362c42c85ad0b4e32e42d48ccf138e14c426d84d109b233041f2885f1cbd0b3e1ee80ab1266002c2d685a7197216a466784410f3a345c2d685a7197216a466789c7005e1694312828b054238549748e6d0bee00dc0718c0328ea0bd43c882cf106a12e23cecd171e42169c4e384b50b5a32e42d48ccf0b4a3ba4386872f254a18943a28cd518d22a6c6c5818916021e7493d8dde953716b42d38cb905464ba426fc2d31805002e49980ab005e16942d3800b08b6117c26f809326ae345ca32947910b214c4299856b282e4a945284859812651e4a3286471a2e0f742d285a71e3613bc42c89e10c4a0a9477483271c2921662928e15064e3ba4152885889bf362c9478d6b09770cac6b8400b815600bc25d928f001512ee055893307ba00bc790845d1b4a191ca3292d50976151426f44bba8ca191c01780ab1a4624cc21785a51ef614cc2b592a50976197226fcd230b4a169c27989e10c4a0a9426f4933926620ca54bd3571b5524ce0558886921f07d42a985c9194a1dd42508d02910f07d43b885c890fb16b42d58cb5192216ac2d684a3152d217e27f84fd1e4120e67a384171e4d02ae05585a90b5620cc2ca85478a8e331a419c5ab0b4e1ab63568cc88ff3325c2518a9a8d5b32842518aa28b8f169430486111a4a1d7a2a3cc9f0967128c55040ab800616a42d285a70c8e12cc05587f9088a112c007809725123c9c68b8547090e1ab42e3881b994e205e66784a3154d151e2d485a50b4e1d143a6866f23fa151c404cca7199e128468247f9896614d632385ee815712cc32380ab0a6a17be04d844a815712cc01785a90b4e171c2f78ca7084a151467784ff09e602ac6ac47ad8ea611e429f45ef896616b42d485a70b8e338c0e585310a06121c3378d05199e168c25491248a6b12cc32384450bde14c429a81df0eb6121a29ac5ef0a6a191c2d281e3012e21f22f7c4b30c8e00bc2d485a50bde145496984450f5a13cc65f845d1932341c20b86ad1b211eb62d485a51a42367c356845d1e7a105c64446ad8a7211ec0f145ef805e12cc32385a90b4e4b4c22580970bde37b46cf84ff08ba333c2a08cbe8bdf17d427985430efe1fec2f7845d00720fb22f7c5f50b4a35ac683803d03c61eb429c84171b2112ce2a485450966110c01780030c8e1ab42b385650ff213fc2798ded1f0234841ee85a50b4e17bc6cf845d138e12d4391875f08f24f222f7c5a50b4e069402393270cb61a3c2f747f9896600bc00186470d5a0f841ee85a50b4e33044f0845d10121fe46d58625054a38e41938f049013169c1e18d07290607e46878d11189e2f8c1bb8d148ff30f7432385670b4e278425a8cc10b4a4a943fbccf50942326a259c02f0c8e1ab42b285ad0b4e4b54259845d1b3e13cc2cc859519b51ab6a3884e08d1f2f7c4da45ef87ba12d461d853f0c1211e42c8d2950c6113860178e150e5a0c9c77444b58c0e1b1c2f644b38b5a169c2ca8cb8887f1ab48da44378a62140c2b2887d0bc61382003cdb1030a206c42f859080073adc003800287cb140424084870126034401440f98c8e17b2003d453005e001c944804b07de1444005cdf1065638ca003d289005e012400385430016117c6cf850507dd002e2d38c851c7e150464540078096012401785ad0b4e20f441a800b01f2001c6b540f9907a20d42d685a7065635c4003c45f01c212d2001ceb7000e00bc07c8003086e0f9422e845b087e024c25984bb854a12ec26fce33064e3bfa25dc64728be37f41938e2c896717bc3d6802b007e00f4719947f1b6d10fe00184370c8e17bc6d2843f1b3e1eb4019803d1a5205446b5443f8aca21f400f80970136341c2d285031072138c27f85351ad605340f143e5805e000c21b8647087e00fc01c85ef0b5a169c6b88683096620d43fb83e5121e13cca2f8e2c887f00bc2f785ad0b4e506a001c5ef0b5a169c227941b089e16b42d485a7000610e4a068816886f17bc21b8d9508ba00e421f87f907d110de1528e21064e3bc207cc02f0bde169421b845d08b6113c25d84df1eb6347434785e30c8a190c32493371de220cc07c8f5709d613fc3918de10ebe))) (q (q (ReplayFast.packedGroup 6 0x3ac2918df2882b03b427e404f848a139c01b80ed0b6616d420a8e5b009e3d749af8e7b05561332027c24501da013c79184fd8bf213847d344e78b6616d402a80570a1903b60768297292d13862d985b5084e106c3cd80f91e8904962da8f73024a105c212879b1e8a34dc6af44d986263ab2076c0ed051a39ea076c0ed06563e4a076c0ed051637cc14c8da70122014a076c2971e0103ae07680eb09b1136e123879a89b33ab48108f7c89a3134486a84f321a1134627f84f523911336043826f899a17342e587bb04dd133610384b30f5e17443e0826e896735a410344419ca6034c8d3440d8b0615821f2c3c70cf21d7a17ad33d0d150b3e0f4935881f31824206400381f21524001887c8377165494d417582ea12ca07cc0030b5a169c6498cb8804b136c64d4003804a1c8400140258006169c01281bb099a03e416784d90a2615b2167c00301f206ec01285a90b4e134400180f90a26000c16780f9037600942d38cc105ea19bc3fb42f58d2a1a6c2d285a726124b147bf8d0f1a22313c1bb872b1a290b3e07c84cd0376009400185a709c20b3c28989e10a020f9422085ed0d960bd42bb42cf87be0f741ed82ce89c303e40dd802509b3000c2d485a709a3144c67740f9837603e42d480250b4e33bc2a284cc81f3133407c85710a62189207cc4cd037603e40e9847d05ea1d2c299857281f313340dd80030b4e15dc268869709fa03e2268c5a50006133426c8577037600942d380f909a2278226cc6990ae607440ea87ad2611134626685a509a215cc0e881d50f5a1d7c29b8486899b06ec01280030b5216942d585a719f227ac4f48ce9099a1ac4386850127da11042f684d9090e18442e38ca10ebe108ca378d1689b3169c2d581bb004a33a400185a919f2133438681d319c9133601281bb0b4e16ac67485a90b3233e20ddc00326fa144c2d580250a921fe465e4025804a4df43938002804b00940dd86d30006136439385a90b4e16ac67c870d13d227ac27585a5099a110466484e11626163477f944b28620e8c62844e18e1a05b44df86991d7617b428081af03960734906848689b31ca400144cda1a61a642b841bb804a13ac00185a90b4a16ac2d381bb19f227ac4f4855b099a2c4c08784d90e1a4e24357872b09ce434c75d84411a161382273c70d27121abc395929b21a6075422084e1836a1d7a26cc1bb0b5600942d384cd1626043c2ad85a919f213ac00185a509b234546e78ebb09ce4d1c27080fb0292498c5518d4301c2361a273c5a90b4e16ac67c8c2d25063a2c1788c5102ee1c641c944e18d8a4d1c097869b1f1e05dc2a392c508fa078a26cc3a918ed133601281bb0b4e16ac00185a919f207c40b689bf0b3a3aec25cc729035d06ee01285ab0376154c6668595121d11fe304945a837700942d485ab19fa327c2d480250b56000c37992df19f6128466340258b4e16a40128549194e00942a485a90b4e205a012c02503961f2401281bb05ea14cc0dd802505ea1d2c00181d30e4e15ca17ac1df03b216943af82f507b6102c2d384fd01550bd629f856b090106ee3a9802503b211fc29f80030d320f7c2a4866f0b4e19cc645866f0b4e14044fc84a911b5009617a8549004a15dc27580030b4a169c25c85310a6e13349488c8b138e0fbc0dd86f309b2345c98480f889b316942118f811a4a13b43af85671f1906ee2d384eb07de322c66b85a7258a31242d281bb0e1a26fc3af8b01078a345c6348c2508462e62266c54905ea169c3378673191512e600185a70906121c64583ef09c21bcc26c42f58aee000c09882f50972120c24387ad0d3203e225cc003004a14c429b84b908f21c9c2b844b98e1a000c2d2875f0e4e07542b942f589d60fbc012870d0a9216942d3868f136a19bc1f184871a2e0bd2012c0252522152433785a90b4e2022012c3dd097213ac26684e70a6200942808486899b152426645778cee102c24344e18cde11e4a4284d99072108c20e8f0e899b12e42d385a913e204c43d68487081603e225cc4b90006133434c869b0b5216942d3854902621eb498483c5044634446858c31066a054c68944cd80061a6427585a502621eb49848d2109ea0fbc68b44b98b52169c24292910cde12e42a48ca6897313ac001860509b2000c34c869b0d1a13341f784b889b3000c34c869b0d1a108ca298f131d22136427084531b1513862d485ab1e263c6c6c580f5099e20746d844d98b5216ac54c93571e263c6c73680f5099e207404544cd8b5216ac7b08eb11f0203d4267883f1032022c6d88e7f153236aa07cc3dd01f112ce0b88028805f19bc88a875e800712cc2d485a70006206a005c48109061d4c0ec853e800700bc00584b30006133433783df0b4e20cc34784d8899b16ac2d384810a621ab2001c02f0016000c94881d3037f1c342bb4003805e002c2598715099a13ac00185a70cde06fc1f78c8b0972152ca4241bf80161d34994802f09661c54167853707b615c42a384e1094219bc3a68579099a12cc39d81bf0376169c3478b011892140435382ef291a0e8c95e879e89c3002c017866f096615c426684eb0b4e0fbc3cb84e08e2b16ac2d38ca10e1a15dc66481d309424a443378cfe8c4b1204241874d27c915c62b785710e9a4faa2a3c17726f500be25984cd005e169c2d685ab19c2152c3558ce6899b) (ReplayFast.packedGroup 6 0x2cb445b82c511752cb616e94a4932f265c4698b2d05ba24da596c65b05d22792589c57d13812776069929292df25bc72e89dc944b054c93948f9a1da43cc2ac90f08e0b0fd47e281ac8d9f2e7c9f9413b96262892012c1f12839006e596801b004a2cac47c813b0bb6184430a83ff26350d1e56182e3140504ee47c801b19e64fcc5cf86cf165a4ba43248a6101a61c14143813b078e0d1c0ad834e868f055c1a34b2d8cb60092554d1f522ee0c649094a618f024fcc7444025804a2cbc31c4705801e458a012c01b078e23e4031802527e616e474484110e0a074c0e585dd05764c04008804319da09cc180854b0a92151493786b50bb10096012878100363b2c220807107ee15245304aa395522d82530ca730a962982539c67307152986676936f14c22db451282e9169129865268a7314c2286c50c81ef16fd29ce5a58b3d06ca4f02530c1ed05d22dfc59f483f8f3a0c9c38c479d8f3a42e418890a68f3b0c3c19491428b734fcc38282be86ff1c8c38e875e804b006c40491a725d209ac3c08b9f02761b3c22081ff078e23e4031807107ee0f6c0a8815b0a9615240ab85310a8a4dd40f182ef068e040c04c8029008a293463d837f107e00921bfc15f05ca0b9c30e8a6914c229d43ce85b903d2202c50487df02da0dfc3838a72907f31ec551883f14ee2a141b4862121ca477c27a91f6907f0b8c0f68c5d095a2cca012c02519ea2a7c67b8c9d03da2cca074d15b0476448200dc0e9106a03a4729801b101100be41f8bed059a29aa00dcb2d1a6e182400d88f907b618dc40e802e965b03a41118237045e056c70540e981d20b0a583cb3f05a22cb250ecb0714392f7e34586090c6d2f2e1b28d7497330ebc8c746cf8c221b3ca2d42cf82c2162c1d280a9059d2e2e95481ac813f05cc04f4b7f8ece186c2164b6f8a8a2d12599c62108592c2e2be858b0b0e2c2a40ec6110d86516a404c15b101238f440e442b87c610aa597c6090a96516a595c66f2025136685684d89643190c322875e96270b745a44b0796820b445974add94aa4f52533c5f914cd2aa633f885705d22872553c67110312a9615893c302f929be1728a6e95472aa41718c7e95434c142f6864905790d1e1a38f9a952f4fcc5d58a9695370b941718a9290af29ac42b8b40941f283c1688adc952f210415d4a67807e4e1c1f54a53906202d2526cb6f149a0b9c1728a78949b2ab41718c80946345ec7598e591aa127c654f89f116c9285e9f9884093e30b8c63a49e985ce0ba45a249e1878e032c04d81e2936b2fdc5494933851602e2487c45d00720fa2447d3ad0ab90bd63b982f490fb21f416682cb14dd21f65f882e31499217e148803910bd1eee32487ba90bf038ca3a485985425042056c089015920e615292b28f2f178c3cb4835911e20e441a485785ce31aa41fc2e30596292241cc2cd059629da41aca5305c62fe2419c03d07d120b681f845d22912076404911f0476452a40dc7a910331dbc345481796422e941718a329013091c8c447f98ce202c23fbca1906be285a01ac29b00691f263a187530d151eee0be8283012a0afa3d6c0c5160e4ff4595479f8c920a8c203479d89564e8c814402f8eda00ba2dcc4ab284101a60978068887b109c2dc843c89b313648b445718c3615c23cbc27711511e4689d8a308c9f193c2b3844a8eef49a497484468e770c54193832b21911c6638c8313064a46da38cd0f7061a435238ac215057d1b8636292648d5b1ae4370468f89f2306a2e5c2f12359171e2d993b88b87177431b456388621c1c0b28b090ac6215c0dc882d08e515de0b0837881ef03dc090814126a515c63b384ab274900960128571095a12ac54f457194fe12c464e456d844608e4699456b8afa10c42b1c5c327a2158a2b0c73706f5156e2538a668a6736e40888e40847f31f411f450d8c8e112a27ed20323fe10748fd44e78c5a17b2270c45d08ae3d4226dc4db20ca41a4227906689b7136c8ec845323ad136e22e8aa489b342b48dd8313220910562f88d1a87ab176c31843d18402473a0fbc6c5069d02be06f80ac806b00d40c180ae80eb00c403a40ed97162e941af8bca81d70f0c1e380eb01da391c7358dc5051e2dd41cd8b72824b2ccc0fc40ed9c2603ac1e183c701da39ac3248289003e36ec1e183c505f503b6709839904d60a9c0508dc081d73b9c70987291e56374c1e183c527f251f2074c65b0f31021e3798636809f38d4027808726ae3c8a043c04f010e03a47b94087810e357c27085f901da091478840e98b6216d422780e8810f17e401f804f01da16c42da80870f36136c10387b50ffa03ac1f492dd1ee6113c7ae40eb883223e47a240878b6a013c2d8808701d34b747ae4087824a3dcc2da8d371e8a17e401f80ed089e11a41f48f110fea08b43bc8f491cb6018430582431db2053c74784d91be5013e0278f230b5e16d47b981252369013e02794431abd013e6d3803701da07dc2d985b109ce013c7c985f701d63d749af8e7b010e091410387af0f6a1ff41ea8f2307a213841f5877709d613cc07484e31ef90f562d885b507e2111a075c04f1f2617dc6d3824501120f54273803701da07dc10384150f5e3c8c3bb80eb251e37ca027cda7006e03b40fb824501be013c7a283d31f623d7404484151e4613f405684531ee513f6273878f0eee)) (q (ReplayFast.packedGroup 6 0x252416a8820886b205421a816d0d0219842b1880d92b60b5446c4435902a10d42b189f70dbf0ba446c468193f627dc4b0848d12e915ae1ed83df0d721aec4b941819cba218c0c0896a8ac715ac2be848d0ac515ae1de8331018221a45c889e2886b1ce433089fb13ee07bc24681650ad50f0640a83bd066203044e789d713b6274c4de85a7109212942bd870712b216f435d886710d621dc449866312aa05b434091a88663253c47182e9140217942f485df0662196c49f4331858e14a44b140c389e6427a060c94f018217a42f285df018624fc32d80c111c60ba450040c381820b7447140c186621514060854f018626c460d88d501aa253c171891906d6219c44983d907b60f0462786a906ca1b7c44d43c18a8a03042a780c3129e30ec4f388f70afe3dda198c0c10a9e030c2a289b1183625c41e086bb136223541988919133627bc3b787f90d150f0630b894f06be26a2198c62106c23522061c0c10a8a27aa060c0c30182153c2f485e50bbe0cc432d893c8663153c06088dd05ba253a061c54f018227ec46e80c3003a0f6400a83db07ba26dc26e861b0b26490404183f913ae122405884808187153c06189fb095e26da061c96d1391030640680c1095a127c46640c18ec60cc4060828b1876008c00a80b9078210d4061811b189e1ca40d94435858e10d4294c2dd02d910d64a98c2d12b5030e4068331018603021e0c80d0662030461d85790b420f04061c0c302da0b1c47443c181463ddc1d682c702da10d44ad4331987623641988c3111610cc6406817b0186253a060c0c1133a22da060c80d1876030428985150662196c1e0433187b20f6c26e859306622edc0ad832311350f0649d8931134a24d424489fd124503063b1880d1876008c2f28015133a24ec498865d134a15f449a848917e2248c06081d3078202e41ed83df26ba239c05288ef115a4284294908c933b20341ec83db0cb613742c9815b17f2226a406cc431356232406a8863104e30ec4d98c7902da20341718910901b2324244816d101a26b44dd80c51339310e46484a713551ab624984ab13b5030e3b180c310ce224c1b290bf18861ab43548c4f11ce196c4804c4f87b20f7c08d85a10a49310e0f783651a3d15a63b18568987716641704c318afe3ddc4a74c2d875a4e4236fc61717f21b7a60dc4ad11a92fe61b2894e93fb0b444a749a983de36b42fe86bb12e126961ed83dd08620fe491d496d92ce0b3a434c3db07be1ae435d886892b30f6c1ef896d1cba2742410c3db07be20824a4c3db07be252472e895888c70f6c1ef86b90d76118a4b9c9e71cba25ca4d0c2e9129d221624c86611109266e17482d5133526762189360933705b44ac418d85aa06342538967139926560eb875e869b1b141a644cf8b5616a426749918bf23f9a4bfcc791191133601b84cc896700c430184b292a30b8c166816d12a125f61e4894e928f24641fc8914927317e4103492f8cc619844a984891379084e3018212901b07b43b5897d0b8a219c449880d1272196c4be802307b200541ed80df05ba24bc05c90810836422a49cc9670cb62cb433890bd154e185c49c82dd126924e616e8947125e46a4983893892fb126c2538967137925d62be9382929f05b44a79278837f0f741ef81be929f05b432d894e92cf0f6c1ee855e925b1654170473b875a4bda38cc73b0e31242e2d385ab0b5a2cbc4eb48ef87ba0f7c0b181611276151c49448eb9216151c48d48c787ba0f7c4bf8547136521a64ba8e5d13d5209624492ba904322fc72e88d4902b20544fe8767140120563b0876313f5118e4758e5d11ed0b861ee83df29210b3e253849113ad05b60b6867105c105b60b689a1118e12244ca899109222fe20b6c3df07ba118c4ce854712fa0ef42d8816d0af2231c0f68489132a264424882e1018a16b41e3876f137e1c34477875f02c220544d48763059e208240ad37f0d86259c4cd81292741118e0b68579118e07b424489951322124417080c50862205423180a71043196c4964815904220944138869254611ca0b6c489132a231c4c88491004600541ee942d133a05b447780b725690b864d288c705c224b424489950cc212744c88c1b13421d9c40a8489132a0f7c4df889d133a25f44c7c57d0ac520563b388c703da2644330849d018a008c1ec801511de02dc2c580a51e662054840841b131d306e4638995134a12745fcc991118e008c00a83dd26ce110c47780b7133a029490e44898cf61222483c3f9109a4de2244c3db07ba034c244490392060b8c16588ba920722cc168890688db2dfc4cb890308d92fde27b910097e30f6c1ee866f0911240e32d89030bd217941ec85df17ee2fc44d08987139224f41ce83e324012fde32d876f009e008c38793bf0e5e504433883ff0bd21b9c35a4bf187b22fc41f1849f24552fc64c88be392620b74466490382da240c4f985811391240e0b685870af62712236cb7f132e0f741ef88fd08da15eca4888fa8abf19bc240446d932e2f8c5bf88fd116207b425685bf10c60f641ed83dd07be48c490d92251e3e11b4479866f0912034c935446d91fa169c1ed83dd07be0fe423688f71cba152c475890317c21d8c35d874b10e615bc2af88fa97c70f8c4784b7f8eea4df2599c54913852cbe2a489d082db05b49fa494f918e24b4163894e965b) (q (ReplayFast.packedGroup 6 0x259c15683d907b60f7c2278453017a41f4841846913a612fc5974023831a030c01183d9002a0f7497f828526ce02dc84a844f21090a16061800b12ce2ee20c6c2ad0af2161c2c0828505c227ca061c0c3055a03042f482cf0d6a0632167c3d907ba0f7c91084f3248d06361ee924c818706344968181001606344b383bd055a0b3c2cf80bd0782196c393843111f6030c49d40bd8b3e02f400543c18016259c2cf88f3055a196c3938935018702a406143bd930a10c44c142cf80160a1415680c1004e008c1ec801503e602dc24583bd0e52048416784f317ed0ef6005870f0eea0f043974285801615e45bf418d855a06342bc82e107790636156818107ba0f7c0c685570a8e261c14283e3118d0a161ef8181137e0cc43b185bd10ca208c142865b00150a161ef83dd0a8e23b449480a908c90636142818c859f48dc22b90a4850b002c5f881d307b6122406085e9004e008c2f283df059e1c3c32d8285072e0bce23182fe859f12240c088c313fa252a0c6c00b055a060419880c10bd206343b185bd10ca208c167898305e6168c35a848c8a531aec1af86dc891b0ecc32d86ab126a0f64246846505364812246c3e313590bce0c0898300160ab419880c10bd2009c1ec801507be1c3c3b786b50e5e1aac1d9812123250b3e19882ad086215ac179418d93e610c44eb400b855a060406083dd07be0b3c4c5854713ee06344fd852920320f641ed83dd07be002c4ed848d086248841f189ba8a530cc415682cf0302262c1ef83dd0a8e27dc2c086ab07b214a49188727246914a619882ad0d5603042f486b507ba0f7c928844f24a906369b382cf07be0f740c0898b0a8e27dc06083db031a27ec29489db0862152480c89ef247a0fe44dd4529859e0f7c1ee81811316151c060890100460f6400a83dd07be02dc47080a50a5240648419093089e4262294c3db07ba0f7c005418d859e0f7c1ee81811316151c4fb890102c60ab42c083310182008c1ec80150b6e1d8c92e85a310c6209c2948961290e276c05b88e10916029484284f5031914a67bb816c81870f641ef80c289170f641ee83df249e48c422b90a088c739742aa43c1818217a435a42cf87820f7c35b80c107b60b3c5f0440d86620e6469543c1859e0f04252833105e60ab21e0c94f05d223721dec5870b0227ca167c94f05a60ba449682ad018217a41ec83dd07be236445d848911a210c42479221248e1ad4279924c817b008c00a865b017906060c083df137e24b419880c1059e23f447888f51162129c23182f397f21a8a167c18105c215e4496833105e60b3c4e4876303d2497443287a129190b3e0c081bf03a624b41ed83dd077a120c16788dd091a23421dec181002a0f7c4df80c1004e253c09082f30046060400a83df137e02dc4968331018217a435a8365215e519c46e42f3830206fc0af892d066203044f189c111a61d8c1d1855a855b03044cb418183021dc49be818126ce14a419885790ac60f0417989cd11e20ef44a9894f073e0ab459943bd82da196c5f142f38ac615e40c085290e0e16a41de833101820f6c1ee83df05e612240b68765081a276c2a48431161227bc80c88110d7248f4923846b10ed1036179816d078e0f042bc818126ce14a42d786710cb61cb4393837f081a22c416e88e6881b0dd401185e5050e0cc40b685e90bbe079c1cf8549081a1b443f78dc306aa0da49f0890505ba22ca179c5630af206049b3852909162584474896712aa2c2442d87a5129e0bcc32d89228917158c2bc818126ce14a41de833109162404231896711e619a436f885489170f042bc81810a520cc44a7839f24f2259c2a482ad13a24e0c24589b0855b1d940b287070b520ef435c889f10b620443f38877055a0df21e0c5630af206049b385290e0e16a41de8331018227944e088f50782259c4e78b0910b620443d2868112ae19a443b86df8eca253a340c16d0cb60bcc49b45638af214a419880c107b60f743b0856307821a0432f86610902273a1e0c33101820f6c1ef83c08d0327041de8855139e12244ab82d511a5158e19887610af206049b385290e0e16a41de83db07ba0f7c2b188f108c61a0443b8855102223cc44f800b11ed1a061ed83dd0cbe198424088f28ac7158c4a740c3a102030c84c4563866219fc2bc852902ca1c1c0f3839f0e5a1c9c20687e50fde0df46e1826b05d20b9493c835506be22cc9f088be881b0e7c38383d907be1e8c408818f081a042c27b92148a5314a44fb86df129d14a606089df06ea008c2f283d9002a196c49d828711b202e44d989c5014e0f8c82a826d0a5106060c085630d02196c49d468191b20b1c294c52912b5158e0c08563129e0304406918d10c6214c40a8b090d021224410c65b16592056060880d06620f6c1ef89c11092270c72e896b06be356c32d839d126120362bd8b128d030cc406089cf109225641af865b1ab60e7449a45638302253c2f485e50bbe196c49e82dd11b910d625f914087831ae435d896e830320541de833101820f6c1ef83c1138227244e6892f138a233442485a70af61c1c979818113850f0619880c107b60f741ef84350782158c4f289fb13ee212400589ee8ac710d41e08489101a158c4ae82d511b9158e38385a9091220541de833107b60f742be84a50b7a21ac2b188770cbe12022b1c6b90d76) (ReplayFast.packedGroup 6 0x24341ef837528721d4c197896507be50e40ff820125860dd401089a304061d3415c81d3072e25ec1ce84dd06aa0dc44d385711319137610081ff28721d343ac874525860f1c3c1898d23fa241c2a58998873b0f444c9437580420f7c26e82e906ea1dac1e884bf091a13dc1cc839f073a23fc79c94391d0a272c32f909d131e27d227bd4390ea60cbc4bb8d7506be27fc2a589b9120e27b226ec3df05d2080c0ff820128724b0c15c874d170a262225fc3d103fe080496189d8804300841ef848d13f2236c174899e891b07fc10092c289170f7c0ff820125860f7c1e8848b091a119446f849b13b112362f0822d03fe18d45bd448b804227e417388da88cb00841ef83d10916119446d448b80420f7c1e884b1093a2752244d13f22920c24858446d918a23041cf88ae88cb1264467439d9282268c1ce898887a3034c33d83d080430f7c0ff8201258650e43a282b903964d9c2e480210bce080432e872d054d09be02d826e88c7179c32e43df87be24844a682dd117110d68208291225110b6146829920a50f7e32d83de881b1c3439743df92be253417488b887bb158419c43db8ec634e21ecc67b17550f36305825b26490f062988780877b1b9c378875e87130ecc0d74359896212945194331808a020a179c00b0e261c5c8d142e18cde42da156d077241e0614877428583d2079c0f28a74837f20d43cc418d93e227a45378a208247215c54d8aa2817b02f48028421240502f620d8419201500562fa83ea8017002c0c680bd0aa600542558284817b06340df80bd0246002c1ec83db02a2056c44d86f328690a1625788dc837f048c00583d907b601c42c986ff050a106c8ec418d802a268446440c188424752013c4170ba9007626c8f3b0ba500564a7801500160dc4060800b0aa6009c00e8123128627ec47084ad217d030600e80150246002c1ec83db0c5e226a013c0c1004e0f6c1ec801d001600543178592804f0074013800b12f223842a5855313de27ec483833124f1030600e800b07ba0f7c0ad854b0aa6196c17989fb0a8e0b841cd898a803b25fc005818d002b03040df88c9002a007404180bc837f06fc171894e817b048c00583d907b6164c37f8ff9017a3fea0dfc027121222cc488800b0a960ab448c891d129e241c1ac89148183009c005854b0aa615441c4891f1212246448b891d0d7a2444459890703da030448a8bf103a6244c2c385bf10ce212c21a81bf12350e260058551003a009c2ef8229077a0e2400583d907be1bdc37f815317d10ef64d7807311a50e261c4895111910e2611c812307b20f6c8c2841b23050d662448902866312244ed42cf853e0e22142c12307b20f6c8ea842523c509467fd84192001048620d842723cd02f620b8ffc804f0a1400586c506de4d1c37083db07be397409185e9004e154416793490ce204844d7830106ea02f476a83fe82430b3c00e80150106048400586e1059e4d2433886c506de4d1c2f48027265e0ffc18041218016154401380150242002c1b7815104a21b8416793490ce212242a885530d8a4d1c4a7820907b60f7c72e81230bd2009c1ec830106620ef48f483c109e60d621e0c12313c6273c5c78936877b002c379807907fd0d6609183d907b647547fc9147048a251a198c17b004e0ebc139846d28a20a9a167c00b129e497c410428593760b3c005836f07b60f7c72e828505e7048c00583d907b60f7c2a8815113ca406411f91e523b61bcc20c91f6850b002c9a385e9004e0f741ef828485c3048c1ed83dd1aea356c35685790c490b3e005934706de0f6c1ef8e5d0bd2009c1ee85511376094480c82858a8e0c02128c12307b20f6c1ef91e523b6106c7ff41bd8d7a10d20b6c5892919048e4a7825102da0a14167848912160f341e58355001625f41ee83df05c624542a585530aa2125c06289471232247448b884d120e171448488630d8a209c23a873d0e7214bc29581bd097e048c4754251801605b414282cf09120f341e588b311a2152c2a98251049e235446e83f9104a10b2142c285055b154c0054285859e12241e683cb02da002c170926f050a26844ed854b24be0ab2142c48902da49bc00588d111ba23842a5925f2052235414288be85c30b3c966800a859f2cb432d926c855b25e44fd93cb13dd0a169e9937882db05b400588c9134231e40c6d2cd137505b6005891106c605b49a486e106b225a20c0c7730c5e1c02098c74d0e5d030e21391aa818312b46214023806651b2005c18d0016060419880c107b60f741ef82ad130227044e480c3135623c42a38163101a15a40f485a310ca008c3d08e5d026225ac29f86bb0e861cec14242ad801606044c09091031a03042f4802707b60f7c17942858186058c005818113021c3c0c689c9018227041988931081a1cbc354865b2672186c4e6418d8a92008e00583db07be270c011818d137a26ac1fc923f092e23320c6c00b0046259c4e688cd13560cc41ef861b095e137492940238016030401189c08187002c0c083dd07be26042a389c48047008c93e40bd936212fc4634023801606041ee83df0a8e2602005c00b0186259c5dc802301860ab41ee83df031a0a1422e80bd21261c9c2799096817b02f4011428587ba0f640c683df24464d9c01182ad0182009c00a8727244e13dc09090fa831b030c49680230016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d42fe41b9893619040bf81b90eb21d1c2d785b5097e17f621f8ed104ba1a2a25fc579039e075c08d81af073216bc2da932f0aa20dac25f843f1ae912fe1cc88c30b6616c46328c6718da304c1d987630d723eec61b41b9893615e40e781d7023606bc1cc8641118616cc2da88d50aa235d46328c611682314c63686210ec61ae42fe81b9097d23562d785b5171a230c2d785b517020b5c5ac48c18b5e16d421f8e28917f16bc2da8e07087e0bec7148de906263a8a425c017010519061aa817f11861d5432088bf0af6318c1b2835706c63314610884b16b522fe1aa87550b62319c1b2835706c6334c6118b5d10970604370862f041201e231fc5b11de63bac31f8efc8c8316bc2da811b087e37a418f8e28893703bc46184e90aa22c1424d836515d5126e07788c3158e2bac1d388c311963eb457840ef82fe230c2d8817b0afe03bc2748c6709361544669449b8d721d643a3864109350b7e0a98e0c82ff230c2d8817f02f6232c27488c1093222fc2bf8cd10cc207a42d8855119a640a443388631096209c5258c88830b0c54706417f830a05fc46188c1023623542bd8bc119860b7c63148d5918616c446a8cbe91af16c47178e170c7e388a46ac8c30b6215ec6688bc505be319a460c5af19aa31a42d782df178d06164618ac711822c0a0bfc8c30af2073c0eb817f035a06145638b031186230616f8aea830b15e40eb81cf02fe06b446a85b11186232c24c88c1030a367246ac57903ae073c0bf81ad1182230c2d785b10b6a333c5808187030a36247d787291b2e36cc2ac8da120420c5c6bf48c18af2075c0e7817f035a232c46185b1118205fc6b688c30b5e2f1c32e864928a9230624c8de882ff16c42da92dd118616cc0bf88c71f7a23041fa88cf11a623447b4832b1c45234e7c4832b1c5d23462ac84f1197d233e2d88de31bde18fc6eb48c7822237fc6dc83151b8d04460888eb906263902460c57902fe4d5c292449989322c0c2bf8cd089d3230c2d888c105830b042c48ae685832bfc2bd8afa84db178c32e417f8b6216d496e88c30af21d643a781e10b66073c0eb87290cba06bc2ed85e30c923014a0f839509d24bb40bf805900f2082416088c71de639c40c3826c918f231c3a781d7072a230c46485590afe39dc136cae3158e09b456d48c78e9e075c1ca88c30b622bfc5e28c471802061c1368e6882ff15e40e781d7035e16c42da92dd1186231c0bf8ddd1dde3cfc466c1871f1505fe2bc81cf03ae06bc465846902fd232e46185af0b6216d465b8cb90afe2be20bfcde90af2073c0eb81af02fe232646185af0b62333c5808559030e3bf20bfc6171eda230c2d885b50ab2334457f8cb70cc205fc7c148c783ae15e40e781af1186378c7798e71030e0a3c56348c585a62b5a461c8c70b6a16c446284451185231646288c788a2116422a8f1926ae3672462c64711873d5422f8d9708b64d5c78a43b9801a0ee2460c5af0b6223045868b010b022c52460c5af0b622bf41ef8cc0917f03bc06b48bd878616bc3b8870f05e922ee35e9140917350243709282916f12b46ba48b583ea4d92459c4130b251b5619590c68ae30d6c2b84027804e136203ec1d5039a01f2035c06b0da922c642981ac915f0824990860b00f122b68ae8317227122a60688028913f0b7450d433180c60cc2063c091018d164632386092512003400784110826112c23c84b501564a942c8488d8ea61d143804881876a06ca43bc60b03fe1bbc94f93090ca217b2434c60b04b618d217ac60d2419002e00582f490bf002c550485b80164fda3cbc00b0f2d139e00584e690af002c97140ab801602aa25ac00b096905d6005817490ab002c8f5485380164f12426c00b21c121260059114907f002c96d46bf80161afa41ac00b23f120ae0059380904b002c8d1482380164daa280c00b0a0120860058c8e8f0b002c3c2481580164e32408c00b2809203600593048fcf002ca0c47a580164d3a3ccc00b26791e0e00588a88eef002c665476b801622323a6c00b25dd1cee00592e4836b002c0da470980161c22099c00b02651c560058c388053002c01445ed801617b236dc61b0db50f763f687eb0fb21f7c1ee46e78dce0a3482c46e7a2620a44823464b90821ddc325931e8dbf1d3434546ad83aa26520b6c1e902d91a8e1d893a88d1f0e6441f468188ba217a312c03f1c5512362f5848c8adb00fc49c420d841a15b230cc6710e2917a62fa868e882b17e420a41718a2e0fba03dc17100f50b3e04882ce8bcf000c6f345e580063c5a2efc0031aa9172e0018f748b7f000c7b845bd800639522c3c0031d4115ae0018ece8ad3000c73a45638006389a2b0c0031b35155e0018f528a8f000c7b5452b80063de227bc0031e6d137600582a900424d2a25fc4931055126e1b28bf2891b1b245fd448b91021862236c3bf19650f7e2c68fc0873b0f7c010839d0cb6008423682d105aa268a236cc0b004111962f08634873b0e7449543df80420b1416388c487a30e6c1ab85ca873b0b4445a437586da0d32197c0031ded00861ef8021065e119425f849b091a237a197c02107be0dd41e8820303fe0804a1c92c305721d4c32f874d11be074c19783970ece23141ce82df11690e7646288bd073a0d5c6ba439d9182233c1cc846d1e723a14465909d131e235a1bac3750916) (ReplayFast.packedGroup 6 0x24964416580124a62088c0090ebd03ce00481e28147018412d936880f3177431a40518f621dec731404f8bba1ad2004c17f00f20144027851300f22a34004407980f239047868325014637fa03cc07901e50166030805881e7384419581648147054c0044079864e0ca40c0405984b221b2004c11100123b940bf8ebd064e3832004c11100123a1c028804f03ba1d54051807904120d44941872b01e500260c2830f061a04441888e411c1a014402780090dea144c9a0400980a2013c2d785b100b2002429088431ae506160888185062e069c75e8f0d00a2013c2898a8c834f061408582ef00a2069c027418585de01440278165030a069e39588c6830b0144027872b0222054c0c28ee48303044410f41659ba204440a98ebc81470144051804e8223014402785af0b6204440b281811c820c7470881a70bad0606088832106323c340bfc0510e5a013a088c11100a2013c03c80a38a26028a088c11106aa03cc028804f0e5605960b28e41064636e20b2c31f064237fa088c3550eaa0774104835100a2013c088816506420c643968f0c82cb0444028804f1c820c743968e1082230d54028804f25061cac3328e09060a3842079c0f30222372c18c8dd082230c7c1928ebc81e738340798db881df08e46e640dd8c1618d206bc55106e500f62f8803d07d9028e379934080a301443a780d70e8e15e432d85b10b6a3ebc39780a3118603bc06e88cb0932146c2838de91df23d544668f6c81df13a406ec579039e075c06b81af0e9e1d1c397805103620a8ca178f990a4616cc75d85b10b6a3ebc0a9851b0cca235a06bc051076a028c02888c30eb207842d880d70cb60a8415e80dd0afe2c0c1698ada81bb33441698c008147230c2d78c6900a21d640f080a30cb60a8466a82bd09bd028e2d788c318d20374624839b014616c466785b51dfa15647d78ef281bb16bc46180dd180631a41688a9081bb01440eb80f0814716bc4618c690b5e230c81080dd189216cc66483bb01460e6c0778cd70d721d9408887eb03720f3a088c5af0b62333c0b287070b6a32e40f085a50fbe21cc1be86610cd209ac66a92f5180503be2bc874f0e8e16cc2d880ef0e5e21848c840ef8b5e230c0289021285216c466783b509d21acc07740dd80a21d3c0eb83b10725028e46181dd0b5e1d541aa834f06ae3092028c5af118601445e3817f0af2073c0eb85b10b6a3ebc06e80a30222424462483a103021a6439486b1035e3f1431f41818b5e271c0db8181184906de3ae874f03ba1d1c3aa8353115e1e920c0c5af178e31241d082f10e523a32088c0a301ba16bc4618051138e2f1c0bf875d0e9e07743a381d70eaa13a458086b10e521e941d68e8d072622bc62483531e0d028e06e85b10b6a3ebc2d788c300a2333c5e3817f0e9e07842d981d71f7a06047cc9283022208145af8619036e2c0439483ad01460e5454c8d88836f05fc0f086190af2073c0eb8729277e2a640d841818b6216cc7de818101ba16c42da8faf0b5e230c0288bc716021ca41d68dd111923bca0c0c0dd0af2073c0eb84b88223388c2ac8e2e81df03bc4638509022215647b483151d3904467c483151d4d03be71185591c5e408428488c681bb16bc461805102fe037463483550b5e1d541b1836516be060466b40dd8b5e230c02885b1199e1d3c3a385790e5e0b7c1cc8bc702fe078407781b702220ecc6348c4901ba1c1c3f587df26da0df4601826b25e9044646185af00a216cc66480ef025230942d88ccf0e9e1d1c2bc872f05be05fc32a85b51f5e271c5e38b01087a2d7c1028e231c1a15641b78e2f18d2335c81087650222028c3e5443d83c207743aa861906d6082c313821d076e0d3c93a85ec81df16bc46180510b62333c3a787470af21cbc07782df82c6059458083b31891087e16f8db881df01442d788c318d201442d788c30e9e1d1c2bc872f073205fc07781b983d62a42077c3bb0b5e16d465c8bc70b4a03743f781c5018a2a4206ec5af0eaa370c66b82d716be0dc40c040a38b5e028c54840d79b7e2baa028c8c30af2073c0eb805101ae126c320811b11aa06bc1cc8d75174a2d0410288c081af01440dc80ef02fe087c461875903c216bc2d888cb01ae2bfc57585510cd2037456d8619057e2b7c104835f06761f6c435884f272611ac9bb421f82fe01442bc8641097e073c0eb811b035e4d741d9932f06d622fa028c17f118615e4274864100a216c4461857b043e1c142d985b11f8640848c88532843f13a42bc843c837315e424d81b9087a16c446181b903ae15e424d85fd0af6073c31e821f035a3f0c382cfb111ad15ee382857b178a08145ae4705978208145ad421f8af21d643a787470b5e16c42da92dd0e0a3f0c0d1863f073a1cbc5cd93bf21222a640489283043e2052382c5b30b621e6c46387051f7a233a3cdc8c30b623f5c46b88cf06261bcc35a869b1d4e234474e463d8b6206e40eb85790936073c2da863d25ba1e6c0d780590e521c1646185b30b62231c7de88d711a60cac382479b8b6216d496e85790e9e1d1c2d78fc3034618fc3978b9b00f2424410488b88c7b073c0eb81ad0c7a042c004470591a23da22fec8c30372126c320817f0af2014221ec1cf03ae1c12028c4bf039e075c3829341045a1b4c31783710f363b0c6a08051087912fe3ac87470b5e)) (q (ReplayFast.packedGroup 6 0x4554820802d01be10d41f89151282e015c0fe80770f0e1de440082db0ba221048a987930112114c21d42dba2a210b420241fd852e454402b83d3208200b406f84350c920e7430585ed07e20acc1e3822d05b6093c8a28633040a0c3489c9157108207f407a91530f26022422984b7106e1df2319c6fb0d1218ca441c755052e10d41ce83f105660f1c145889f0b751d5614b843507e219241458aa70cb9017e01c83e10b7619fc02f88411b1d10b64208792852f0fc41ce828b085a19243aa8671052e1e7c4418689114e4a743a3c1d30e8d21c643882d705b229a2453c6890f3e19c4324839d0c1617b40f1816b017521de9048427200d218662b82dd14fd1c2e8e9832b21ad111e13c8860852f0fc43aa8671085a192414c8297073a0a2c43b931b253a4fcc827827d03a608bc44186890c7e078c2f686070c124b14223870b143e0b745a148a5954e0fc243bc3f10eaa19c4216864905320a5c1e3839d11061a2430585ed060a21da44fc6890c92182c2f68205079b0f3412d93470c6d220e1f88aa70ea921de102905e90e3227c59f486d878e0acc305875e85f30be42f645338a66484a430d20f08aa482a421d2072012106c8ff477b8082072c9dd84dc8ebf18c43acc6bf034d02d602080b50e2a00923aac42d0c920a2c32e47518e420c12216c28d052e0fc4974842d1d0a46749ab91990ea24b0c8d3919b1116105c2348a7d05ba31523a8c297051a10b49ab919907e24ba4145888b0ea222942dd8425082e3fa469b919a8ea3108c2dd474f809202e23a3c1e30bda181c10f45fd873a1d3a1f8c5fd051e1d441f8935715321ec43bd87471f9517f63a883f126ae2a643d8877b0ea90fc62fe83f10ea20a2c21a87590ebe0b0a2fec3f10bfa392c12e8e570ea221b4147884315324d5c7e587b108362184896486d87e217f4725825d1cae1d447e8884315324d5c3d8841b22a221863048c4c90871d4441ac28b291610d2005c5dd0016206a3c9d15308d2454229cc539081d017e2f8805e886b10d4147829b20750fc6a1287510bfa0a2c1f880a115324d5c5e787b10f2620d41479133084e3f2a41ad15b084e3f423c9cd0102aa050c1a743f18ea20a2c3c9877b07e20a3c14d903b1f3a5044213800f2512410a1f8c751051641047e88291084e44a48a783f128211ec68a7828f22551e6e8aa84291fa11e4e8ad829b20911dee0ad85fc858b29ac1628a488ea31d4414682970bfa0a2c1618d4d04ba09643af842d1fd24d5c3a391988ebf1a1ca0886490f76026431f47518ebe0a3414b8a9926ae46848cc9425084e1d447f4475f852e0a64145842d2822003c944907120f217f4a1284270ebd1dde1b594688ebf056c7d1475da94e2082332c6870c7d17f614586650bf91d66305839d2822192400b8099050617b493a871307251c2e83a907308d241da31ec32322b917f631e85fd22520a448209357229e1c2c3aac7471fa11c2e31e85fd22520a4482080411c1e1c2a31ec5fd051a10b49ab91990c7a3fa43a3d425084a222a31ec63d0bfa0a34216935723320a2c6a694250d0e222c3a38417233518f62fe863d04d21d46146842d0082399c385c28b0e151d3e3f383948e3319140b246699dc618c22fec28f052e19a414d903b0bfa0f2431e82c90e3218bc899826126ae504c89584190a961e04896474d83ae08aa38cc29b051e0a5c334903b0bfa0f2414587a90e3244c49ab912b2826105c8968747084a3f2a3a3c0411a6e201405c47198c7a0a2c14782970cd2381414d903b04d20104385c157028a1c161a780b88d4b1dcc38786bf02220604336883e8cd30a2c332c6490506504404c80951c8e0e7431e82c90cca1ea431f876f0e1e09840f181d70bd9199631782690c83055c0a280f28c7f0e74315868903c617b231ec28b058517f62fe8297051e0a6c8938a99207d189e42980f28c3303ec01445fda28a0a3414c91971532418a2ebc0ab0add173618f832322ed15d63a885748b6b0a642da40ad853202b22dac0ad0b9a16d2056c0e3006e1e4c05645b581c6022472180ac84df0aac13740ad806e02b22d9d149045e461a2d8c2370486448a2d7ca1f07f2288a165ca4714d20b2c50d4533865643ba179c20505fd064e1e182f3022105ce0b9831f060e433a0b9d0df062646c20a4c17302de00a209ecb77092e12b45b1405d808e04f40a4834f0a6602dc0c9805c8b4b072c9c24591878a04bc079457f86da4f822bdc719115a42aa2acc27d02e64e6415e4533873a0d3c0238815016d041e08386a51d01148e99d8f6309c91486290945089df0d5c3f944e989d213bc88c84f921fd13be27684ef220913a6441911a89bf394ca34836d255501ae04c80f28013002403544bf801221da17ac00905e912e60048590877b00241de449b80124d6a24cc00913c111ae0048aa4887b002456e43ff80122e2a1f6c00916410096004802486ff00241bf40f7801203da1f2c009252d05660048158875b00241f243a180124d0a1bec00923f90d4e0048834869f002452a430d80124d32182c00926110b7e00490ca85a7002495442b7801221c210fc00907fd081600493b08203002408041e380124eca02ec00900b9078600482b683bb002438541d780124c820e7c009114d06e60048776836f002497541a780121d320c2c009253d060600492a482ff) (ReplayFast.packedGroup 6 0x1b1c3d24719a5561e02235c46b051a0a6482a4199833220d400e805f04c609a41048223284a1dbc38f879b03ae37943d842df8e320a3414c905a833320d400e805f04c609a410482230ede1c7c3cd874103ae067c0cc82de85bb503c16e93348e830a2ca0f8835003a017c13182690412088c3b7871f0f361d3236fc7410dbd210e0048412906f0c1435a4835803a0b223d8c01d04c651a47f982990a591e6e02f828b0e3e1c943cd479d83ae0b7a3cdc20904460d141b687a902211e4e32a876f0e3e0b6605a8110827704ec16b82d914e91b061e382bb057a01943a34165802e059218bd14d226e0c5c854452d8d823a94213852c803b00741458aa719d9008633882a900420f1c3b986bf02211d1e0eb82288d8341f484384211f4913a61a2811088d74a1489540c3a08a0a44896401d803a11ac961821925ea032c0ec81d30ce20aa401083c70186020442a876f0f4a0c3410281510211030e360801d08d64b0c10a821925ea019406581cb03a619c41548021078e017c14583b70ede1cb439487a509360c3440a81ad0e9e030c29284e910c11bee07180e51f3a0a347cf46c1803a11ac961821925ea074c33882a900420f1c3b786c1040a1e92274c4d922ca13a418984d08ba71c4c2f6446b803a19241e3805f05161bb42e9846b26362e74320446b803a0a2c2e9827d0ce20aa401083c701021c540ad815710aa11ac1304165801a0592365c5c70d9617b2322c13509ae15522e9c28b00be098c1588269003a19c437d453d861a14921ffc73b11190e1e2838dae85a713d427f90a283fb40cc81c84f3206d052e17a8410816b1b3436485ec803b00742e9826105160aa401081fd029602d404082d30aa61d1a169c2bd019624ca05ac28b078e017c37682b10c8100762e98261042e085410c814b1c8a0204a21828b055200840fe83c700be1c7c392872d0e52044405a92e9057a469c0e581d905a60edc24d835300390b4e15e81d3078e017c14583b3070e294c2a48746816b0f1c37682b105a602d429e83b703e20ffa29ec2a9004209f41c0871510aa042400e853d14c102d615882a9004220c405a879e8ba7056c0a5c263043209a4145814b29020aa401083c70eb2191431f40c3a5d2469c7f9828d0185052e1348263042e0864722805f05161ea42e9935714621c7c39287290f360aa401083c70c920ac42f6814b040a171c3c092b08ba709a413182171c8a017c1458a310ba61ca43c9879b8e8e39842a786ab146d1e4e1e3805f05161bb415881588ba71ca42e992e9234e164a2e9c2b10f3e0e040a584d91ac6109c2e9477d8f760aea3aac6490bd91d1e974926f0dcd1c66899829120911bf61598758870f04441cb82050da1052e1548021078e04fc0a5835301e60e1c1db46fb878e0af40ac86ed870e02640be46658e3e1c94088463f8dda1bf40884633908618cc8038417200918ce20f842523f516e62dc86308ba330441ad8c5e8b731c643ac43a595de0e9461f44fd828a0d3a25bc4fd1fca484420c9206888f14dc1f640c39fd6111c0618fec888f106420d8ff0886b1afc38044058152029c50543f18282053407940bd817a21dc8fd42c7813651e20fec67903f90b161048223040a0d241f685ec852f0b1416e82c717d909e613c844723fd04ce104822301e604cc16f41658032215202fc05f07e20a2c0b28d0d07e2059402f839d080a0a5c338868925864a7432487470f3d0a5e0b283f10516522c147d4810575078e0e981cb035d059602f83f105160594147867103c50a3e0b2805f07e20a2ca4081e3906234020b2c3f100be101430581650d124d5c14b828b0176078c06982b100ce3a14445828f0f610596202860b07e20f1c14594810ed60592202c8a5080910b67f7842d1fa610a48b3442d884610947ee440580be4d5c14b828b01764d9c2dd86731fdd0f4e0d0819b01e50a3e14b83d3051e44bc7e5912d089e03946ec43d39fa2454c3c980e5089e2a220f1c671073a4bd442f879f02d6078a14dc5cd216107f63a987450f52190c39d870081d3018c8d385b880bf1d5402f829b052e0fc41e3839d208e03a482194431f3a07f41e9841f085a41121e9c755052e07f434483f10ce2017c14d80e9208610d432483c7073a4a3c1e985ed0c5621c21e9c305040a1e72074c29700be0a6c8238755086a19241f883c705160f4c7ce842503fa19c434480e9073a182c2f68305040a412c188903c87a70a5c02f829b208e1d5421a864907e20f1c1ce828b07a619c444f82bf0f764fcc0e98d370c7e411420b887087a70e7420293f30b7634dc20b904483fb0a5c41a405f87a60a5c02f83f103fa4fcc21a8649051645542e88fd1096e19722e8cd372886454420b914e87a7017c1f881fd052e10d4324828b0b7603a694e931b03a61994438405f80be0a5c8ad83f103fa4fcc8aa879b084610748a7915107e6018c2a2840e80bf0a5c0fe912122b6180407483f127e6410421a828b00be453c944804504c621c20fec297086a0fc41e3839d056607f41e98405113e3f4425bc29707e20f1c1ce9155084a107c8a79151085b12e42429314880b192443643d3852e456c0fe829722aa1e6c211841d229e45441f982db8a8a1e020fec29711063f4421a86490eaa0e7430585ed07e20f1c14581fd234e1e0498584b50e2606042dd41fd852e))) (q (q (ReplayFast.packedGroup 6 0x8dc2d8455981961562426c49d2665189600e86248ddb0a8437641d78412075a3e6c1f1248910ce01b87cc848309042194227803a089a017c02f1439212e192832721cd09ee0b7827a90870aac50a482b90fa20ac5a2483580be50d2416d21323fe13fc877482b94420b4459842cda3b2437c27f91f485970b2c16682e317d52096007884a8f632d1c1fc8b428f4b4554123921089fb0b5c924909b08ae48aa16bc2d709f904ee3b982030d0e04ea09bc6870d12182c09b479d905a451a3cdd14914ce47623a7c8a3105517462e8835717e91c36386835b185231b480a8b0486b70d941ad8c128e1b335c1b28c68872b0a3c386845f20c909ee1ce827b07291d3608180f2846f08dc11145b18b62088a38ccab516a642bc59f470d851e477217cc2f907520e8c61e42f995da0e6c572413585f604d417e427b84f60be41c946fb861a175a27ec4fd25fe1e6a375c6ab23d11b9e3b787a50e12171a365c62f0ede1a2c328c66d073a20fa322c41f23a917be36581108ba742745ea4021878a1dbc01045cd8b663f3c11c911e8b6708bc12282431fc116c61178e0a8b0716c42d9457da5121c342bac00f0a1914e620f915e847b08f45d9835d1729075e11181d68a3f0bd442144fda4564bfc84244938eb218da228c1d50ae9111e2be858b156d01ee014947900f50e06820915508be456216fc1750bdd0b5e22f845108b641fa164c2c1199e33042c18b0085832c2c160429b96d6161455c429988c211747b7428fa04e47c422e906a851b0f0c079428397060a0c214842523bd0a0e7fc8423200107ce3288282826f0f142f680b5040a04da004c0090a7203ca0cfc6070da101be03788528043195438482d8803b008400e88a080bf0a6c2e683212225007600e828b0042017c0f9825b033e0a3a029c34f00a5017e0cf8021003a0a2c164805f04b20a3a02fc01d0516017c01082c9078e1e7412f876b0ba507ce14580211a99067e1458021291504f63158687073a17b421f8647252104ee1028824818714dc2404091816a4dd2010c05f027a067c048801d0d1207cc438802125d24bd43739315039604ec061851f0b9107ce0cf8091003a18bc0f992c30dce096412d821520a21bec76441f3827a054c145805f0dda04f40cf83c702a20fc4158825e827b067c1e3801d0d0e1a241ce805f03e6008497a92c303b2033c305933f26260b1409e81f683e7067c00e81f325ea4b0c0e581d904b24e3a0f9c01d0d120a34a38937d033e007414586890d0e0f1c1ce862b0c9217b4102830503e6505c148c43f0bb10a36145801d073a067c31586490bda07cc34483c70d0e0c3402f862f052222d414642918e5a14f2146c555096a2f82010c6490e3e0f1c3448021056e18da0f9c3c70d0e1a2498a80d326160b7c5d3419f81220a2c1619425033e4a3c3a6805f003a18ac04886870d120e7414581f3018605440a9825f28d20b1438c41f38dda19249c583f0833f0244145819f1c8e0a6414682911add067e00e868903e651c49be8091003a0a2c02f86890d0e0b0c315819f07020b5c37343818bc60e7443086ed28224e549c5801702fe0564364949285bb18ac13fc39d0f4907ce00e828b05860e7402f819f0d1222d434486870c5e213439682dc833f0e7400e828b058618ac3d24109a45e48a487e4091803a1a2402f819f0122181c30581f281230a2c02f801d033e0424048863683e70e041d641098516017c00e8687033e20c4029874f266e1a241ce862f0c5607cc22381d303960764069827f02ba096c020877d2586042442a427f8c5618bc1e386870d1209641b5877d258609fc0bf84b511061552223c3c725ea217c16782dd8b8e14f42aa41f3a66e07cc3d5419f81420a2c1619357033e088c1048db5052f054443b419f8516017c0cf829700a605041a742978516017c27e801d0d12017c99b828b15320b0c0cf85c905ba4d5c315862f284a1a1c1ce8447052e20d2223ce4902ba0dac2238305061a14942aa871f0b8d111e3d884470bd9067e0cf87aa87030b3c96142d785ba0a5ca12413d8c521bac0d340918ce20f1c41880530dfe0e04322809125e904ee09d813d095a124c16b8a6c8c8b033c2d285918082020a1c0c3c70b220aea084c27f070217b4322810891071514368853d860a14f243bc15304bd0a5e24f82968133026414343978fce0e5a2eac08f07e113662ea84d90836358a41ace03051a3c723d8c5ed0da207723d4c3ed0cb91e76392871f06f9174ea4083e481230b3c0488a4507c9164616783e488d71c4c38b84e682ff0f0c088817f0ba50b7e3f385c683331c4c1cb40c3818611ac20b86e6803b0a2c00e82c30516017c0cc82df0082387441a801d26ae4cdc3b7871f0f5602e40cf81a3011a01f42c880f30f3a050c13044fd80821eac05c819f09f919ae8ec86d9245d0b7e41a839d0332007402f828b0e3e510c3a688610cd61ea43d882df28491ec603187408cd7066441a94430e9a195402f871f0ede0e7400e86bf284a19ac08847418ede1d04088466b906a066400e805f05161d6c3358b2b05be1bb43d848618dda19243d8d38b0c811d361458e470e991e6e22790948e9b0a641468291179d0a6670282991aed0b7e0cc944305be11ac20c80c381860a3414c90568917122c930927f22d9066600e828b03320b0a3a0c2f50826) (ReplayFast.packedGroup 6 0x2cc1e3864905460a84100826304320acc15888570ea2041c0a9848507bd0566131836d28d104e610482230bba04e41d04107842e05640a9804d05bd02ce083816f01660e2e1318bbf0e1502ce32c80b3054a054c1ce81f107160fec37b87270d6a06d434c81af17c201b442943fb923e0f7e9378264871707c41ce85a1035e074c1c5871b0e42075c471438b82620af4538416f86aa05bc1318bbf071505be08381530f4a0a940b783df17fe3d941fd892287bf45e4491416fa5d2248c9379179067e05bc132438b87161c645a742c1858216041ef47a5820e0a9414587a514e11dde3bb82628f4b0aa4974926f1d0a1e948aa919f2012484490580310be6359a164c39b1561041e53881070dee247439387290d6a4bec38d869902a62204974926f11fe0b5c2b782c91246483a083c91d02a624ac13188a514e24ba493785d9020e13f40fe8c71082a32aa495c1bf25d22462173c2e705c63172494d2e9234e16c48b782b88d4f215c38486a6923b0e7432c891d0d621c6c39088e303ae16c453849258b422202491c923140e29a2491cbad05d224866fc8ae8923b054c153872d07621494956891d123f4ba4538491da4de176248dc1d3039606aa48cc70b24de43321a0c4dd05790c061a0834306021ab40794917a02e10a491c48a9844603aca198a671a65033606688a8922b0194243491395d60e8c61b42f98236220216ac2f905aa162c574891187362b820b7d179285e05bc65742d585aa314a486c67324ee3232485d25b245e109c8124909a456299c8b9490584ca3e3c21e4903890e033428642d585aa111e1cd8ae282631d1409842d58746312c5f382d514c90a6e223829a920330bc61986bd1a0523fe6ab8fae91fb075c42b443d887a360a47dc60706fd235e2548a7e914b315c64e82e914fd1f261ce87578e121cba1c6d1ff14ce4552180c0f3071a0c0220ac4150bee17cc91c43df85820f7c1644581859216042c68b148d1f40c422b90ec8a6700e4823443d914a363221ac74b0ea61d5c2f7428d851a0bfa1e8c2f50bd90996299868f22ee0ca48584231a8f20b5a0cec8152639066e0ce8704832f06840cd843c81ef0e7407b86e10ee6065c3e4865b107e19542ee843505fa1ca4118826507a1233e7d59233222e13cc88147c9878603dc1ce86a58caa1a92314ce4f1d2a487c210923885a70f8c017423d819e20520cbc65b0d0e03dc314862f073a1f2437481a681ef196c11e81f111ae0b4c0898119023609943e4819701ee13741614197847a07c4169811911ae09940a087c90e0a08c41ce865511de065c98693f907a300741e84197847a0b4c46b82650f92065c16147c9878e0b0a169c5a511ae099c46741fd83fa0b4c7dc9088832f044c08c819709ba0fc211ec65b047909060e981df0a3d08f611e824111ae099c1b1424191ae099c9d5867f1d2e2d3c55a8b3f1436029483690651f4241341688240847b235c13387c9050622ac00e823c91ef28ec0528ad091eb29d41b28aaa91e7146c35a4095812a0fc2478c01d1249235e32d88d691df02d445548d784be16cc46b88ef166a22ac364c6c90c0e09fa477c8dd003a284a46bc25f1c0e235c02387f70585235e12f85a5119d0d6e1ad8c6c80d70254035453991ae14e47e948d7882e10947ea4791869e4f9a202c40526050eae29b88d684a34c3c1d59062824347d4837845d23c10306060812104a11016202879091db2e241d58bbd14ba2e8a068c0f90826005c068850d25210e4600e839091d729ec62982d117f922be94888af01a2104a474c417203903068ef80c11ff1239e04b80f2848317c412048e38d6217b246fc34f016d0b2e16588de91c32384190830b1f9923867fb83071fbd237e5838a1a8fef19c43c1436386c62cfc1b28b56847b08f476f470b94362cfc1748b548b9b1c2c8d843d1963a2c641e88b1a86cf1fdc514436386c60d9c62f45b38b9a16cc74948dda5fa499a46dc2b70bd90d4605a835091b3286c2538b5281c3038450d48d782220bd436848d5a3e63ff4126914891a70c9c8e8470ba3ea0c548a443958e164512180c46f06010a3e1ca828f23b122be28084808e9b46f48dc84192389187662f861d18b91a3e1938c088a6714cc8aa44fd981a2f9216bc2d709fa1d3445743df87be2c322bdc68f0af52346390871b05b11d362308fc888df03fc3a643a588de0e9471848cf99da4a7416148cd8e36075c39d488b8e1e0ada30fc61f1115232e2f993af040d232600e824714cd231e657869b051b040c07f828d05f9230e00e824310fd23063b68700917f159427148b9a49a115c84f48afa102116491048ad85f61762453c417221122961888327227d228e2f9942291430aac14a489f873a069a310c4830902505c0e581d9183d187e310861f1901222e30f8b4a90fb1db421a42d9878a0b620c1d20f2136060c88746cf8d9e505a43bc5db0c6921c65e48359178d175e26a85d690c3330454584b11985217e0e681aa902f140424347c3901a0afa30fc61f0c362d323d4c7210f51178605a874e8b6b007440b44cd83f61f0ca2c445388a616d2005c5e1001502b622980ac83271dcc0c940ef80aa03ba14ac29509990d4e0f8835290b70e9c560475d8d0e1d72294c7650a511b6e3b086da8f0750e442d45b1873a1e0a176c01d05d90bae00e82ea846f)) (q (ReplayFast.packedGroup 6 0x234c30e832111c20c1c21291ba8c3b47a430e8315082e46ba469d1ed0b99227e86f91d909ea47ba322c67d113d122624482fe8c531bcc31c453f886a14fa081c69b02050fee20783fa8c3b19147fc4489a94e0bca0b9c173091114660608ff3064218a20aec51902b916165ea8585178d130630f861c834302ec0d08704870708549f941e18706078221ec2271a9a0f1c08842998532368c22d8d98841f4ddc260820e85e710f417948cf803a2df20cdc0bb008e066a1e8c3ed07a1231613686b48d9b1b341d6412d860604b44da434d869a23ba45ac65b0e520a6a456c7210e36196404888ef0d3623f2441c1d70455205e8f891d909da47ba13dc01f04f60a22059d2d501650d3616280908373044c0dc424b8cb21d62110c2210699092646a82492046092c7ec424984aa09248ba468f8d1e43a2358c6b10e361c8447e45398a72380a2d0d41507290be62d082f88f2f1bcc4794755873a1e5a326c64d102d186610186188e8708043aa45eb8e86220a249d08f092501ee2f5807a90db07fc43648a985423532099c1ff02650b1610182c48d4b0f0c35248a7872a2ce49394187857e1df40e99316823f214c0d84117823e045c0144183830e060a440cba51e962f22438cac315a60ba450145858b0a2b4242bc227057635321acc35910e1212e51d8bd705d22eba1d5c7230e3a0eac1bf410385fe0bf4081930e881b1dc42ca840c902f0ad49c545358a6a239c286480d86d646921acc80d06b2129c51e480d947612a45eb46859f1e2ce4097802480df49ec940806f036118f626e880d057906e6104822303710e561ca831d8d0a0c7431e90aa863b0c7418d90b8872b0e54425914d065242a221ac74308691f0e3e18aa9063a0c848aa47c39552234c8a447a583da4f1a3c2d26f10691a1618f8319064243da335c66b24590da63b0868486c30da41b08a568e3311bc17d470ba51e249237dc1df0eb64a42120c1cb048119ce87991590656485a228c5dd08a21bea310c2fd0a9b0f141a183ec85370cfc01583ef0a9a00ac94480110ce618841d8833f028e0a6c0df836d11590a6e0a3802b25120044007833f073a196435f83ef288619cc38f872d07620ed43b682a10c424ba41d694790bda143c2eb86ff0a0a433435382fb06da0a6c09146fd85d22b6219fc02b288619cc15087190c420e7401583730e1614442a786392512051c00781bf0246433449494170dfa143ca3c833f0b620ed42ee85d705351c66015928900221c2c1b586210ce6153c1d88147115919ce38586210a9e0ab613281478ce6051a0c3c18705591c2e1f7802a8dfb394453985d88def0ba45754633842e1e12310d28f0055167e21188a685cf4fcc173458185760afc151891a870b0d0c1c2811089b30334243443d87860bea1eac27507bd0b9e17383d8868b1834a2d402b82b600aa140c59d28c9056649494688057056437f8159005618c42ee82810e5218248b583d5073a1c7c39283b105b20bf40a984d882b30a04150802b0b2624a41a28159037d0d1601582810542164c49481bf00560a0415085931252098c058946928d60d1433242c184c60dca140c2c10056160437f93670ee2346412c839d0c6245ac2ee86090c0e18cc21e8281071a0dfc1be85c90e1e072c40b8bad120a231424a84a118c10a060758281082e10946a5458185821bfc160802b0ce618c430486331c060a041c6832718290a0607582811aa514be48584e3922e108c212902a8583138c160802a89c7138c01585930a92103e5d380cf01a6103a27ec5b126e20f7a271c02b085a2c8c3398153064a43f488884271f7d0b061608592894b24a42c942c18eee06fa015c02b1a3200ac1ce825905821bfc318916b0bba181c538843d8ee20f1c3e1837f0396172220ac239045e3f620c4cf410c41061e0c3818920690e3638d872106f90b061c682c1113a29c21c6c2c10056346412c86ff22d60e3415182bb14e10e3637f8259076a0a9c20a825922d618c4303838d24f60b5c15f88ea871b1c7439183ad14e10b0601582c107861c3c1c68639211e06da1c6c2c1076200ac12c8a7104e64e9c15c42d58d7604a429784c107b50b060158d19073a1964015814705820f141b680b522d618c433288d10bba2412160c147005608b41ce865905160b041528f6505f6129421e84eb0e4e1c6c39088e3071a242430383ad05a90b060a3802b045a0a2c16084eb09c61cb438f87250dfe0df407588a905323662271c1470516248c1c642c1894a1ca43968153058112961b886310bba1ad44824415942e3d02160c5d90a1e4ffc16043df89ba0ae20a3c90d24e212a42528a8281672104153402b805602cc3b8872726f900ae059802b02131dc445a402b94e20b9413180b30ee2153c11683c7073a07d4145821910ae1f242cf85950b020a9c7b29263125215240a384e3069e02dc01588a5119e31c427e83fd082a1ed43c5800118e20f7c072810887bf081c53387b518e21e2c00092b701ca0f7a2c0c771078e0acc102816e83fb31c406f81fc891f0ba463142e790824b1a172c70b05ce2a141728a6887f74ba493489dc87bf490c1959106874329ec64682e918a50e2e53e848f1509041e10082190df902ce53880b3020e24641b786ce82df054c2bd40b3820e02cc32482a104020e2c159815306e6234419f857a820f) (q (ReplayFast.packedGroup 6 0x473411a860100763fdc0188429007900ee0008023239a471c01d8423083a46ec8df8f59066100ee03b9143006e418401d90d51d6a017203bc0012302008c8e68601228608d48e3803d803a228c34840238002460403b8ff700aa450c1198023238e03bc8dd85f9084a00f4072878881df4a3c011407782a2008a01ed1c708b6113c22e91cb23824f3c8304023a28643540118ff702b60c7c8d94023807a13ac03b91c100460fbc8dd40238002460402a9143046643548e3842509a213ec01191cb08ba1594a32906080ef00048c08055228608cc8e380772376109422780238bf2008a03bd453007b00f48e380012302450c75a801d045e01dc8dd85f9132203bc227845d1fee4704830847f1a6e006c23d809307ce0e743e64077807a01dc8e080012302450c11791c726ae4a24830800d08a6119c98840779d6a0e7425c403da286435401d91c7000246048df860300b6007411781a32376510c7fb80e5083e01dc2bd87870ef24a2c23b8d2d238200f48ca41a3882e299a04ec01d01ca10c201ec841013a4fcc42c40018002450c0d191cd048e17cc00e803d237600fc2b687b50ffa471c071842320c223241f4845b089e472c8e093cf0c8e517c26841a99ca62c7c1518928807b0004a218ff701be0fe2000c0011fee10ac0d480011fee068c8e69143048e17cc00e856d10fe1ed420c87fd237e18540a8803c835300047fb9443237606a48e5845b238d06a60008ff71d6a06a483081b7011e023432041b780023fdc020815b107249ca0d4c0011fee510c8dd845d238d00060d191cd0842068c8a191cd003a0ff43da878b048e00020d1c1a91fee068c8309143048a0a7c3e881b72376037c944928f001a435418f91b304b23afc9b4867f05520bb214fc1a320c206a47fb80df228609143c5829f237e015c03a429f836e46ec0d1906103523fdc8a1824503fe3ad48d38467238e114c25c91c0836f068c83081a91fee450c122801d0bf215b43da87fd238e109448741a98c160f320d1c6830b6e00748a18245036e4d5c15281a92376472c43f8a6709f6163486a81a300e506de2db8eb508ea46fc8d3829f04b2394c5cf84411d960af416781b709d21dbc31c429f88ea46fc036860b0826469c2db801d1d6a46cc955946902b219ec167829f25560f9440345b78b6e15ea23ac41b08e91a0e7fb867584b6164603085908b6f3ad42db805d1fed16de94791bb238e450c00e82450ada1ed43c580e5084a000223ad3572375108621491c680a317cc12683fd08420142238c5f3049a108402b888a8863107c637442ba88646ea01ed0d5007a20cc268841928ba46fa1fcd35720c10eb600e86831775026e04d8640868f17bc470433b8ede33b20dac111077a4f5c0da43018eda233443e42f98d361a12037c06f0cb60ed41ce93670cb20b4439387210e36051c146882b05a618c48b5837d0c0e0eb446886ad039a0f0c1118ecd035e3e6474f833514810b4e35784e685a3196c1da9367028e0a3441587c280df196c03782a30cea037415d81be80df0be4168828d0cb60ed406e90b305a611940f8811902a201ba169c2d301d50b461da82d10366196c23242d183aa217a146c3ef26ae1c2a0e2c54f07dd01be1ce806e837b1d4c3ad87a9026106ee01b94611215061e180828c820b00745da40db8ede1c6c32a86870ea2236a05ad2c128624ffa039c33b15a20d1c5638105159202d4565833b15a22b1448a8073030e036c215418786762b4456281051592061c06dc3f901b5061e40588271406041456480c5122e2b4c562891508e211d421887350e7a2b3c56182e3155e061c50181eb101e225c40987f106762b441e786dd07321aa42064105958a280c56384a3016a2b2c19d8ad1122e2b4c5628ac707c61dd42a480731406089c34583ef202211fc561941705a22af2039c073016b280c2a78ac515a212b405a407380e621c206dc549159901ce5658a03158a01cc5578ac30b6e2b3408280db0d962b5206dcacb14060cec5688ac500e62abc56180710eea16dc566810503ea089c36980db157e0f1409791a50f220d9435588372005036e5668ac302520d7c3b285ab140607ac1dd833b01b62b42082c5ab140607ac1dd833b15a20d541b8836b15aa2afc3b2812901b71aac06d81051132213c0e288bb037a057c25e81bb159d16de19d854915a10d1e2a98ad4867716dc48880b5816a0d1a0c3c3550d962b541b28ac2816b245c5698ac3272621bc3f888670fb2280c0f6822711ca0b4455e885b15aa19541b28dc30732246421a80b5159a2afc9f8833b05de08240c34919878e1dbc088821f0e12086498d491794060ba4561485b878e1b2c1aa863f1aea1c3c42d4915892e280a488cad1158e129c50147e79b02118476b427b8c92007c42c941104021f9c13d490d879228621a0c22706820b0a1a1c1110686126a485c037040d222e0188e98812b046408982010052214c04a44078bda222c2034909a8d224541154905991a29ec24e8c8285a70f1c165c2d3059520ae32d802a85a70b4c41543bf877e0eec608460da6a205f21a3c347155d13a69f9867b09d102fe30680be91fb162c2c248f38de62ea243bc6f30d69119631c887708ca423c35f837e91cf154c9374415882a249a470c2f50825235649083a912211ad65d486b491a705c4015461d8a72) (ReplayFast.packedGroup 6 0x116c22790392236443432394650ace03bc2324059803a01640999443220a444c00d910b282e105c051949d10fd01660999443220a17e401f91131bf634dc8858417022e4434227846907d21fd43bc880108ee310486090c50146182c15888c300d2439c02c81550af61bb40794117a226510c8828d372216105c09c8243022d04e600e887f08ba3a1481c4133a8864414889822d04b6430431287af0ef24a2c0998d372216105c02d860308ee34b48868841218904cea21910504b6430431287af25161f0400e822d073a37ec9f98029026640e454c90c5055609c40fd910b221a217430486470ebd04ce014825b27e6510c88290c10c4a1ed43ca825d22261a0486288a90729045e0ad90e681db010469840d1860e0002055d16b11f618c2042c26103ae4b2a036c0290d15019632d8227103200a6032821f00520194343868900da03ec1bf82f306920a5a036c02900ca1c9c0428a2480cb1a1c3448065010a01b416e40858e5a00a203ecfa92022115c80f406d860a08142bd406580520074a3887271b6a03ac1e3862f045a01940ad804d00da3894699842511d501b6075899110fe13ac32d8232809b088c1e183c708ba13847128d531e820154026406581d636d4032806d08ba20d2036c3c50cb603b2032cdc91c160cac770404d914239ca014c65b0c5609fc032839d0c561c24014800f2512005c04283f90c5e1a1c344822d009a4c44036807d044603ac7238e251e6a39cc01f801d04dd01f61ce86e7061a155447f81b905ad01b63438029001e4a241ce862b0e12019434485e305b20fe4317806d0dce064c10281810aaa17ac08d81530e1a1732036c3c70721013600f8017001e0e7440284d90e820f1c0264065873a18ac3848029001e4a2400f801707f21a1c21f880509b21d04075801d05322f1c51984ad176900a61fc862b0d0e1a241ce865b00521c2403282dd0bc60ff4036844b00fa10fc21892910abe10d4120407d869a0074039858511fa4b5a036c6890c560b742f1806507fa1a1c1ce845129420e3426a80ab03a6075424384b908550196315827f0d120fe431783ef0aaa00a432d80bb073a18ac38486870bc61b1c2e38919009b03ac14c839080530fe4317862b0d0e0e74014855507de01341fc862f005207c42aa862b0d0e1a241ce8153052e205408c838500da085c032813902661e5c0ca88a68053046c0f8839d0c56196c384802901a201f40c0862f0d0e045c1ce85eb101a020403f87051161045e29d8145101a067a068c39d0c5617b41fc93570a2e034409e81d3039606b2068d28900221a1c34488350bb2153417940298cb61a1c34485e3023603449ab92890392003401440ab8a1202ac1c68573079a074c21a84870f020a5a014c62b07f218bc3438689005202ec9ab80a1073a17b40bf81b9022e36d20bfd357073a155440a804d80fa1b9a014c39d0052013440a81b2809b00a41ce862b07f218bc343804d0aaa07c440a81ad03aa1b9a026c029073a18ac2f6859b009a12d426984410a7d034603e853c809b00a41ce81170c5617b41fc86870d12104c9ae81d303aa121c1828205052100a61ce862b0bda108414280d10a12135c282802901020132068c39d0c5617b42238413102205fc34a869f07f218ac34383b728620344240829082ff1a243158687073a05fa223c39d0c5617b43438689096a14fc1e68441882210c6343866508961bea215c7290a4905fe0bf83b6884318ac344828507fb0e744718756850b0e7431583f90c5e1a1c34486170aaa12d40bf801d00e61b9c010828507de08cc47643f98d124df20dcd357037214f21e6c0ab0d5a4b421c2d2ab058a3d8a1a6c34d0dfe3dbc3438689073a064c1c2434d87f23dbc1e6868907da1a1c1ce834d073a182c47743f9a3e2007434386890cb6201c3798384879b47c400e86e90d92196c4034385a4b2143c1e68f6f22e60c541908327238647c490780fb1f1e0e1417f43cd9ede0c14102925923860c548b9438d8bba4b4416385d6859f01b430a84130a6e1044a3581ff0de20fb42f686970d36171c33d84de8373046c05d40b9846e0b3c02380b880bb08dc023805d04ce06e403b4389846e0172198caef0dfa2822181c303183226d2167c08d0ba906960d285151eca514211bc2b5044608241e38297037d0836106814f046d0ad6111820902a24a3c0a980f6843f054c1118209289106ae9b385d2834317b40cbc21d11dd002600494088327036c1c640958eea4d52004c16b07860e740048153022604641f884dd019a42443b693bf0d4a025403286e1091100260cb81f1059e00240d0816b076616749df81ab0ca6064a0d0c54b02d60f0c0f8876d0e1e147a0cbc1f102d60e220c9c4810c9a120a004c2cf032605ac1e181f1032e190400483b3035e06ac7948593043d065e16783b303b205ac1e181f1035e06ac0d081970082169438793bf056a18fa167c1f117324efc44e8a98832701bc1e186e9073a089c1f2819308d633b210fc2270b7642dc374821e830f08140c340e18852038214fd3cd112908d648983a9088d08ce1e380eb119e0f8c1c841978772065c05d41b78f02505c48440d181a2240c7d741a385421602077c689073a060415b86bf0c6d01de0a6814111bd00ee5e18c0e806309146c940238c724cfc07b4001a28600048c091c70046))))) (q (q (q (ReplayFast.packedGroup 6 0x49601780eb1f6e510c874839d0cb61954113812521e60dfc0ae86070052124a0aec65b044e2062092c46108aa40c407690ec818f00bc0758fb7288643a400e80410cea031c85d90c3045e189415587af0f824a2c0fd827121da43ac742847b027103ae075935720620fbc28890f308be43ba075c0eb21d2007487784251e9d03ae87480eb054643bc212844f21da3a1497481a881d743a4818845d21dd035e13984fc81432084446405b84e60e3c0e9829e809b01fc0408148806b09cc153402f806a01341118209005e1b8c02d402f805e016e02683c501ad00be017804d28860f0c1e283c706e24a3c28b81a900522ea431882fd0c122c5a026c02f03b6073401a815d288600ba01ac3ef005f028402d8035009a00bc30b822304120f0c1e38261058606fc32b88250511016e0ad802f0446185c10483c5058200bc11186170412098c07583c702490136017861701d6088c10483c5078e013402d826306e604962a882ca80b7056c026c05b005e088c11d86170412098401a8e651b02382c00d82ab0099016e01782230476185c0758209078e0d541428261006a006c0df81a908320a444478e18809b0a5402d8ec4806b00bc30b822304120f1c13380f7037d00be09280a1006a00bc02680eb07860f1c1538f4109c10496050812503f235ec6b741258142013401780eb1b0a117477a4035809a00d40928f02806b00d4092c3c7053100d61e1875b044608243dd804d039a07541e38e7d003a0aac5ba8b7306ee0e7c757807325720492017c04d03be00bc73e80a11b520f1c1e18f411ebe3c0c00e8035041a38dc79281bb02f608d201ac04d03be00bc1e383c31cfa3d047af80a11b52022478180eb044637d401a87950f6a189471b40a181420a120efc1df04d6013411183c71b6a007405082a716f1077e1e382b50605013614b804d005f0f1c18182230412077c014802e809b08dc026829685330b0c05ac0291a9901366da80a101d6088c1e283c7009a02d414c8a41066a1cb43f3429981d6088c104875b03be03dc014801b104a13842439478809b03ac22e82230412056c20a804c816b36d4075846109c202d43968ea8816b1d6c3a483c505e6007c286872d01690a5e14b92b91d5e38dc0a983071db50a5e71b8df5052e3e54a3b83131d5d0a5e71b832b1be90a4633f82230c0203ac2f883c50c461b4c59a4285846e36d2140c69915e509be3cc83bc849f033424142418a62140c45f801f086d00be017929d024502be50d849116a100b601680ae84730d5c178832c84670e74119829b00561bd49ab92890326003c69d4233873a08cc9ab928f07de4a240078d3b072a1acc0c942338cb2045c11982a3035209d44368a9709b508ce15381a90466177430585b0846719641ce86310e761db43e481a50729083e0e9820e833708dc0cd41ff83fe1ac210fc1ef0f4904de0ff8136843b14044574107878e041a03dc71100f5083e3bd927a84170e7431e411f873a047a0f9c5e30c41014e11b8052837312a42488c94835323c432d8a7082ff0d5c52c4165873a07c408f41598cde10fa0aad17f04d1051693a85ed043a0bfa09ec1470f8504ce32482010cb600a43438e47092603bc305870f0efa07ca08bcc530cb632341748a7a81c7190c33e40e18ed21fcc656408398b612c462e403ba1d2108c87a400b890a00ec6a6867709021824005803b890a020c32d86770902102c24280e10aa629c45278c0f0c2218541fb820b0a9e290401d80e726ee1aac42888470fba22444a286db0a5222f461f40e18cee1204205848501c21854308820b07ee29c45278a51181e290401d80e318f604a49bb82d510a2211c30d87dd0fe2218c422942b06221fcc53b40e3949e29446078a410076083a070c6770902182430a837104c1020e32d81be80b34fcc30a94168063444c018805901c200ac8739105217200fc2fc801d0106081c3da87fd022e243c81c82a50639038601880e119d9020e85c8245048e020a070c22d222642e400e8059220a045c43f8059220a1174227845b2072443488d82810175016601883ef222601462a78146806300c411680591f8e08e4129824f21824474873860b07ad00c602c8fc7003a03840188a1301ca444a018c051006240e2070c05120720384018d357220a00c488940e18052447400e80591f8e444c2148f4e80a3016407180510052098a028c0e300b23f1c06f8051143604cc15090f701c2243488e90e70d121a1c37f911317be107c8854133a1824314961884281c7038c028839d1bf642e4070911d0c161a24343933f1046081437f8001060e439a070c0591f8e038488940e380b23f1c014911d217217cc65584292225014685c80591f8e038c88e867f003a037c2ae805114261ecc88582690f9e0bb4154877681c700a4889801d01c6284a02cc0592216510c09e405980362cac1ce8dfb00b21854099405980b23d6209ed0b9220a016488e867f007e17cc00e8247053a4eb47d9413981260e7402083e70e2a0f4a099c6e70f0100c608b8031207211740718a7a8063195c1458117073a0a8c85c85f902663f1c0728030826700fc08b805900824474123803d10fe17ec2ff8601089e17b488590c1221a06a40ac809304ae123208bc4250846020e7e38059223901a60b2808280b342e4a219105222637ec099805908ba) (ReplayFast.packedGroup 6 0x36e01780da81df00bc07742ab805e1d7a14fc02f080d0a760178342852f00bc4704187805e061a148c02f0c890a2601783d0850b00bc3c9424b805e092a13ac02f0a69099e01783aa847700bc1e9413b805e04ea11bc02f0dcd08d60178664845f00bc2f74223805e147a108c02f07e108360178640840b00bc3a0414b805e052a0fec02f0e8d07e6017875883c300bc17a41df805e12e20eec02f0935076e01783ec83ab00bc1bf41c5805e0df20e1c02f0619070601782b6836f00bc10241a7805e069a0c2c02f030904460178110830300bc15984be82af0c840184123805e1ea2080c02f0d8a0dbc08088c10f5200bc1b786c5020223041ce81dd0ca22342080c02f073a1b84362860b020218bc0ee8492820333b492f8d4c81e706fc15184a505c9027e260861f167d00ee01783e4804f027c013803a803f003c00f81cc804f196c0134049801e03ca013c049004e0a3401540498cb6012408040e9805e18fa024c18101d20ec43518559006a19c405b8027009200aa074c0e9186e2994174865b189503a607481d514b6196c0db40e98666076c09180e906ae0d6a091c1e503ce29aa074c2f1074605840c082a9003a07840748a6b152a1aec4228dc3286e2f6c0e087ef0fd6082439c8707105e1f7c9f98a8f06f22a2413584cd08e64b0c15d926f05ce110a074c1610746078417881810552007407487ef0fd60f7441787df03820de49fd837b04d6133439b873925d20cdc10492c305760ae417381d302460ba40ab412399a232ec80d926f08e503a61788161074607849f881df0386049c07487e5105e07e409184ef1b86335c2a48ccc8247048c1168181055231b4632943704124fcc63081fd0e7e1d8c0e241fd8cc2199c17587bd042107e617893f10e621cdc38383cf066e31b4633865b030208249f98c61024608b41548c6b109a131421787bf0ae2110c63440e985e24fc41d1816103020de49fd837b04d61cc439b83cf066e31b46338c6504124b0c15d82b905ce31ac0e98545203603a46958c6883c30bc40c082a9003a1f6c3eb87d5105e1f843f5837927f60dec13584cd0e624ba41e78c6114d6213432d8c6a83bf211419c8c6d0e662c920edc02706e2048a0eac12306d6009a0dbcc1305d2309a0abc84d18c104ae10a93e104ea1d3a080cb030dee2832013c027013f048c0148aa70301013601781f10c4d009e013814d02820544026803b024606041ce83a104d2097c9478217042a08648d38353013e20449b988770c3a4fe459c82730e261a7c153872503c1027e017839d001e007c065834f0932027c94381cd27f21d4c30286a681e7007c1ea404d804e05440178027030200ec9748275073a048c9f98217102a4dcc1c18811043209dc069867b1f8a01340a39417090a06dc1f8854b07821c3426188dd102e2a2a026d3f304320e0c33d8549036d009e013854f01e601345358c69074215140c08c65081e1eb4a0b8c60809b03cc01d818105d201341d4839b141a2274532404d804e153c07982e9152215440268a9481e7009c2a7803b030231ac07983a907362c0c44e8c4a81e73354635855119b201360a38bca804f00ec0918181004e4cc4078826904be01bc10a804d020231ac6618c4b184e03cc581410181d204046098c3715d60bc408790a7218e0c841ad86f3006104061748a65141a296c079c2f1021e0d5c86340e9891e2a2a026c02f0b4a4ab417e869b0e320bec0fa80111eca4a340268cc115f621846319015184101360fe823f14d60d5c52d40278076048c0c08081074204040ea81d7009a007c01381d301e206ec1ce82150eaa1782026c081039a1d4c6a28173195e20d2013c02f0302048c1f9810103aa03a41d081d7073a04ac0ab846f01e60134013889b0e9a0c245db41d7895e1254544402790ee096c99d802703750756091808100fe00ec0c0839d25d209d413b871502ae00bc069867b073a03cc16f9290820300bc09183f3010200ec0c08c6b1986075465d92e90cf60e0c069827504e621546138c4b06ae0bc40eb81570201075e017823f02ae19044638167218e043c58141d5998631ac549812307420fcc0c0849703aa497c10a852319b20d9444f41d59986309c1ab82cd113e476486f92c109f646c48f8830f0e5647420e6c6330f0507162a48c68837720d470081728247048c32d85b483030c0c32d839082f71c6c39081d682bb00bc382412d90122efa082c699070d03ae01786ef0dca18b41f6873a818f03ec290408982e200c2016c02d21dd00ee00e8880805b00b4874812d007603aa016d47121de00bc0829357206205ec87a94431f6e0574063801d073a10fc23381c521da002c044802d0f1e200421d84390c7623e42f6869d0d42060431a822d037507160179357288640c47db80df018e0e7425c8a7b083e43aa0ddc453215505ee08294431f6e05ec21490ee82f74d5c8188fb701be031c53d415d838a0412096c0c7003a29ec62982e310fe42aa082c12d0cb604b408290ef007743a4212803b082e3edc014801b21d504160638104825b43bc075d0e9018e04b409183a1084a00ec20b8fb704b643ac9f98d36818f03ac7db944321d2031c879845b21dd031e0758fb72886031c41581258e4e0e52063c12501d63edca2180c721de43d401d83ac818f04940758fb728864b3c85580c70d1d)) (q (ReplayFast.packedGroup 6 0x2560458093067e089a049c065010d023e014866881170dc4043c2d1010e022c1ce82c3019608f2045c2d10116023667692f50585022e043808b02d60842045c64905a2021c04c821080cf0ecc0334087810e0ecc168839d19da0b0c113833b0e3e0a1411a877d0d82184c306408783e20b4467682c3044e0cec1ca857b030e06dc48d81e304fe00cc38e86cd06e5019e324806b050d00ce1ce80330d5e00be38d802e80b30ee4441403380a600cc11390b680a71a1c01d839d109100ce3b9839d0cae0a9435f80330e0204ec93940338dfe4d5c3b990b705c24d5433680330352056c2c98e490822019c11d8bfe80670b8474290b7004e0a949ab82790aa60564019805324b20c9c8b9405388aa49341939170806748bc1939160800f00a431840058de618c401480868007081400281fb0006001c9ab8f0e800f00140018033000e054c6ed4007800a000c70d8007064a1ca47764033800a000c00380330e4e3d0a019c00500063b1c70d8033063e376a019c0050006001c01985071d8e03f400280031c3607ec18c86d71dd900ce00280031e8e023c2138e1b049a07ec79e8033011613b46ed8a67008e0a2c6984003811e01c40fd80030126158c2e582490ad604342f2842700b202342a3808b09da179c5338319028205341458053065d02360038281011901662e5808f021a17942b180930ad6000c00385bf0a2601642a38531050213940b940598116179c18380588067093421380330b5216ac04a84ed10f61fd43ff883b0f1a3e1426440959da63d5c22a88c28127070c04780070ac6172c0a985e70116151c283853109ca0c4c2c3408f811e056c2ef408f8ad6023c69a81fb000e0c7c18383191a5e34f41498d42811f158c0a8808d863e179a045c4f5280e21ea031c063073a2082031c1930e36061200ac08d011e0832002c0050a8e04342f280150832018c2e54015802a177c0fd8041000e00142a38507021a17941fb85ab0b4e009c0458c970a92326a045c0070d3207ec39385bf073a115427d85570bce024ca3c80fd0a021362031c0070a0e37aa00ac007000a151c28380151bd6172a00ac10d0bca026c3bc88790836001c00285470a0e1a642ff9441000e0954082856a800b07ec9ab8005000e00546ea851b00c5005600a800527ba20f440185ad040a3c9c7848d4702b63b0418f8e14802b00142758063002a001c2788f210e563ba40458e910d36001c18d8daf1d81022e002800709d6018c00a84f11e421cac1878ee880c7001425e83f703f6069403181531d820c1c70a406383f6011c00385a90b56169c74892831f32045472e943126ce33e200ac1fb07ea3752002c00509da13d427584bd00c603d441e88030029018e1fb808b00c637c2045c1fb000e16b42d485ab008e06947558203250603ec7cc82371cba50c40668cde80b307ec0038587018e16fa002c0050fea1de441d93dd0029001600385a90b5601649ee84c9098e00142e7868d07d6106420d808b1a5e1e5c6b0408b82a208146fb4059907a200c0458015812a005400380591a4e21d40a88dbc80b3026c1028d6108320162045c83d1006026c04582b1040a3582158c08b040a056c71c831f1db909069b392a0846f0be408a41fb80c6070c1f081fb004d081600381930de6001a0e1c00702e2179202cc40100b2358207ac69301ea133a0d5c6f3032504360b8800681171064045810c80c71c9c00340598b5a16ac9cd40158b5a16ac2044007800e179400a82dd00b2158200ac0150aad00e677194810565001e00a8059251e001c6f08d6b004e1164a388df0800f14ac02c801507de13ac2d485a728e212ec1958e211c6611640034015846e016429585ab0b4e191c2b080150bca4b3ca21857d07de4a243b785df00ca158c006800f002603bc28694790b961664337824d040a08bc82e8b66802b191c0d585cb05c616fc38e8723073a005427982e70a8e09b42b281c30cde111200ac0390c8e005427b82410ff621ec2ef885d00c60ac2173c4ff09e6179c285854684831dfc2a182408357191c17185bf0e3a06ac32e42e38b52169c2f4846109f2163a11bc52b046e4a3c2f3832b0ac508de295882b046e15aa120c2410a8d08de190856284031ba437c81da83f715842df84610bc906ae01480ee814717dc121890a802b106400a808ba55e100202cc237011601640518e8525d23532051c01d017616a42d381aa812b1064200408b80b214ac2b4801d26ae17942fa82010eea08dc11380950d16155c0458563103e00fc3e387b703f6189410382a90b7a091405185de846f08dc295420180b214ac1008237854a158c193832e840300742d685a7179a4ba497c4095a8ca165c05d4059803a0a8c2d3805910964d9c9cf405985462a64113801d040216b42d585a7012a2f345e98059046d025654c813301290b7622b8026813716b42d580570836100a04bc0970135048e09188c0813b015c04e42d9854a0e52026c39d010201fc02642d58ff201b2165c0e70cb6233a0c9c39d03250b0611382bd1a990ade18b82b700620c4c00042b7862a1b5215ac07303ce0794517400b8016516c2af426f9d12516c2ed800b098611ec106402f805e09ba09cc02f02710ace01785b8832700bc0c940ab805e02aa03bc02f00ed026e017809a80d700bc03541b5805e06d2158c02f068d) (ReplayFast.packedGroup 6 0x520200bc7230e3a005c028947111361c7439181e1050633cc1ce80450cb2516c117867b28ba1c9c32d854502a208fc07340458e461c74a38889b05060784679804504da3b8c1ce94810cba075432380c30439011640d8017808a152c393839d00d20284343826d00de15441f7807101f2511423c800d002e02dc046c4db004d01c603486870aa201c42a9814680e30fbc39687271e5e05441ca40698e3a00ea022c727118215441f7889b103a0a0a01ec15b010e006c9f9803d00d20aec022804304e60a840d180710aa2154c32d82e5031a49bc2c18025096e1bcc4164071810e0aec15081a304e6196c31c812d05ca18e401284b6807b510c043908f0cf21d541ce83ff0ce20b94847812d0ea622ac32f93f300e22934056803d166e12bc174861b06d22d0c44487e910d62d1c2a48b4903da0232056c67105ca423c00d889a80c723cc031409d803a1e6a033c067182901460e08006805b00b402880290137196c043402d8a221414016809b00a21b7c2b7857303a64b84163409b805a153c028843f251215d42af402da6ae51c4944800d002600b41f7928f02e21c9438f8297029614dc2a08235051219bc1368147116a20d2016d28f02e202b404d809d02e24a3c056809b005a0cac83d802708be099204dc0b301360e0401340b3a096009c22f917681370ca4816802708be026a056c0ad22b242d4194917c815b19cc04ec325064e00c204dd0b10652455204cc32101a100f61b383610079001e0038636812b505c0c4408988d600ea01eca2914f20d7452f400ba1be002c817803d26ae4362005c08900163ed2044d0a9007a436404a85f701110256122809521ca0e7401e90d9013a02b486d81df21b9025630b809a807b002c7da83e1215200f4817845d013100f6854800b1f6a0f8404c845b21c64cdc092400b804e002ca2190d921be1174227902f01da4372005c03d2886002c86c822d211e025486f8027035211740348041205d002e86f828b28864364059800b04b6009c22781a921ba02be0248a9680170a2c86f944301662d3c46c800b015d0256a21801d012a08b486f80b3a1b202cc20b844f08b6117486d90dd21c640bc3048e7902710256a2190d90036436c20b90de807b196c87280950bf6031c86d803d2151031e04a861504c2006a04ac0c721b6516c2a48094818f439485485ff007b091ca2190d9083200fc01e90de81730e742ed819681674364211841721ca436c3048c07000a42a411f89908137439486f842901ca094c03882691435026600e90d9048a21fc21290de812b051c86f40938ab6009a043c08719da0b0c0498aa6810f33b41ce8227010e42da049c133267e170c2d8408d895640a2033c067084a23a2017c83f0caa1774017887c810f212401d400b8aa618e42a481f5272e4d8c412800b0c9e03ba042c1eb17b9019e917921f083e405a02ec31f02ad016600a8b96809b1bf45024025804a2acc1d18b3a804b0ea41644009809a017403387270e5207c402c8009004a011c09f815c804b4cac0f180250f3e0232004c05903e2019c3948727009a0174004811b277a4cac0f1932d004a01043cf83408013019c04280092121021602c80670e521c9c026805d0f3e02140f1808c810b016402e80b880b307c403387290e4e013402e927b03624c340b4817d01190136026839d00ce1c9c390871b0e5206cc02c8753023606d202cc0670e521c9c0d9871b0e420e7402c86af013601b202cc0670e361c8408881db0e521c9c1ce85ed1042183c049404d812a019c394871b0e421c9c02e839d00b21abc080837101d6013404281130232082a02cc0670e521c9c02e805906d604bc0cd804c80b3019c394872700ba01640268087005201b2026d32d2656078c02640878236231202cc09500ce1ca438d87210e4e01741ce809900b2021c04dc0db0389016638d872100b102669df80670e521c9c02e839d0132085c04d81e325ea06f415e409b827e0d4a04cc7b916e207641a981e2812b019c39487210e4e01741ce8a990f3e1924848869b0e860a7c10c8093810e0982001c0030f4d022e001887280db054c036405d873a022c0378093055e09a4130806110a607c41da80670e4e047c02e81ae8127022c037828d076a019c1ce80270e4e1c8438d865b0cb222b40df889d0d9e02cc16b879f01e6083c0e782b881170a34415408784c6050c0a781e3009a098a033c2d10126019c6a6406d82a209a2033c067010e01b404a808b018e026408981190fee085c04d8164818f025404580870ce2019c41880291a0209a204ac1f100da019c04383b500de0abc09881cd02ce4eea045c08b0129026e0ca811302321374108408b83e201b41ce816b277e0ecc13e808b035e305c40a4095a916089c04a409983e206b40e481d3009a4cc204ac1f100da019c043839d0efa0af410b81d303b2032c1a9819d035a02040ae408b8e1e132a036c08701161dbc338806c8117022c242872d00ce4d9c93787c28117167428e92e90c95019e0a9809501161cb40e48093076a07c40d6806703a60b02045c15326ce0ab404a815303661c8c04582d5010d0256049808b02a60cfc04c80950e4a078c99582c1004a1e7a04cc09302a64d9c39682ac812b022c049833f02a602540f1872f0e1e1e7c16040958126054c9b383b30e3e025414e81470bb1))) (q (q (ReplayFast.packedGroup 6 0x10412d839d00de4fcc024875509ce00242a8808100fe01ec2d1406f873a006c12d80410c5a0174037862d073a1cb412580810a960a9c1a2875d049e09ec04a406f8c8e02bc26186bf03f20a4423e820c80bb006c031814704ba009ca21828f02a2017a020c1470036096c013944301560b5c96780af00de0104030916b046a05440c1404d80ee01e45b4804d00261ae402e8b65144e07943558b4b07520d945ee404d809a01745b2855316da162451381e51696463400e83a910ca2c9c3d081bf25ee057c078404d80ba2d942a98b6d0b122cf4087804d169501e62a4805d16ca2db42c4854b00263ddc5a5405d96c201e402e8b4a80f3153c5b68a7300122aec8578b4a80ef002455d405d86ca1544009404d831e4b648c6404180820cc200ac0150b26122c02e82571136164c18f81510099017600a807704c1005600a8086809b2edc2cf8bb721f210748814041809a283a00ac02700ee226c24580150b260544020809705ae1c9c02e40418b2601dc00d826102a2122c44d805d0b26006c00a839d0e4e0b5c323844903fe1c6c3908301282e02c40da40158b26010400a80b70712056c9b3889b00f2128c0a3849f006623d203cc48b063e2eda03bc15b0b250186303800680a3021c03b836b1a9a021c03b8215044e0afc0ec834b00c22f5c5d88a3d27c61d2c35b93e127d201e45ec836526ce014480680850d5200fa03cc061147101de043807706e20234387806117ae2ec49b3805100f102365ec806117ae4d9c0398bb103ce01dc1aa8b93074a2e846e187ed0fd60bc43ec87df105215dc104826b10ad01e6113806117ae1dc408886b726ce01cc0f3807706aa02345ec854f01222f4203bcb9300c22f5c5d8807706be44f203bc06117ae2ec403b807303ce153c2a4855317a22f64480877100f202463558bdc80f335340438399074a1c3c21e803f0d2a067c368821904c101de030936717ad01865d8806106ca0d5c5ec8101172501860308009293601ca030cd5b0012014201fc0170e5d00c62e6803f1c75000615b8001064200c2028c3a9074e01ca025c01d0145011e25181b8808704dc112403b808e01da00dc01b010d00c61858323214d0006018800106120ada00dd4430086054401d801b0cb606fc172803d10d20174245404382a2056c01d82d9288605440ad800b0076009c3ce832b024100ee017803b007a06fa01dc71b00c21c840fe839d2886021c41588ac805f019404d4025806a28fc0548a108027293400e865b1651004616f820c801f462c1099218801b05fc534400582a602b40028043001a00ec02582e5037e003c2c98283085a24a419082731f3214ba007c00d007601e47c7827301ba16c2002c043008e0034012804b2556004417281bf081e003c2c9861d04420012008c025268e0094955804b008603dc3c08047001a00442e0859314360d8c46e40118096010c0068022801f18e41728a4d0b8203047f9852d060e0d9404f8a1901be3fd2006c00d0086097c134860b00520804318400d8076011c006800f0022004c012804304be09a430580290c6202e4153804b09ce02cc048932304d2097c30580290c6208540d480510e5a009c14782d7017e00ba048c02500260242059c2150026004400681450166066205cc2150542192469f846b028a0e4c059c1d103ed00960a98024814f33d41748c72804b029c01280ad8cb600ea012c04b007600ac021800d05ca0094114817b0159009617281bf0096010c01289290576423c2c94025837e010c025803b005616cc172811904e60a8401285a1016642cc59140b38c5202f2056d313173e1462053c00d008609a412f860b045600ec02580470026003c044809d054e092c39683d9014d027613b81068113182c003403b823a00ea028c6c5034d00ee0a980510086021c134825f0c1600a41138a37000a00ec043804304d200a42dd825f1a9a0854305801d009600345188549100e104c37540518086021c134825f0c16022400280508113021c0218269005228dc12f80890d5628c2044c22700771dac01d40518086021c12f82690052353410a8051010e00a46a682270086012c009800f0b760274044892900cd02760438029013a28dc30b801d14621aec08c933900e5029e16b8026807f02642e64037814e00fc01b9080814f14cc8b040a1920a075c65d8497152501c6043807106e228c2028c01d00a228b2038c08706d60074038809d06aa002403982b50b760d642e2886710de224c3f88b25170e2ec430d83da813b0074425408d844e03a2044c089280200ea038c7650ec22ec2028cb8705d22e4a022c5ff119500d605280a700e500be29c832100cd008605c802f000e0984004872d0e461c9c0108035058a49ca01ac0b9000e09a40408261043644d41ce87530c865204071937503420bdc24680cd041a00540ba8179054d008605c839d0cb6089c010402f8e5a1c9c36585530279005e3968051002e045c022802f0e4e0b940d48009045a0abc944807123a2023401a88d4811b0694166809c80e3051c206854907f606e41c54069950e32c41748c5e80a30024a388069005e01c40a3805080e301c405d808c80e31cb4393840d002e191c96984c324d20942034c01700121012028c0bb20d100be32d8045073a00bc40d40458e461c740e08007002e1cb401d86870466) (ReplayFast.packedGroup 6 0x25142bb80190f7e09ac49491ae80af01a41b285bb007e06a2023c06906ca16ec0d48055008e00fe01480f107621c3c0e381d300b64e74463803e808f01a402a8a59008e0d945f781a914c60e6c1788009005201fc0058b2502c2043c1ee803d114a04a42a78a8124de04d48d8405585ca06a4021c2150086097c0209134808f042c2e8805500ae0ba43818a5900b201a435d82e917de16ec0d483bb164a1fb43f587d30116011c3308a6327be29f202bcbef00d2001408585bb0352174402a82e914b2015c17780fb27f2137413980c9057201fc1048b25287620a202bca590ba2015c02cc0091415015e5f785bb03522c943f687d3008e018c53140478752079c023823880ab1744034810b0b7606a45428c1d03d6015c02a80451b8600ec3f682f10fa60cb4004804700fd015e54280050b7606a400c80fb27f22bd426e8b10809b001454285bb05ca06a402680fb09ba07343a9805727f2011458883a900fd015e1b6812a809b0b940d4804d042a0dd2026ca85035216ec02a804500763074178804d02c2014a02ac3990736016c622404d809a014e0048af4809b2a14022803b183a0d5c08581eb0a96328c4a2846d0fb603640c5404785e205841d4835705ca08b40d482a900d22fbc35d8dc30f961fb43f583dd0fb21f7c0938337052a15da00cc2ef05d2290c60e8bef00d206a41ce92c107522c9402287ed00760bf417d87d902c225142ee85e3003203fc01e8ca3082214fa022c5bb05d206a40228ca902ee03c2022c5bb035201141d8805a808b011c03f816305d20b942dd81a904e601142bf8c1d27be325406281eb05de0d5c025c46d0a96328a023c2e9035216ec9ef8c95075e03243e285590e2e11346548027008e4d12022c069035216ec13982e506ca00a49f086a30e1e0ec43a28063020600fa021c36b05c9000e3ec8002807b4fcc974820904d61f8c414400186e2000201dcc3505d23112000c00100ca16ec0d4839d04be09a410a82d3072a0ec447381ba800301942dd81a9073a00ec1b880010d460ec433c873b072900061ce8041226a098410c83ff000100ee01e825d007500f6032803d0082098201ec065001201fc0d4839d042a08642e8800b021e2294471854f0f0900063b6873b000100ee014802700ca16ec0d4839d007a09a402194430075010e134800900b100f62e88215025e1d541a8403b802e0a3a016c171005900de94780228067001430c4023806645840078321004500ce01491d8801f01ac32d800f00d600cc01491d912520a848ff831922c100ce01481bf04c2458401b803b0066303a01dc0290e5219aa01bc02922c2476418c91fe806700a48ec800f06420b3c917400f806e003c0358029006600ec32b8043003603da01dc037001e06fa01bc033005201748ec922f06424582019c00f00c1008e0d5922e801f486400e9161001e48b423890110052476418f815121f9003e007822d22c20aa490c801d010a008c8ec825904ba462c80880550965008e8b0808d001f003c01185910079008e8b08029001e4864035801d202211c4916908f0546008c15d803301b9004e004803a801f00a48409161055247641218045006e004c02680150c72185c33f81ab245e012c2fb87af08664a2c1e483cb14ba0224007404d806e45848ec82432102013403b9010809b006c01bc04522c2476401b90812432013400a91350ba1013612182a9003a014a022d16123b2090c01b90810552486400e86d3008a0134029c085040e1ebc3da928b0f1609c48c5825b2022015c06f8074809b4864a0b801d22c200dc8ec82430da60114036801d22c200dc8ec82430da6011490c80530a9601343d882e90b5d01b68ec9161006e4204036805305c901b612182a9003a021410387af251609c48c5825b042a01b480840858bee0212036c0df0019011690c922d002a0112035c09100d601b404340918052476487e831f22c101ae0358298811b0c84042c05d245d01ae035808704b6085c12c91d922c2089c04282bd01961694002861903560262042c06b010e085412c91d922c200744038181064248ba035c227010a0afc0e581d9019e00a48b091d9063e43f4002806b060e46e2042c087016a021c014826080ff2bd450582e915d100b61f7802d251e00a441a406b81f6186403583de80f7317424e8a6880f3029c54e400183ba0002038c18d00df31d4037807100f2152c6754079859601e467a852700de01c454f925f185632742078907282e337203cc06f0aa601c2037c07f19ee01e43f7886b00de01fc67b80790fde1e8c0048b0f153e0ea444385790b2a01ea03fc009161e0ea454f8c9d0aa622dc67a407b99e2064401340798eca00245928b0e80df33d454f806f272501c61b28cf680df129c013402b84324fca014c02b0cb601bc015802906e2206a015c02b07de01ec28b802b80f200ac038407b80f20a6c0384047808e028203cc0790ee2522c03d87270b92072c160407b80f2522c1608079291604243b88ee30cba074c2fe81f302dd01e6037829b00ba01bc01583ef2886098c0ff829a80ef037c50d406f80de026c469808680df026c14d808680c70ec444a4061802a06a202ec02900c5010600d81510082018c12e855300c245ac11a83948083051c02080090f560e2403182648083006c12d80412916215a020c05d0036)) (q (ReplayFast.packedGroup 5 0xa40048005000e09b40a3808f0176009c00e822700020044028807311ee009401a858b03d2186c7ed888524ae198c51a802104ce505c5154007805200140038261000600bc09186c30f020032003c003005e0062002c08700070004002802f0052051c016802700460f8c00380e70006098416d8014800700bc0028003005201040aa4007805a0014001802f0016001c8b580ab0c1600ac15d801f054608c2005c02d000a00a41308015234e085c49480d3090a19240058268800b000c01780290c72006c0008005149a051c0168027002a0924141800f081e0d941f18b6e800700a432c8003006200f41304031805e009c0008147005a008c1f180030cb2002430b862d0076197c2a8802f00de01e410f8f82800b00bc0df4003805e06fc01480310a96000c207800480630024017803f27e6021c02481ab0aa2154c937883500624a84019403f805e0372005c39d001500f61ce830080770e74155403980e2009c25088d68033118c01c40118052411c83480110642427a008d069208e0c643949076801b00b4002400b81020042002c0150001000e2a883ee800300bc0008069001a01546088a690b7606a42e8800318b6020c06a886710ca002401f87d90f4201fc61a894502da31642a288a48007003400081a90b7601542e88a6900d24d9c03f803f03ca4d9c2e88c11186a23541788161007a31542a480c508da3162000c00905ca00040068005186a01fc0b08a6903ca082402a8c11077e16ec0d482f1013a4ba42a58c5518b2031435e812900060cf2002c2e50352000410b82190b7600341ce827327be315403d801904b211ac064807f0aa22294087800b000a04540a483968017002c0d5805e803300a40d485bb05ca000410b839d055e05240784001835216ec0068a690032000400280d7186a002403f88d502c2154c62d8767012500060d485bb0eaa0b949f9800080333174006c5bb05ca06a400c803b008609cc2bf800d007d010e01d8047150a006417281a914c60e6c021857f14b200343b487ed0fb225142a58a80808700ec531826b008629640068045008f07bc0f38a8326ce282a022c2f1073600ec54287690fd600243ef857700fd010e0d4801924be0b9201dc01905ca06a40f582e9009a010c01d804504d6497c1cd8c1d06ae0bc4004802900fe002c2bb810f0fbe22943f5854f01c10116021803b05d207ac00c82e503524ba42bf8c95183a03141ab8053183a0bc40b0804a808700642dd82e5035209cc022857f079200fa00cc1a905ca010c02382e903d601a41b282e5045a06a41548c1d00ae00ec1cd82f11b861fb43f5800900521f643ef807f286e) (q (ReplayFast.packedGroup 2 0x5442a4800d0072009c00780010942128c3558aac801f000400786b5009e22ca007c4e3288a019a006c00d0b2a05040fa8274801b004c2a9815126ce009c0088037251e136c22b87270016492c01b801100fa22e421386d915ee0294543400b805e02aa004c0290041001e0148016800b154c001c003005e) (ReplayFast.packedGroup 1 0x600a401687710aa607d42a4937d00021c74002800b002a088c1379330800b001c002836300121742000c02f110e153c120928f0aa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31891 : (runProg 6 (evenMask 217) (s31891,get4 s31891 0) p31891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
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
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h72 h76 h82 h88 h90 h96 h100 h102 h104 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31891 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z6826,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4724,Z7693,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1786,(R Z5476 u102 102),Z1786,Z1786⟩,⟨(R u49 Z2598 49),(R Z6170 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3823,(R Z6994 u104 104),(R u76 Z181 76)⟩,⟨Z1070,(R (R Z4862 u72 72) u100 100),Z1070,Z1070⟩,⟨(R Z2024 u104 104),(R Z5750 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u24 Z2866 24),Z6346,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z447 65),Z4180,Z7133,(R u65 Z447 65)⟩,⟨(R Z1286 u90 90),(R Z5161 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2157 u44 44),Z5858,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3119,Z6520,Z3119,Z3119⟩⟩,⟨⟨Z686,(R Z4480 u102 102),Z7331,Z686⟩,⟨Z1478,Z5323,Z1478,Z1478⟩,⟨Z2353,Z6054,Z2353,Z2353⟩,⟨Z3325,Z6663,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,Z6862,(R u65 Z29 65)⟩,⟨Z961,(R Z4777 u72 72),(R Z7741 u104 104),Z961⟩,⟨Z1828,(R Z5618 u102 102),Z1828,Z1828⟩,⟨Z2667,(R Z6203 u82 82),Z2667,Z2667⟩⟩,⟨⟨Z247,Z3875,Z7023,Z247⟩,⟨(R u118 Z1111 118),(R Z4889 u72 72),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2042,(R Z5775 u100 100),Z2042,Z2042⟩,⟨(R u113 Z2955 113),(R Z6423 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4254,(R Z7177 u82 82),(R Z510 u90 90)⟩,⟨(R u26 Z1303 26),(R Z5199 u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2181,Z5931,Z2181,Z2181⟩,⟨(R u126 (R u118 Z3214 118) 126),Z6555,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨Z712,(R Z4540 u96 96),Z7441,Z712⟩,⟨(R u26 Z1505 26),Z5360,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u126 Z2393 126),Z6080,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3452,Z6719,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,(R Z6906 u82 82),(R u65 Z62 65)⟩,⟨Z980,(R Z4800 u72 72),(R Z7779 u104 104),Z980⟩,⟨Z1911,(R (R Z5663 u100 100) u102 102),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z6232 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,(R Z4002 u72 72),Z7067,Z300⟩,⟨Z1181,Z5076,Z1181,Z1181⟩,⟨Z2086,(R Z5798 u102 102),Z2086,Z2086⟩,⟨(R u127 Z3049 127),Z6455,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4302,(R Z7224 u82 82),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1370,(R (R Z5259 u96 96) u102 102),Z1370,Z1370⟩,⟨(R u108 Z2269 108),Z5984,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3248 127),Z6586,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4596 u102 102),Z7611,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5383 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2477 u44 44),Z6110,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3517,Z6742,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z6970,(R u65 Z117 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4838 u72 72) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1942,(R (R Z5717 u96 96) u102 102),Z1942,Z1942⟩,⟨(R u63 Z2814 63),Z6292,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,(R Z4040 u72 72),Z7112,Z366⟩,⟨(R u24 Z1198 24),(R Z5128 u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2130,Z5824,Z2130,Z2130⟩,⟨(R Z3096 u44 44),Z6490,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4360,(R (R Z7250 u82 82) u104 104),(R u15 Z621 15)⟩,⟨Z1403,(R Z5282 u102 102),Z1403,Z1403⟩,⟨Z2318,Z6019,Z2318,Z2318⟩,⟨(R u63 Z3269 63),Z6619,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4658,Z7651,(R u79 Z755 79)⟩,⟨Z1712,Z5440,Z1712,Z1712⟩,⟨(R u113 Z2533 113),Z6139,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3591,Z6767,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z6832 u104 104),(R u1 Z12 1)⟩,⟨Z917,(R (R Z4757 u72 72) u96 96),Z7702,Z917⟩,⟨Z1791,Z5491,Z1791,Z1791⟩,⟨(R u113 Z2623 113),(R Z6184 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3831,Z7000,(R u1 Z201 1)⟩,⟨Z1075,(R (R Z4868 u72 72) u102 102),Z1075,Z1075⟩,⟨Z2029,(R (R Z5756 u100 100) u102 102),Z2029,Z2029⟩,⟨(R u118 Z2896 118),Z6406,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z455,Z4204,Z7142,Z455⟩,⟨(R u26 Z1291 26),Z5167,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2166 108),Z5882,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6530,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z691,Z4502,Z7340,Z691⟩,⟨Z1482,(R Z5342 u100 100),Z1482,Z1482⟩,⟨Z2361,Z6060,Z2361,Z2361⟩,⟨Z3352,Z6672,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z6880,(R u65 Z34 65)⟩,⟨Z967,(R Z4782 u72 72),(R Z7748 u104 104),Z967⟩,⟨Z1837,(R Z5623 u102 102),Z1837,Z1837⟩,⟨Z2678,(R (R Z6208 u82 82) u104 104),Z2678,Z2678⟩⟩,⟨⟨Z267,Z3883,(R Z7041 u82 82),Z267⟩,⟨Z1129,(R Z4898 u72 72),Z1129,Z1129⟩,⟨Z2046,(R Z5780 u100 100),Z2046,Z2046⟩,⟨Z2965,Z6434,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4268,(R Z7191 u82 82),(R u15 Z531 15)⟩,⟨(R u26 Z1307 26),Z5206,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2204,Z5955,Z2204,Z2204⟩,⟨(R u126 (R u118 Z3221 118) 126),Z6560,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨Z717,(R Z4548 u96 96),(R Z7454 u104 104),Z717⟩,⟨(R u26 Z1512 26),(R Z5366 u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6090,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3463,(R Z6724 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R Z6914 u82 82),(R u65 Z68 65)⟩,⟨Z984,(R (R Z4804 u72 72) u102 102),(R Z7799 u104 104),Z984⟩,⟨(R Z1920 u102 102),(R Z5676 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6248,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4012 u72 72) u100 100),Z7096,(R u15 Z320 15)⟩,⟨(R u24 Z1186 24),Z5080,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2105,(R Z5803 u102 102),Z2105,Z2105⟩,⟨(R u127 Z3057 127),Z6460,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4320,(R (R Z7231 u82 82) u104 104),(R u76 Z602 76)⟩,⟨Z1382,(R Z5264 u96 96),Z1382,Z1382⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5992,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3252 127),Z6592,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4608 u102 102),Z7622,(R u79 Z743 79)⟩,⟨(R u24 Z1617 24),(R Z5387 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2504 u104 104),Z6122,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3536,(R Z6748 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R Z6975 u104 104),(R u65 Z128 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z4849 u72 72) u96 96) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1978,(R (R Z5721 u96 96) u102 102),Z1978,Z1978⟩,⟨(R u63 Z2826 63),Z6308,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z4132,Z7118,Z406⟩,⟨(R u24 Z1202 24),(R (R Z5138 u96 96) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2135,Z5839,Z2135,Z2135⟩,⟨(R u108 Z3105 108),Z6495,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4432 u100 100),(R Z7256 u82 82),(R u79 Z646 79)⟩,⟨Z1412,Z5300,Z1412,Z1412⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨(R u63 Z3273 63),Z6628,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4678,Z7659,(R u15 Z762 15)⟩,⟨Z1735,Z5451,Z1735,Z1735⟩,⟨(R u113 Z2537 113),(R Z6144 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3613,Z6782,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R Z6841 u104 104),(R u65 Z21 65)⟩,⟨Z940,(R Z4766 u72 72),(R Z7715 u104 104),Z940⟩,⟨(R Z1814 u100 100),(R (R Z5598 u96 96) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6192 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R Z7009 u104 104),(R u65 Z226 65)⟩,⟨(R u24 Z1079 24),(R (R Z4872 u72 72) u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2034,(R Z5762 u100 100),Z2034,Z2034⟩,⟨(R u49 Z2921 49),Z6411,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4216 u100 100),(R Z7155 u104 104),(R Z481 u12 12)⟩,⟨(R u26 Z1295 26),Z5178,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 Z2173 108),Z5903,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3162 127),Z6536,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z695,(R (R Z4520 u96 96) u102 102),(R Z7380 u104 104),Z695⟩,⟨Z1495,Z5347,Z1495,Z1495⟩,⟨Z2370,Z6067,Z2370,Z2370⟩,⟨Z3373,Z6699,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,Z6890,(R u1 Z38 1)⟩,⟨Z972,(R (R Z4789 u72 72) u100 100),Z7755,Z972⟩,⟨Z1873,Z5643,Z1873,Z1873⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6218 u82 82),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨Z281,(R Z3980 u72 72),(R (R Z7046 u82 82) u104 104),Z281⟩,⟨Z1167,Z5061,Z1167,Z1167⟩,⟨Z2050,(R Z5786 u100 100),Z2050,Z2050⟩,⟨(R u126 Z2997 126),Z6439,(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4280 u102 102),(R (R Z7195 u82 82) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1314 26),Z5215,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u108 Z2217 108),Z5960,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3232 63),Z6571,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z721,(R Z4568 u100 100),(R Z7571 u104 104),Z721⟩,⟨(R u126 Z1535 126),(R Z5370 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6099,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3489,Z6733,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,Z6934,(R u1 Z89 1)⟩,⟨(R u24 Z988 24),(R Z4809 u72 72),Z7807,(R u24 Z988 24)⟩,⟨Z1926,Z5694,Z1926,Z1926⟩,⟨(R u113 Z2744 113),Z6260,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4020 u72 72),Z7101,(R u79 Z344 79)⟩,⟨(R u24 Z1190 24),Z5084,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2110,(R Z5808 u102 102),Z2110,Z2110⟩,⟨Z3068,(R Z6468 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4332 u100 100),(R Z7239 u82 82),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1392,(R Z5269 u100 100),Z1392,Z1392⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6000,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3256 127),(R Z6602 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4628,(R Z7636 u104 104),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5400,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),Z6128,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3550,(R Z6753 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z6982,Z141⟩,⟨Z1048,(R (R Z4853 u72 72) u96 96),Z1048,Z1048⟩,⟨Z1999,(R Z5729 u96 96),Z1999,Z1999⟩,⟨(R u127 Z2841 127),Z6320,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4156 u102 102),Z7122,(R u1 Z423 1)⟩,⟨(R u26 Z1236 26),(R (R Z5148 u100 100) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2143,Z5844,Z2143,Z2143⟩,⟨(R u108 Z3109 108),Z6503,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4448,(R (R Z7265 u82 82) u104 104),(R u79 Z657 79)⟩,⟨(R u76 Z1440 76),Z5314,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2343,(R Z6035 u82 82),Z2343,Z2343⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6639 u104 104),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4694,(R Z7669 u104 104),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5457 u96 96),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2544 49),Z6155,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3619,Z6790,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R Z6849 u104 104),(R u65 Z25 65)⟩,⟨Z950,(R (R Z4773 u72 72) u96 96),(R Z7734 u104 104),Z950⟩,⟨Z1821,(R (R Z5608 u100 100) u102 102),Z1821,Z1821⟩,⟨Z2656,(R Z6198 u82 82),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R Z7016 u104 104),(R u65 Z237 65)⟩,⟨(R u24 Z1088 24),(R Z4879 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2038,(R Z5769 u100 100),Z2038,Z2038⟩,⟨(R u113 Z2946 113),Z6418,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4232,Z7162,(R u76 Z496 76)⟩,⟨(R u26 Z1299 26),Z5195,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u108 Z2177 108),Z5918,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3166 127),(R Z6544 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z705,(R Z4530 u96 96),Z7434,Z705⟩,⟨Z1500,(R Z5353 u100 100),Z1500,Z1500⟩,⟨(R u126 Z2380 126),(R Z6074 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3395,Z6708,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,Z6900,(R u1 Z42 1)⟩,⟨(R u24 Z976 24),(R Z4793 u72 72),Z7767,(R u24 Z976 24)⟩,⟨Z1893,(R Z5656 u96 96),Z1893,Z1893⟩,⟨(R (R Z2699 u100 100) u114 114),(R Z6223 u82 82),(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z3990 u72 72),(R Z7052 u82 82),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1176 u88 88),Z5069,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2054,(R Z5792 u102 102),Z2054,Z2054⟩,⟨(R u63 Z3024 63),Z6448,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4292,(R Z7216 u82 82),(R u79 Z556 79)⟩,⟨Z1364,Z5245,Z1364,Z1364⟩,⟨(R u108 Z2224 108),Z5968,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3238 63),(R Z6576 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4578 u100 100),(R Z7590 u104 104),(R u15 Z728 15)⟩,⟨Z1553,(R Z5378 u100 100),Z1553,Z1553⟩,⟨Z2469,(R Z6104 u82 82),Z2469,Z2469⟩,⟨Z3498,Z6738,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R Z6939 u104 104),(R u1 Z103 1)⟩,⟨Z1005,(R (R Z4828 u72 72) u100 100),(R Z7829 u104 104),Z1005⟩,⟨Z1933,(R (R Z5711 u96 96) u100 100),Z1933,Z1933⟩,⟨(R u126 (R u118 Z2788 118) 126),Z6272,(R u126 (R u118 Z2788 118) 126),(R u126 (R u118 Z2788 118) 126)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4032 u72 72),Z7108,(R u24 Z356 24)⟩,⟨(R u24 Z1194 24),(R Z5091 u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2121,(R Z5814 u102 102),Z2121,Z2121⟩,⟨Z3086,Z6480,Z3086,Z3086⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4348,(R Z7244 u82 82),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u26 Z1396 26),(R Z5277 u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2300,Z6007,Z2300,Z2300⟩,⟨(R u127 Z3260 127),Z6608,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4638,(R Z7645 u104 104),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5415,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6134,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,(R (R Z6757 u82 82) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3793,Z6989,(R Z165 u12 12)⟩,⟨Z1057,(R (R Z4857 u72 72) u96 96),Z1057,Z1057⟩,⟨Z2015,(R Z5740 u96 96),Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z6335,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4169,Z7128,(R u65 Z437 65)⟩,⟨Z1280,(R Z5157 u102 102),Z1280,Z1280⟩,⟨Z2153,Z5853,Z2153,Z2153⟩,⟨(R u108 Z3114 108),(R Z6508 u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z669,Z4460,(R Z7279 u82 82),Z669⟩,⟨Z1468,(R Z5318 u102 102),Z1468,Z1468⟩,⟨Z2348,Z6043,Z2348,Z2348⟩,⟨Z3318,(R Z6651 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4710,Z7677,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1770,(R Z5461 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2551 49),Z6160,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3635,Z6819,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z6828,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4752 u72 72),Z7694,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1787,(R Z5477 u102 102),Z1787,Z1787⟩,⟨(R u49 Z2610 49),(R Z6172 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3828,Z6995,(R (R Z190 u72 72) u100 100)⟩,⟨Z1071,(R (R Z4864 u72 72) u100 100),Z1071,Z1071⟩,⟨(R Z2025 u104 104),(R (R Z5753 u100 100) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u24 Z2878 24),Z6347,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z449 65),Z4184,Z7134,(R u65 Z449 65)⟩,⟨Z1287,(R Z5162 u102 102),Z1287,Z1287⟩,⟨(R u108 Z2163 108),Z5860,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3124,Z6522,Z3124,Z3124⟩⟩,⟨⟨Z688,Z4484,Z7333,Z688⟩,⟨Z1479,Z5324,Z1479,Z1479⟩,⟨Z2355,Z6056,Z2355,Z2355⟩,⟨Z3326,Z6664,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R Z6866 u104 104),(R u65 Z30 65)⟩,⟨Z964,(R Z4778 u72 72),Z7742,Z964⟩,⟨Z1830,(R Z5620 u102 102),Z1830,Z1830⟩,⟨Z2669,(R Z6204 u82 82),Z2669,Z2669⟩⟩,⟨⟨Z261,Z3880,Z7026,Z261⟩,⟨(R u118 Z1112 118),(R Z4890 u72 72),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2043,(R Z5776 u100 100),Z2043,Z2043⟩,⟨(R u113 Z2956 113),(R Z6424 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,Z4256,(R (R Z7181 u82 82) u104 104),Z512⟩,⟨(R u26 Z1304 26),Z5200,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2182,Z5939,Z2182,Z2182⟩,⟨(R u126 (R u118 Z3217 118) 126),Z6556,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨Z714,(R Z4542 u96 96),Z7444,Z714⟩,⟨(R u26 Z1506 26),(R (R Z5363 u96 96) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2396 u102 102),Z6086,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3456,Z6720,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R Z6907 u82 82),(R u65 Z63 65)⟩,⟨(R u24 Z981 24),(R Z4801 u72 72),(R Z7781 u104 104),(R u24 Z981 24)⟩,⟨Z1912,(R Z5665 u100 100),Z1912,Z1912⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6242,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4004 u72 72),Z7071,(R u15 Z308 15)⟩,⟨(R u24 Z1183 24),(R Z5077 u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2095,(R Z5799 u102 102),Z2095,Z2095⟩,⟨(R u127 Z3050 127),Z6456,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4304,(R Z7226 u82 82),(R u76 Z599 76)⟩,⟨Z1371,(R Z5260 u96 96),Z1371,Z1371⟩,⟨(R u108 Z2271 108),Z5987,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3249 127),Z6587,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4600 u102 102),(R Z7614 u104 104),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5384 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2478,Z6112,Z2478,Z2478⟩,⟨Z3519,Z6744,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,Z6971,(R u65 Z118 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4839 u72 72) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1948 u54 54),(R (R Z5718 u96 96) u102 102),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u63 Z2815 63),Z6298,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4044 u72 72),Z7114,(R u24 Z369 24)⟩,⟨(R u24 Z1199 24),(R Z5129 u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2131,Z5828,Z2131,Z2131⟩,⟨(R Z3097 u44 44),Z6491,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4364,(R Z7251 u82 82),(R u15 Z622 15)⟩,⟨(R u26 Z1405 26),Z5288,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2319,Z6026,Z2319,Z2319⟩,⟨(R u63 Z3270 63),Z6620,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4660,(R Z7653 u104 104),(R u79 Z757 79)⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨(R u113 Z2534 113),Z6140,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3593,(R Z6772 u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,Z6836,(R u1 Z18 1)⟩,⟨Z927,(R (R Z4758 u72 72) u100 100),(R Z7705 u104 104),Z927⟩,⟨Z1808,Z5496,Z1808,Z1808⟩,⟨(R u113 Z2624 113),(R Z6186 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R Z7002 u104 104),(R u1 Z213 1)⟩,⟨Z1076,(R (R Z4869 u72 72) u102 102),Z1076,Z1076⟩,⟨Z2031,(R (R Z5757 u100 100) u102 102),Z2031,Z2031⟩,⟨(R (R Z2910 u88 88) u104 104),Z6407,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z4208,Z7144,Z459⟩,⟨(R u26 Z1292 26),Z5173,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2169,Z5883,Z2169,Z2169⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6531,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z692,Z4504,(R Z7355 u104 104),Z692⟩,⟨Z1490,(R Z5343 u102 102),Z1490,Z1490⟩,⟨Z2363,Z6063,Z2363,Z2363⟩,⟨Z3357,Z6690,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3683,Z6882,Z35⟩,⟨Z969,(R Z4784 u72 72),(R Z7750 u104 104),Z969⟩,⟨(R Z1840 u44 44),Z5635,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2680,(R Z6210 u82 82),Z2680,Z2680⟩⟩,⟨⟨Z269,Z3885,(R Z7042 u82 82),Z269⟩,⟨(R u24 Z1130 24),(R Z4899 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2047,(R Z5781 u100 100),Z2047,Z2047⟩,⟨(R u26 Z2981 26),Z6435,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4270 u96 96),(R Z7192 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1308 26),(R Z5211 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2210 u44 44),Z5956,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3222 126),Z6566,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z718,(R (R Z4556 u100 100) u102 102),Z7458,Z718⟩,⟨Z1514,(R Z5367 u96 96),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6091,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3465,Z6728,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z6916 u82 82),(R u65 Z70 65)⟩,⟨Z985,(R Z4805 u72 72),(R Z7800 u104 104),Z985⟩,⟨(R Z1922 u102 102),(R Z5677 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),Z6252,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4014 u72 72) u102 102),Z7097,(R u79 Z340 79)⟩,⟨(R u24 Z1187 24),Z5081,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2107,(R Z5804 u102 102),Z2107,Z2107⟩,⟨(R u127 Z3061 127),Z6464,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4324,(R Z7235 u82 82),(R u76 Z603 76)⟩,⟨Z1388,(R Z5265 u96 96),Z1388,Z1388⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5994,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3253 127),Z6598,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4610 u102 102),Z7629,(R u79 Z744 79)⟩,⟨(R u24 Z1623 24),(R Z5388 u102 102),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2509 49),Z6124,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3538,(R Z6749 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z6978,(R u65 Z129 65)⟩,⟨Z1023,(R (R (R Z4850 u72 72) u96 96) u102 102),Z1023,Z1023⟩,⟨Z1983,(R (R Z5722 u96 96) u102 102),Z1983,Z1983⟩,⟨(R u127 Z2834 127),Z6310,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4140,Z7119,(R u1 Z414 1)⟩,⟨(R u24 Z1204 24),(R (R Z5139 u96 96) u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2136,Z5840,Z2136,Z2136⟩,⟨Z3106,Z6496,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z647 79),(R Z4436 u102 102),(R (R Z7258 u82 82) u104 104),(R u79 Z647 79)⟩,⟨(R u76 Z1428 76),Z5303,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2338,Z6031,Z2338,Z2338⟩,⟨(R u63 Z3274 63),(R Z6631 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4680,(R Z7660 u104 104),(R u15 Z766 15)⟩,⟨Z1736,(R (R Z5454 u96 96) u100 100),Z1736,Z1736⟩,⟨(R u113 Z2538 113),Z6146,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3614,Z6783,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,Z6842,(R u65 Z22 65)⟩,⟨Z941,(R Z4768 u72 72),(R Z7717 u104 104),Z941⟩,⟨(R Z1815 u100 100),(R (R Z5599 u96 96) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),(R Z6194 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,Z7010,(R u65 Z227 65)⟩,⟨Z1081,(R (R Z4873 u72 72) u102 102),Z1081,Z1081⟩,⟨Z2035,(R Z5764 u100 100),Z2035,Z2035⟩,⟨(R u49 Z2932 49),Z6412,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4220 u102 102),(R Z7157 u104 104),(R u76 Z486 76)⟩,⟨(R u26 Z1296 26),Z5179,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2174 108),Z5907,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3163 127),Z6539,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,(R Z4522 u96 96),Z7387,Z702⟩,⟨Z1496,Z5349,Z1496,Z1496⟩,⟨(R Z2373 u62 62),Z6068,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨Z3375,Z6700,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,Z6891,(R u1 Z39 1)⟩,⟨Z973,(R (R Z4790 u72 72) u102 102),Z7756,Z973⟩,⟨Z1885,Z5650,Z1885,Z1885⟩,⟨(R Z2695 u114 114),(R Z6219 u82 82),(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨Z290,(R Z3984 u72 72),(R Z7047 u82 82),Z290⟩,⟨Z1168,(R Z5062 u96 96),Z1168,Z1168⟩,⟨Z2051,(R Z5789 u102 102),Z2051,Z2051⟩,⟨(R u126 Z3003 126),Z6440,(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4282,(R Z7199 u82 82),(R u79 Z550 79)⟩,⟨Z1341,Z5219,Z1341,Z1341⟩,⟨(R u108 Z2218 108),(R Z5962 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3233 63),Z6572,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z722,(R Z4572 u100 100),Z7577,Z722⟩,⟨(R u126 Z1536 126),(R Z5371 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6100,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3491,Z6735,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,Z6935,(R u1 Z90 1)⟩,⟨(R u24 Z989 24),(R Z4810 u72 72),(R Z7820 u104 104),(R u24 Z989 24)⟩,⟨Z1928,(R (R (R Z5708 u96 96) u100 100) u102 102),Z1928,Z1928⟩,⟨(R u113 Z2745 113),Z6264,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4024 u72 72),Z7104,(R u79 Z346 79)⟩,⟨(R u24 Z1191 24),Z5085,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2112,(R Z5809 u102 102),Z2112,Z2112⟩,⟨Z3071,Z6471,Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4336 u102 102),(R Z7240 u82 82),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1393,(R Z5273 u100 100),Z1393,Z1393⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6002 u104 104),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3257 127),(R Z6603 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4632,Z7642,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5404,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),Z6130,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3566,(R Z6754 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z160,Z3767,Z6983,Z160⟩,⟨Z1051,(R (R Z4854 u72 72) u96 96),Z1051,Z1051⟩,⟨Z2001,(R Z5734 u96 96),Z2001,Z2001⟩,⟨(R u127 Z2846 127),(R Z6322 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4160,Z7124,(R u1 Z424 1)⟩,⟨Z1273,(R Z5152 u100 100),Z1273,Z1273⟩,⟨Z2144,Z5845,Z2144,Z2144⟩,⟨(R u108 Z3111 108),Z6504,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4452,(R (R Z7274 u82 82) u104 104),(R u79 Z658 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5315,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2344,(R Z6036 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3295 127),(R Z6640 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4696,(R Z7670 u104 104),(R u79 Z788 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5458 u96 96),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u49 Z2545 49),Z6156,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3620,Z6792,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,Z6853,(R u65 Z26 65)⟩,⟨Z951,(R (R Z4774 u72 72) u100 100),Z7737,Z951⟩,⟨Z1822,(R Z5610 u100 100),Z1822,Z1822⟩,⟨Z2664,(R Z6199 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R Z7018 u104 104),(R u65 Z238 65)⟩,⟨(R u24 Z1090 24),(R Z4883 u72 72),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2039,(R Z5770 u100 100),Z2039,Z2039⟩,⟨(R u113 Z2947 113),Z6419,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4236,Z7169,(R u76 Z498 76)⟩,⟨(R u26 Z1300 26),Z5196,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 Z2178 108),Z5922,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u126 (R u118 Z3208 118) 126),Z6547,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨Z706,(R Z4532 u96 96),Z7435,Z706⟩,⟨(R u26 Z1501 26),Z5356,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2381,(R Z6075 u104 104),Z2381,Z2381⟩,⟨Z3412,Z6713,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R Z6902 u82 82),(R u1 Z43 1)⟩,⟨(R u24 Z977 24),(R Z4795 u72 72),(R Z7769 u104 104),(R u24 Z977 24)⟩,⟨Z1894,(R Z5658 u96 96),Z1894,Z1894⟩,⟨Z2700,(R Z6224 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z3992 u72 72),Z7057,(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1177 u88 88),Z5070,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2055,(R Z5793 u102 102),Z2055,Z2055⟩,⟨(R u63 Z3025 63),Z6450,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4296,(R Z7217 u82 82),(R u79 Z557 79)⟩,⟨Z1366,(R Z5247 u96 96),Z1366,Z1366⟩,⟨(R u108 Z2225 108),Z5978,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3239 63),Z6578,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4580 u100 100),Z7596,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5379 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2470,Z6106,Z2470,Z2470⟩,⟨Z3500,Z6739,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,Z6943,(R u1 Z104 1)⟩,⟨Z1006,(R (R Z4829 u72 72) u102 102),(R Z7831 u104 104),Z1006⟩,⟨Z1935,(R (R Z5713 u96 96) u100 100),Z1935,Z1935⟩,⟨(R u126 (R u118 Z2794 118) 126),Z6280,(R u126 (R u118 Z2794 118) 126),(R u126 (R u118 Z2794 118) 126)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4034 u72 72),Z7109,(R u24 Z359 24)⟩,⟨(R u24 Z1195 24),(R Z5093 u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2122,Z5819,Z2122,Z2122⟩,⟨(R Z3092 u44 44),Z6482,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4352,(R Z7245 u82 82),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u26 Z1398 26),(R Z5278 u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2302,Z6008,Z2302,Z2302⟩,⟨(R u127 Z3261 127),Z6615,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4640,Z7646,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5432 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),Z6135,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3578,(R Z6760 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3794,Z6991,(R Z166 u12 12)⟩,⟨Z1058,(R (R (R Z4859 u72 72) u100 100) u102 102),Z1058,Z1058⟩,⟨Z2016,(R Z5741 u96 96),Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6336,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,Z7129,(R u65 Z440 65)⟩,⟨(R Z1282 u90 90),(R Z5158 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2154,Z5854,Z2154,Z2154⟩,⟨Z3115,Z6511,Z3115,Z3115⟩⟩,⟨⟨Z671,(R Z4470 u96 96),(R Z7282 u82 82),Z671⟩,⟨Z1470,Z5319,Z1470,Z1470⟩,⟨Z2349,Z6050,Z2349,Z2349⟩,⟨Z3320,Z6659,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4712,Z7688,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1773,(R Z5462 u96 96),Z1773,Z1773⟩,⟨Z2594,Z6166,Z2594,Z2594⟩,⟨Z3637,Z6820,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z6829,(R u1 Z5 1)⟩,⟨(R u26 Z875 26),(R Z4753 u72 72),Z7696,(R u26 Z875 26)⟩,⟨Z1788,(R Z5478 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2621 113),(R Z6174 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z194,Z3829,Z6997,Z194⟩,⟨Z1072,(R (R Z4865 u72 72) u100 100),Z1072,Z1072⟩,⟨(R Z2027 u104 104),(R (R Z5754 u100 100) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2880 u54 54),Z6402,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4192,Z7136,(R u65 Z450 65)⟩,⟨(R u26 Z1289 26),(R Z5163 u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2164 108),Z5863,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3138 63),Z6523,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z689,Z4496,Z7334,Z689⟩,⟨Z1480,Z5325,Z1480,Z1480⟩,⟨Z2357,Z6058,Z2357,Z2357⟩,⟨Z3327,Z6670,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z6868 u104 104),(R u65 Z31 65)⟩,⟨Z965,(R Z4780 u72 72),Z7744,Z965⟩,⟨Z1831,(R Z5621 u102 102),Z1831,Z1831⟩,⟨Z2670,(R (R Z6206 u82 82) u104 104),Z2670,Z2670⟩⟩,⟨⟨Z262,Z3881,Z7033,Z262⟩,⟨(R u118 Z1122 118),(R Z4891 u72 72),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2044,(R Z5777 u100 100),Z2044,Z2044⟩,⟨(R u113 Z2958 113),Z6426,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4262,(R Z7185 u82 82),(R u15 Z525 15)⟩,⟨(R u26 Z1305 26),Z5204,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2187,Z5943,Z2187,Z2187⟩,⟨(R u126 (R u118 Z3218 118) 126),Z6558,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨Z715,(R Z4544 u96 96),(R Z7446 u104 104),Z715⟩,⟨Z1508,(R (R Z5364 u96 96) u102 102),Z1508,Z1508⟩,⟨Z2401,Z6087,Z2401,Z2401⟩,⟨Z3458,Z6721,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R Z6908 u82 82),(R u65 Z65 65)⟩,⟨(R u24 Z982 24),(R (R Z4802 u72 72) u96 96),Z7795,(R u24 Z982 24)⟩,⟨(R Z1918 u102 102),(R Z5669 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6244,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4006 u72 72) u96 96),Z7081,(R u15 Z309 15)⟩,⟨(R u24 Z1184 24),(R Z5078 u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2096,(R Z5800 u102 102),Z2096,Z2096⟩,⟨(R u127 Z3051 127),Z6458,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4306,(R Z7227 u82 82),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1376,(R Z5261 u96 96),Z1376,Z1376⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5988,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 Z3250 127),Z6588,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4604 u102 102),(R Z7615 u104 104),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5385 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2479 u44 44),Z6118,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3524,Z6745,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z6972,(R u65 Z126 65)⟩,⟨(R Z1020 u82 82),(R (R Z4840 u72 72) u102 102),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z1950 u54 54),(R (R Z5719 u96 96) u102 102),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u63 Z2820 63),Z6302,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u24 Z372 24),Z4126,Z7115,(R u24 Z372 24)⟩,⟨(R u24 Z1200 24),Z5134,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2133,Z5830,Z2133,Z2133⟩,⟨Z3099,Z6492,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z634 15),(R Z4426 u96 96),(R Z7253 u82 82),(R u15 Z634 15)⟩,⟨(R u26 Z1407 26),Z5295,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2326,Z6027,Z2326,Z2326⟩,⟨(R u63 Z3271 63),Z6626,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4664,Z7654,(R u15 Z760 15)⟩,⟨Z1733,(R Z5443 u96 96),Z1733,Z1733⟩,⟨(R u113 Z2535 113),(R Z6142 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3595,Z6776,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,Z6838,(R u65 Z19 65)⟩,⟨Z938,(R (R Z4759 u72 72) u102 102),Z7708,Z938⟩,⟨(R Z1812 u100 100),Z5503,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),(R Z6188 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,Z7005,(R u65 Z221 65)⟩,⟨(R u24 Z1077 24),(R (R Z4870 u72 72) u102 102),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2032,(R (R Z5758 u100 100) u102 102),Z2032,Z2032⟩,⟨Z2912,Z6408,Z2912,Z2912⟩⟩,⟨⟨(R u26 Z469 26),(R Z4210 u96 96),Z7151,(R u26 Z469 26)⟩,⟨(R u26 Z1293 26),Z5174,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2170,Z5890,Z2170,Z2170⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6532,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z693,(R (R Z4514 u96 96) u100 100),Z7356,Z693⟩,⟨Z1492,Z5344,Z1492,Z1492⟩,⟨Z2366,Z6064,Z2366,Z2366⟩,⟨Z3359,Z6691,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R Z6884 u82 82),(R u1 Z36 1)⟩,⟨Z970,(R Z4786 u72 72),(R Z7751 u104 104),Z970⟩,⟨(R Z1843 u44 44),Z5639,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2682,(R Z6211 u82 82),Z2682,Z2682⟩⟩,⟨⟨Z270,Z3886,(R Z7043 u82 82),Z270⟩,⟨(R u24 Z1133 24),(R Z4901 u72 72),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2048,(R Z5783 u100 100),Z2048,Z2048⟩,⟨(R Z2986 u62 62),Z6436,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4272 u96 96),(R Z7193 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1309 26),(R Z5212 u100 100),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2212 u44 44),Z5958,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 (R u118 Z3223 118) 126),Z6567,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨Z719,(R Z4560 u100 100),Z7567,Z719⟩,⟨(R u26 Z1517 26),(R Z5368 u96 96),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6092,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3467,(R Z6731 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3721,Z6920,(R Z87 u82 82)⟩,⟨Z986,(R Z4806 u72 72),(R Z7802 u104 104),Z986⟩,⟨Z1923,Z5688,Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6255,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4016 u72 72) u102 102),Z7098,(R u79 Z341 79)⟩,⟨(R u24 Z1188 24),Z5082,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2108,(R Z5805 u102 102),Z2108,Z2108⟩,⟨(R u127 Z3062 127),(R Z6466 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4326 u96 96),(R Z7237 u82 82),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1389,(R Z5266 u96 96),Z1389,Z1389⟩,⟨(R u108 Z2280 108),Z5996,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3254 127),Z6599,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4612 u102 102),Z7631,(R u79 Z745 79)⟩,⟨(R u24 Z1624 24),Z5393,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2510 49),Z6126,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3546,(R Z6751 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z6979,(R u65 Z130 65)⟩,⟨Z1025,(R (R Z4851 u72 72) u96 96),Z1025,Z1025⟩,⟨Z1989,(R (R Z5723 u96 96) u102 102),Z1989,Z1989⟩,⟨(R u127 Z2837 127),Z6311,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4144,Z7120,(R u1 Z415 1)⟩,⟨(R u24 Z1205 24),(R Z5144 u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2141,Z5841,Z2141,Z2141⟩,⟨(R u108 Z3107 108),Z6499,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4440,(R Z7262 u82 82),(R u79 Z648 79)⟩,⟨Z1429,Z5307,Z1429,Z1429⟩,⟨Z2339,Z6032,Z2339,Z2339⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6632 u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4682,Z7666,(R u15 Z767 15)⟩,⟨Z1737,(R (R Z5455 u96 96) u102 102),Z1737,Z1737⟩,⟨(R (R u113 Z2540 113) u114 114),Z6147,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3616,Z6784,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z6845,(R u65 Z23 65)⟩,⟨Z948,(R Z4769 u72 72),Z7722,Z948⟩,⟨Z1817,(R Z5605 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2636 113),(R Z6195 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,Z7012,(R u65 Z232 65)⟩,⟨Z1082,(R (R Z4874 u72 72) u102 102),Z1082,Z1082⟩,⟨Z2036,(R Z5765 u100 100),Z2036,Z2036⟩,⟨(R u113 Z2940 113),Z6414,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4224,Z7159,(R u76 Z489 76)⟩,⟨(R u26 Z1297 26),Z5183,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 Z2175 108),Z5911,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3164 127),Z6540,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z703,(R Z4524 u96 96),Z7422,Z703⟩,⟨Z1497,Z5350,Z1497,Z1497⟩,⟨(R u126 Z2377 126),Z6071,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,Z6706,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R Z6894 u104 104),(R u1 Z40 1)⟩,⟨Z974,(R Z4791 u72 72),Z7758,Z974⟩,⟨Z1887,(R (R Z5653 u96 96) u100 100),Z1887,Z1887⟩,⟨(R (R Z2696 u100 100) u114 114),(R Z6220 u82 82),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3986 u72 72),(R Z7049 u82 82),(R Z294 u72 72)⟩,⟨Z1171,(R Z5063 u100 100),Z1171,Z1171⟩,⟨Z2052,(R Z5790 u102 102),Z2052,Z2052⟩,⟨(R (R Z3015 u90 90) u114 114),Z6446,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z551 79),Z4284,(R Z7201 u82 82),(R u79 Z551 79)⟩,⟨Z1343,(R Z5236 u96 96),Z1343,Z1343⟩,⟨(R u108 Z2219 108),(R Z5963 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3234 63),(R Z6574 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z723,(R Z4574 u100 100),(R Z7581 u104 104),Z723⟩,⟨(R u126 Z1546 126),(R (R Z5373 u100 100) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,Z6736,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,Z6936,(R u1 Z91 1)⟩,⟨Z990,(R Z4811 u72 72),(R Z7822 u104 104),Z990⟩,⟨Z1929,(R (R Z5709 u96 96) u100 100),Z1929,Z1929⟩,⟨(R u126 (R u118 Z2781 118) 126),(R Z6267 u104 104),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4028 u72 72),Z7106,(R Z349 u72 72)⟩,⟨(R u24 Z1192 24),Z5086,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2115,(R Z5811 u102 102),Z2115,Z2115⟩,⟨Z3073,Z6472,Z3073,Z3073⟩⟩,⟨⟨(R u76 Z608 76),Z4340,(R (R Z7241 u82 82) u104 104),(R u76 Z608 76)⟩,⟨Z1394,(R Z5274 u100 100),Z1394,Z1394⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6003 u104 104),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3258 127),(R Z6604 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4634,Z7643,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5408,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6131,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3572,(R Z6755 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3773,Z6984,(R Z162 u12 12)⟩,⟨Z1052,(R (R Z4855 u72 72) u96 96),Z1052,Z1052⟩,⟨Z2002,(R Z5735 u96 96),Z2002,Z2002⟩,⟨(R u127 Z2847 127),(R Z6323 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4164,Z7125,(R u1 Z426 1)⟩,⟨Z1274,(R Z5154 u100 100),Z1274,Z1274⟩,⟨Z2145,Z5847,Z2145,Z2145⟩,⟨Z3112,(R Z6506 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z659 79),Z4456,(R (R Z7275 u82 82) u104 104),(R u79 Z659 79)⟩,⟨Z1447,(R Z5316 u96 96),Z1447,Z1447⟩,⟨Z2345,Z6040,Z2345,Z2345⟩,⟨(R u127 Z3298 127),(R Z6643 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4698,(R Z7672 u104 104),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5459 u96 96),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2549 49),Z6158,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3632,Z6815,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,Z6855,(R u65 Z27 65)⟩,⟨Z952,(R (R Z4775 u72 72) u102 102),Z7738,Z952⟩,⟨Z1824,(R Z5614 u100 100),Z1824,Z1824⟩,⟨Z2665,(R Z6200 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R Z7019 u104 104),(R u65 Z239 65)⟩,⟨Z1093,(R Z4885 u72 72),Z1093,Z1093⟩,⟨Z2040,(R Z5771 u100 100),Z2040,Z2040⟩,⟨(R u113 Z2952 113),Z6420,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4240,Z7171,(R u76 Z500 76)⟩,⟨(R u26 Z1301 26),(R Z5197 u96 96),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2179,Z5923,Z2179,Z2179⟩,⟨(R u126 (R u118 Z3211 118) 126),Z6548,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨Z708,(R Z4536 u96 96),Z7436,Z708⟩,⟨Z1502,Z5358,Z1502,Z1502⟩,⟨(R u126 Z2384 126),(R Z6076 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,(R Z6714 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3699,(R Z6904 u82 82),(R u1 Z44 1)⟩,⟨Z978,(R Z4796 u72 72),Z7770,Z978⟩,⟨Z1896,(R Z5659 u96 96),Z1896,Z1896⟩,⟨(R u49 Z2712 49),(R Z6230 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z298 u102 102),(R Z3998 u72 72),Z7058,(R Z298 u102 102)⟩,⟨(R Z1179 u88 88),Z5073,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,(R Z5796 u102 102),Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z6452,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4298,(R Z7218 u82 82),(R u76 Z593 76)⟩,⟨Z1367,Z5255,Z1367,Z1367⟩,⟨Z2229,Z5979,Z2229,Z2229⟩,⟨(R u63 Z3241 63),Z6579,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4592 u102 102),(R Z7598 u104 104),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5380 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2475 u44 44),Z6107,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3501,Z6740,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,Z6945,(R u65 Z115 65)⟩,⟨Z1016,(R Z4835 u72 72),Z7839,Z1016⟩,⟨Z1937,(R (R Z5714 u96 96) u100 100),Z1937,Z1937⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z6290,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨Z364,(R Z4036 u72 72),Z7110,Z364⟩,⟨(R u24 Z1196 24),Z5099,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2125,Z5820,Z2125,Z2125⟩,⟨(R Z3094 u44 44),Z6483,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u76 Z612 76),Z4356,(R Z7247 u82 82),(R u76 Z612 76)⟩,⟨Z1399,(R Z5280 u102 102),Z1399,Z1399⟩,⟨Z2303,Z6015,Z2303,Z2303⟩,⟨(R u127 Z3262 127),Z6616,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4652,Z7648,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5436,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z6136,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3579,(R Z6761 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3799,Z6992,(R Z167 u12 12)⟩,⟨Z1063,(R (R Z4860 u72 72) u100 100),Z1063,Z1063⟩,⟨Z2019,(R Z5744 u96 96),Z2019,Z2019⟩,⟨Z2855,Z6338,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z441 65),Z4176,(R Z7130 u104 104),(R u65 Z441 65)⟩,⟨(R Z1283 u90 90),(R Z5159 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2155,Z5855,Z2155,Z2155⟩,⟨(R u108 Z3116 108),Z6512,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z680,(R Z4472 u96 96),(R Z7289 u82 82),Z680⟩,⟨Z1471,Z5320,Z1471,Z1471⟩,⟨Z2350,Z6051,Z2350,Z2350⟩,⟨Z3321,Z6660,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4716,Z7689,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1783,(R (R Z5464 u100 100) u102 102),Z1783,Z1783⟩,⟨(R u49 Z2596 49),Z6167,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3639,(R Z6822 u104 104),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z6830,(R u1 Z9 1)⟩,⟨Z887,(R Z4756 u72 72),(R Z7698 u104 104),Z887⟩,⟨Z1789,Z5489,Z1789,Z1789⟩,⟨(R u113 Z2622 113),(R Z6182 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,Z6998,(R u1 Z200 1)⟩,⟨Z1074,(R (R Z4866 u72 72) u100 100),Z1074,Z1074⟩,⟨(R Z2028 u104 104),(R (R Z5755 u100 100) u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u118 Z2886 118),Z6404,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4196,(R Z7138 u104 104),(R u65 Z452 65)⟩,⟨(R u26 Z1290 26),Z5166,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2165 108),Z5879,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3140 63),Z6524,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,Z4500,(R Z7336 u104 104),Z690⟩,⟨Z1481,(R Z5341 u96 96),Z1481,Z1481⟩,⟨Z2359,Z6059,Z2359,Z2359⟩,⟨Z3351,Z6671,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z6873,(R u65 Z32 65)⟩,⟨Z966,(R Z4781 u72 72),Z7747,Z966⟩,⟨Z1834,(R Z5622 u102 102),Z1834,Z1834⟩,⟨Z2671,(R (R Z6207 u82 82) u104 104),Z2671,Z2671⟩⟩,⟨⟨Z263,Z3882,(R Z7040 u82 82),Z263⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4894 u72 72),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2045,(R Z5779 u100 100),Z2045,Z2045⟩,⟨Z2961,Z6428,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z529 15),Z4264,(R Z7190 u82 82),(R u15 Z529 15)⟩,⟨(R u26 Z1306 26),Z5205,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2189,Z5951,Z2189,Z2189⟩,⟨(R u126 (R u118 Z3220 118) 126),Z6559,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨Z716,(R Z4546 u96 96),Z7450,Z716⟩,⟨(R u26 Z1511 26),(R Z5365 u96 96),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6088,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3460,Z6722,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R (R Z6910 u82 82) u104 104),(R u65 Z66 65)⟩,⟨(R u24 Z983 24),(R (R Z4803 u72 72) u100 100),(R Z7797 u104 104),(R u24 Z983 24)⟩,⟨(R Z1919 u102 102),(R Z5675 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6246,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4008 u72 72) u96 96),Z7095,(R u15 Z315 15)⟩,⟨(R u24 Z1185 24),(R Z5079 u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2104,(R Z5802 u102 102),Z2104,Z2104⟩,⟨(R u127 Z3056 127),Z6459,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4308,(R Z7228 u82 82),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1381,(R Z5262 u96 96),Z1381,Z1381⟩,⟨(R u108 Z2274 108),Z5991,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3251 127),Z6591,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4606 u102 102),(R Z7617 u104 104),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5386 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u108 Z2493 108),Z6120,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3525,Z6747,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,Z6974,(R u65 Z127 65)⟩,⟨(R Z1021 u88 88),(R Z4846 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1977,(R (R Z5720 u96 96) u102 102),Z1977,Z1977⟩,⟨(R u63 Z2823 63),Z6306,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z375,Z4128,Z7117,Z375⟩,⟨(R u24 Z1201 24),Z5135,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2134,Z5833,Z2134,Z2134⟩,⟨(R u108 Z3100 108),Z6494,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4428 u96 96),(R Z7254 u82 82),(R u79 Z645 79)⟩,⟨(R u26 Z1409 26),Z5299,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2329,Z6028,Z2329,Z2329⟩,⟨(R u63 Z3272 63),Z6627,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4676,Z7657,(R u15 Z761 15)⟩,⟨Z1734,(R Z5445 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2536 113),(R Z6143 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3596,Z6778,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z6839,(R u65 Z20 65)⟩,⟨Z939,(R Z4765 u72 72),(R Z7714 u104 104),Z939⟩,⟨(R Z1813 u100 100),Z5506,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6190 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,Z7006,(R u65 Z225 65)⟩,⟨(R u24 Z1078 24),(R (R Z4871 u72 72) u102 102),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2033,(R Z5761 u100 100),Z2033,Z2033⟩,⟨(R u49 Z2920 49),Z6410,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4212 u96 96),(R Z7154 u104 104),(R u26 Z478 26)⟩,⟨(R u26 Z1294 26),Z5175,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2172,Z5895,Z2172,Z2172⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6535,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z694,(R (R Z4516 u96 96) u100 100),Z7361,Z694⟩,⟨Z1494,Z5346,Z1494,Z1494⟩,⟨(R Z2369 u62 62),Z6066,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨Z3372,Z6692,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,Z6889,(R u1 Z37 1)⟩,⟨(R u24 Z971 24),(R (R Z4788 u72 72) u96 96),(R Z7753 u104 104),(R u24 Z971 24)⟩,⟨Z1871,Z5640,Z1871,Z1871⟩,⟨Z2691,(R Z6212 u82 82),Z2691,Z2691⟩⟩,⟨⟨Z272,(R Z3978 u72 72),(R Z7044 u82 82),Z272⟩,⟨Z1155,Z5057,Z1155,Z1155⟩,⟨Z2049,(R Z5784 u100 100),Z2049,Z2049⟩,⟨(R u126 Z2992 126),Z6438,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4276 u100 100),(R Z7194 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1311 26),(R Z5213 u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2214 u44 44),Z5959,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3226 126),Z6568,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z720,(R Z4564 u100 100),Z7569,Z720⟩,⟨Z1534,(R Z5369 u96 96),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6098,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3488,Z6732,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z6921,Z88⟩,⟨(R u24 Z987 24),(R Z4807 u72 72),Z7804,(R u24 Z987 24)⟩,⟨Z1925,Z5689,Z1925,Z1925⟩,⟨(R u113 Z2743 113),Z6256,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4018 u72 72),(R Z7100 u104 104),(R u79 Z343 79)⟩,⟨(R u24 Z1189 24),Z5083,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2109,(R Z5807 u102 102),Z2109,Z2109⟩,⟨(R u127 Z3063 127),(R Z6467 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4328 u96 96),(R Z7238 u82 82),(R u76 Z605 76)⟩,⟨Z1390,(R (R Z5268 u100 100) u102 102),Z1390,Z1390⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5999,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3255 127),Z6600,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4624,Z7633,(R u79 Z746 79)⟩,⟨Z1629,Z5398,Z1629,Z1629⟩,⟨(R u49 Z2511 49),Z6127,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3547,(R Z6752 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3764,Z6981,Z139⟩,⟨Z1046,(R (R Z4852 u72 72) u96 96),Z1046,Z1046⟩,⟨Z1990,(R Z5728 u96 96),Z1990,Z1990⟩,⟨(R u127 Z2840 127),Z6319,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4148 u96 96),(R Z7121 u104 104),(R u1 Z421 1)⟩,⟨Z1235,(R Z5145 u96 96),Z1235,Z1235⟩,⟨Z2142,Z5843,Z2142,Z2142⟩,⟨Z3108,Z6500,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),Z4444,(R Z7264 u82 82),(R u79 Z656 79)⟩,⟨(R u76 Z1430 76),Z5310,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2342,(R Z6034 u82 82),Z2342,Z2342⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6638 u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4684,(R Z7667 u104 104),(R u15 Z768 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5456 u96 96),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2543 49),Z6148,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3618,(R Z6786 u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,Z6847,(R u65 Z24 65)⟩,⟨Z949,(R Z4771 u72 72),Z7729,Z949⟩,⟨Z1819,(R Z5606 u96 96),Z1819,Z1819⟩,⟨Z2647,(R Z6196 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3862,Z7015,(R u65 Z233 65)⟩,⟨(R u24 Z1087 24),(R Z4877 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2037,(R Z5768 u100 100),Z2037,Z2037⟩,⟨(R u113 Z2943 113),Z6416,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z492,Z4228,Z7160,Z492⟩,⟨(R u26 Z1298 26),Z5193,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 Z2176 108),Z5915,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3165 127),(R Z6543 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,(R Z4528 u96 96),Z7423,Z704⟩,⟨Z1499,(R Z5352 u96 96),Z1499,Z1499⟩,⟨Z2378,Z6072,Z2378,Z2378⟩,⟨Z3380,Z6707,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z6895,(R u1 Z41 1)⟩,⟨(R u24 Z975 24),(R Z4792 u72 72),Z7765,(R u24 Z975 24)⟩,⟨Z1892,(R (R Z5654 u96 96) u102 102),Z1892,Z1892⟩,⟨(R (R Z2697 u100 100) u114 114),(R Z6222 u82 82),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z3988 u72 72),(R Z7050 u82 82),(R (R Z295 u72 72) u102 102)⟩,⟨Z1174,Z5068,Z1174,Z1174⟩,⟨Z2053,(R Z5791 u102 102),Z2053,Z2053⟩,⟨Z3018,Z6447,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),Z4288,(R Z7215 u82 82),(R u79 Z555 79)⟩,⟨Z1363,Z5244,Z1363,Z1363⟩,⟨(R u108 Z2223 108),(R Z5964 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3237 63),(R Z6575 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4576 u100 100),Z7587,(R u15 Z727 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5374 u100 100),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2454,(R Z6103 u82 82),Z2454,Z2454⟩,⟨Z3496,Z6737,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,Z6937,(R u1 Z92 1)⟩,⟨Z1004,(R (R Z4827 u72 72) u96 96),(R Z7827 u104 104),Z1004⟩,⟨Z1931,(R (R Z5710 u96 96) u100 100),Z1931,Z1931⟩,⟨(R u118 Z2783 118),(R Z6268 u104 104),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z354,(R Z4030 u72 72),Z7107,Z354⟩,⟨(R u24 Z1193 24),Z5090,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2119,(R Z5812 u102 102),Z2119,Z2119⟩,⟨Z3082,Z6478,Z3082,Z3082⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4344,(R Z7242 u82 82),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u26 Z1395 26),(R Z5275 u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2295,(R Z6004 u104 104),Z2295,Z2295⟩,⟨(R u127 Z3259 127),Z6607,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4636,Z7644,(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5412,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2520 49),Z6132,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3574,(R Z6756 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z164,Z3774,(R Z6985 u104 104),Z164⟩,⟨Z1053,(R (R Z4856 u72 72) u96 96),Z1053,Z1053⟩,⟨Z2003,(R Z5739 u96 96),Z2003,Z2003⟩,⟨(R u127 Z2849 127),Z6328,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,Z7127,(R u65 Z434 65)⟩,⟨Z1277,(R Z5155 u100 100),Z1277,Z1277⟩,⟨Z2146,Z5850,Z2146,Z2146⟩,⟨(R u108 Z3113 108),(R Z6507 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4458,(R (R Z7277 u82 82) u104 104),(R u79 Z660 79)⟩,⟨Z1452,(R Z5317 u100 100),Z1452,Z1452⟩,⟨Z2347,Z6042,Z2347,Z2347⟩,⟨Z3317,(R Z6644 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4700,Z7675,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R Z5460 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2550 49),Z6159,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3633,Z6817,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R Z6856 u104 104),(R u65 Z28 65)⟩,⟨Z960,(R Z4776 u72 72),Z7740,Z960⟩,⟨Z1825,(R Z5615 u100 100),Z1825,Z1825⟩,⟨Z2666,(R Z6202 u82 82),Z2666,Z2666⟩⟩,⟨⟨Z244,Z3868,(R Z7021 u104 104),Z244⟩,⟨Z1110,(R Z4886 u72 72),Z1110,Z1110⟩,⟨Z2041,(R Z5774 u100 100),Z2041,Z2041⟩,⟨(R u113 Z2953 113),(R Z6422 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z503,Z4244,(R Z7176 u82 82),Z503⟩,⟨(R u26 Z1302 26),(R Z5198 u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2180,Z5930,Z2180,Z2180⟩,⟨(R u126 (R u118 Z3212 118) 126),Z6553,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨Z711,(R Z4538 u96 96),(R Z7437 u104 104),Z711⟩,⟨Z1503,Z5359,Z1503,Z1503⟩,⟨(R u126 Z2390 126),Z6079,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,Z6716,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3701,(R Z6905 u82 82),(R u1 Z45 1)⟩,⟨Z979,(R Z4797 u72 72),(R Z7776 u104 104),Z979⟩,⟨Z1897,(R Z5660 u96 96),Z1897,Z1897⟩,⟨(R u49 Z2717 49),(R Z6231 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4000 u72 72),Z7062,(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1180 u88 88),Z5075,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2084,(R Z5797 u102 102),Z2084,Z2084⟩,⟨(R u127 Z3045 127),Z6454,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4300,(R (R Z7220 u82 82) u104 104),(R u76 Z594 76)⟩,⟨Z1369,(R (R Z5258 u96 96) u100 100),Z1369,Z1369⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨(R u63 Z3247 63),Z6580,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4593 u102 102),Z7604,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5382 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2476 u44 44),Z6108,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3505,(R Z6741 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,Z6960,(R u65 Z116 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4836 u72 72),Z7841,(R (R Z1017 u82 82) u88 88)⟩,⟨Z1939,(R (R Z5715 u96 96) u100 100),Z1939,Z1939⟩,⟨Z2806,Z6291,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z365 24),(R Z4038 u72 72),(R Z7111 u104 104),(R u24 Z365 24)⟩,⟨(R u24 Z1197 24),(R Z5118 u102 102),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2128,Z5823,Z2128,Z2128⟩,⟨(R Z3095 u44 44),Z6484,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z618,Z4358,(R Z7248 u82 82),Z618⟩,⟨Z1401,(R Z5281 u102 102),Z1401,Z1401⟩,⟨Z2312,Z6016,Z2312,Z2312⟩,⟨(R u127 Z3263 127),Z6618,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4656,Z7649,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5437,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),Z6138,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3589,(R Z6763 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3800,Z6993,(R u76 Z175 76)⟩,⟨Z1064,(R (R Z4861 u72 72) u100 100),Z1064,Z1064⟩,⟨Z2022,(R Z5747 u96 96),Z2022,Z2022⟩,⟨Z2859,Z6339,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z4178,Z7131,(R u65 Z446 65)⟩,⟨(R Z1285 u90 90),(R Z5160 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2156,Z5857,Z2156,Z2156⟩,⟨(R u108 Z3117 108),Z6519,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z684,(R Z4476 u100 100),(R Z7291 u82 82),Z684⟩,⟨Z1473,Z5321,Z1473,Z1473⟩,⟨Z2352,Z6052,Z2352,Z2352⟩,⟨Z3324,Z6662,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4722,(R Z7690 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1785,(R Z5470 u100 100),Z1785,Z1785⟩,⟨(R u49 Z2597 49),Z6168,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3641,Z6823,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31891 ok31891)
