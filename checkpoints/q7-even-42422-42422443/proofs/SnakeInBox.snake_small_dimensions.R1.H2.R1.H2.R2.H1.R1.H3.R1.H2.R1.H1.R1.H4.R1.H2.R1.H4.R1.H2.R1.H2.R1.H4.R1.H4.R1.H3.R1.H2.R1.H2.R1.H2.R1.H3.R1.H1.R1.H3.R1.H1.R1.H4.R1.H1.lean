import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s36670 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 972858889278455828) (lf 57349)) (node (lf 1318945) (lf 1116999921649516590) (lf 1098993765584617552) (lf 1318945)) (node (lf 7047159889) (lf 927827292662120476) (lf 7047159889) (lf 7047159889)) (node (lf 8121098345) (lf 108858027065380) (lf 8121098345) (lf 8121098345))) (node (node (lf 92368641532038) (lf 3539273) (lf 103358120001572) (lf 92368641532038)) (node (lf 31339370061833) (lf 1008926174237950042) (lf 31339370061833) (lf 31339370061833)) (node (lf 12470512453668972421138) (lf 9150422825756193669166) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 111225898279995991730552880) (lf 1044940128856637490) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 3408249) (lf 972870983906623530) (lf 82209907429036952849072136)) (node (lf 32439284424723) (lf 8264979093723850162192) (lf 32439284424723) (lf 32439284424723)) (node (lf 103972048137830297584173080) (lf 1008919572671791182) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 113643749955257345633878072) (lf 990910671653404760) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1946378259) (lf 10939662360) (lf 945864778902454328) (lf 1946378259)) (node (lf 138001394393243) (lf 1008906378532012056) (lf 138001394393243) (lf 138001394393243)) (node (lf 106389051217826615441096736) (lf 891817738707189768) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056887) (lf 7305757404690416893960) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597575) (lf 3211559) (lf 7748479269057321205780) (lf 1597575)) (node (lf 303139) (lf 1116999922186387510) (lf 9003056064037875679324) (lf 303139)) (node (lf 14698504331) (lf 6715398561528040243240) (lf 14698504331) (lf 14698504331)) (node (lf 7181262891) (lf 860290894061338662) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3227987) (lf 118753162035236) (lf 13624500363)) (node (lf 90068884532267569981440010) (lf 756683904919994384) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6241853525) (lf 9150566940944269787182) (lf 6241853525) (lf 6241853525)) (node (lf 16309182643) (lf 129755190755384) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570256915) (lf 3408255) (lf 134148203675696) (lf 5570256915)) (node (lf 16443138197) (lf 8265105194513416765456) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357895706) (lf 1135020364117442638) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 630578717843881992) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 963859940924637212) (lf 1098993765584617528) (lf 33537050976269)) (node (lf 16980091067) (lf 117653516222488) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 666609717040283660) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 972852292208951304) (lf 2023663) (lf 2023663)))) (node (node (node (lf 172037) (lf 3277107) (lf 1044916484390387732) (lf 172037)) (node (lf 88859811120685952419553314) (lf 113260637093966) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197556295) (lf 8264979106917989695528) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441399517284) (lf 972882534281707562) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1187981) (lf 3195229) (lf 846767993437683750) (lf 1187981)) (node (lf 129754989936780) (lf 7600761199080276983824) (lf 129754989936780) (lf 129754989936780)) (node (lf 135804250415315) (lf 9150512902146787754038) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980582645) (lf 1004421477447696454) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944596496389) (lf 878301992559493136) (lf 120952453726256) (lf 15944596496389)) (node (lf 65424633159703) (lf 927827290380009496) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555816989) (lf 8265123247394833252438) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 846751500763168776) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 103914386137229) (lf 878304193193394216) (lf 1044938474622943292) (lf 103914386137229)) (node (lf 1441222253261226016) (lf 1135030259721961496) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1990819) (lf 1044940126306500620) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 76969572433932) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 972868784883023908) (lf 11208417415)) (node (lf 26940786663461) (lf 119859854393428) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965263) (lf 981877085260431400) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 6375997488) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3178861) (lf 1098969576328790054) (lf 11745222795)) (node (lf 131403384971431) (lf 7600842263873569800208) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510288983) (lf 927843783457488954) (lf 6510288983) (lf 6510288983)) (node (lf 16577880279) (lf 122610042732624) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 1134996725959720976) (lf 1099008059235991600) (lf 12282159239)) (node (lf 3825541145) (lf 1116985074618007576) (lf 3825541145) (lf 3825541145)) (node (lf 15101304989) (lf 1135043453861691504) (lf 15101304989) (lf 15101304989)) (node (lf 139105067049149) (lf 945830694041813000) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 188431) (lf 837765199141748782) (lf 7969939304621831503942) (lf 188431)) (node (lf 663623) (lf 8043564128240474112028) (lf 663623) (lf 663623)) (node (lf 7047274535) (lf 945860935041040404) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 846758097832935444) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 90119) (lf 3408159) (lf 1098959680723877908) (lf 90119)) (node (lf 6509830173) (lf 878304194132918326) (lf 1098997064119550032) (lf 6509830173)) (node (lf 12101532535098593296392) (lf 85769423847452) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 136904835915945) (lf 115461539381284) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812045835) (lf 3293515) (lf 118753161838628) (lf 1812045835)) (node (lf 89464347826477860678582280) (lf 1117012567442522202) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1089990970954113218) (lf 927837188266770478) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679251) (lf 105015977410616) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 3539321) (lf 9003001993354556440618) (lf 720655664502898824)) (node (lf 11289920815357025861650) (lf 7896134284241535614992) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136354476007638) (lf 8043744299713359953998) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956283625) (lf 1062968266563772504) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 756694358065217564) (lf 1062958370958917688) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 927843783054671896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 141302345474265) (lf 74773166686216) (lf 141302345474265) (lf 141302345474265)) (node (lf 1007711) (lf 8117414143935113560072) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335443) (lf 3195179) (lf 8707709960891962720276) (lf 1335443)) (node (lf 1368227) (lf 927848738104918074) (lf 1368227) (lf 1368227)) (node (lf 14832722061) (lf 783718701655769128) (lf 14832722061) (lf 14832722061)) (node (lf 15906726059) (lf 945860936248999974) (lf 15906726059) (lf 15906726059))) (node (node (lf 1206980094371930122) (lf 3424597) (lf 990907372917112868) (lf 1206980094371930122)) (node (lf 12550758539) (lf 927820693310210064) (lf 12550758539) (lf 12550758539)) (node (lf 64327403610133) (lf 9298167915131978907694) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415253) (lf 945860937725395004) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 3539327) (lf 1044938474622779440) (lf 12013707411)) (node (lf 134153036513428) (lf 9150566924451595370512) (lf 134153036513428) (lf 134153036513428)) (node (lf 138003542139083) (lf 117655261069396) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 666607514862911496) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 1008895937198424092) (lf 1098997064119550008) (lf 85835946946058649289785356)) (node (lf 2072765) (lf 136347495596056) (lf 2072765) (lf 2072765)) (node (lf 1925349) (lf 105012756086796) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 1098953083654373384) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 8560235087493820203028) (lf 10000375941)) (node (lf 96218610196615) (lf 981897979403911246) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 8043708250025619996712) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941739) (lf 1044928579018416170) (lf 1941739) (lf 1941739))) (node (node (lf 1171471) (lf 3318163) (lf 1062940778772693030) (lf 1171471)) (node (lf 26941189349415) (lf 702640714223419408) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116164807) (lf 1116992771199762486) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 1044957722384859206) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 927848735286345744) (lf 990907372917112880) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 1008892084880637976) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 1008923971792142422) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329235005) (lf 1044909887320260616) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6936696433977169445004) (lf 963877533915988008) (lf 8117540273311982485564) (lf 6936696433977169445004)) (node (lf 827477) (lf 6420223628153316507676) (lf 827477) (lf 827477)) (node (lf 7047258149) (lf 105013292859412) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 846753699786588172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3178821) (lf 3758489636) (lf 1122313)) (node (lf 31339370061863) (lf 10939662420) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843434513) (lf 9298167911833444024360) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 118753631862832) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3375473) (lf 846770192460939306) (lf 13892968591)) (node (lf 1071961176664227982) (lf 8264925050528321617936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973401625) (lf 1008908577555513402) (lf 5973401625) (lf 5973401625)) (node (lf 16577650871) (lf 129749620613200) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346069) (lf 107213658325016) (lf 1044932977064804402) (lf 48929945346069)) (node (lf 1531963) (lf 927837185984806936) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 12818571320) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 1062924286098276360) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 95668451049518) (lf 8707836089169320017990) (lf 1319067)) (node (lf 5973352519) (lf 9297942725255005323292) (lf 5973352519) (lf 5973352519)) (node (lf 6912794663) (lf 1044940126843371540) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 1044916484390027284) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 945837291111645204) (lf 1106053)) (node (lf 270353) (lf 107214598209590) (lf 1099008059235991632) (lf 270353)) (node (lf 1486237360290619402) (lf 8265105201110486532124) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 128108541542568) (lf 120959097602084) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9597722763) (lf 3440975) (lf 134148203675684) (lf 9597722763)) (node (lf 127554691580040) (lf 123158389456992) (lf 127554691580040) (lf 127554691580040)) (node (lf 5973385299) (lf 95665028497454) (lf 5973385299) (lf 5973385299)) (node (lf 16577896691) (lf 115455096930360) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170760) (lf 3391869) (lf 108856349229104) (lf 87970662170760)) (node (lf 12550824083) (lf 9150512881256066826256) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 9298122896727891165262) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 1044956066809110620) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698127515) (lf 819744752848519196) (lf 115454224498744) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1116994970222805016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714764448) (lf 1004421473286946824) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093889000144529899614) (lf 891787498379329544) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 872488965) (lf 3359023) (lf 8560181044298291658772) (lf 872488965)) (node (lf 1315106069458231330) (lf 963877535123947578) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 14765605004) (lf 819747496795750440) (lf 14765605004) (lf 14765605004)) (node (lf 16846250155) (lf 1044940128051331110) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940491) (lf 3490135) (lf 1098999263142838308) (lf 9731940491)) (node (lf 8633913991695749628042) (lf 1008885487810838544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852433429) (lf 837769591886659638) (lf 7852433429) (lf 7852433429)) (node (lf 13724936103172250681428) (lf 1044938474623066172) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12013756563) (lf 107212047581200) (lf 972886377069330480) (lf 12013756563)) (node (lf 1499191) (lf 9298167898639304491024) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1117012562409111636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 666607517010395144) (lf 16846250203) (lf 16846250203))) (node (node (lf 86322065875085) (lf 1116999920441557020) (lf 1099005860212703288) (lf 86322065875085)) (node (lf 1564847) (lf 117655261069336) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 891789698409218060) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 8707836055084459556872) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 8560280123490093989908) (lf 2617434119)) (node (lf 100617059360903) (lf 113260637323342) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717199) (lf 963862685006069800) (lf 131405532717199) (lf 131405532717199)) (node (lf 2072813) (lf 105015306240048) (lf 2072813) (lf 2072813))) (node (node (lf 5301739535) (lf 3473761) (lf 1062940778772758566) (lf 5301739535)) (node (lf 25841409253391) (lf 6862945479326081286160) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571222) (lf 9298122883533751631926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896951) (lf 972888583004946506) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537312389) (lf 963877532305375248) (lf 990910671452045360) (lf 10537312389)) (node (lf 1107989974220161190) (lf 783718697226534936) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12839492374438441861204) (lf 1008926170815397978) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 765686707202113544) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414155484147122316) (lf 92369916395560) (lf 7748542346939895201862) (lf 8117414155484147122316)) (node (lf 12027736550504854511622) (lf 756690504942682140) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 958565) (lf 860280997248581652) (lf 958565) (lf 958565)) (node (lf 3252619) (lf 891789697402585100) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1677860873) (lf 3293509) (lf 5369102372) (lf 1677860873)) (node (lf 57728185999399) (lf 981902379597906006) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192721) (lf 819750795330633774) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 134148203995184) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175837705) (lf 3506545) (lf 8117369126630537445418) (lf 26939175837705)) (node (lf 7583703087) (lf 6863008529720864587792) (lf 7583703087) (lf 7583703087)) (node (lf 53332287332377) (lf 8265105217603160948794) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528306077753) (lf 972892974609006674) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48932092846089) (lf 107214866432024) (lf 891816085010481208) (lf 48932092846089)) (node (lf 11584825526706189451290) (lf 1008901980485435416) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 778319) (lf 127556167467103) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 891787497708126216) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269911) (lf 981891932828155950) (lf 9003056051943247773766) (lf 1269911)) (node (lf 5973270537) (lf 9150404801462079504412) (lf 5973270537) (lf 5973270537)) (node (lf 15638257831) (lf 1098959680724262932) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 7748380189865518874644) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 1098959680723943444) (lf 1597573)) (node (lf 15100813469) (lf 1008906383028650038) (lf 9003056058540317540434) (lf 15100813469)) (node (lf 14698537163) (lf 9298140883638609985564) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 134153237332004) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3211601) (lf 1044943972181000228) (lf 11476787339)) (node (lf 1400875) (lf 138549404860528) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 963865985285799982) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 120959097602104) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812111379) (lf 3506557) (lf 118753161838640) (lf 1812111379)) (node (lf 133603213598867) (lf 79172354080784) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694859) (lf 1008919573745631310) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410180968664) (lf 1099005865245966440) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14698111115) (lf 927831143905607708) (lf 134148203872312) (lf 14698111115)) (node (lf 68723570860061) (lf 1008919572671741976) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 1044957718224109576) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 8560181037701221892104) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 9002920916466635718676) (lf 1409392645)) (node (lf 1368103) (lf 1008913531397734458) (lf 1368103) (lf 1368103)) (node (lf 15839494284) (lf 9150404808059149271080) (lf 15839494284) (lf 15839494284)) (node (lf 68727060930667) (lf 860285396771553322) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731940485) (lf 3391835) (lf 765703199876530214) (lf 9731940485)) (node (lf 15906349197) (lf 6198808649475800924176) (lf 15906349197) (lf 15906349197)) (node (lf 103367511432038939215151126) (lf 9150422830154240180278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028083) (lf 108858027147334) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 878294295977984016) (lf 972888576092618800) (lf 1220629)) (node (lf 65424767508519) (lf 756690501989793816) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 1135030259721961556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 9002677715489687502856) (lf 2072701) (lf 2072701))) (node (node (lf 88521223348365) (lf 878297596123529256) (lf 8560181066288524214332) (lf 88521223348365)) (node (lf 1441184869865881632) (lf 1117012562409111576) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1990891) (lf 945832893937762316) (lf 1990891) (lf 1990891)) (node (lf 1056889) (lf 666609713080860684) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 91262686642212) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 1135020368882270286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998050958) (lf 1134999473396285480) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449960527) (lf 108864469516336) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956875) (lf 3162467) (lf 8707709970787567370278) (lf 9731956875)) (node (lf 11142328842871013457934) (lf 9150341744470226436112) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 53332287348821) (lf 9150593966940080570422) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130803) (lf 1098989367538212938) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 1008913528579162128) (lf 1062970465587003440) (lf 5838675991)) (node (lf 3825655849) (lf 92364614205464) (lf 3825655849) (lf 3825655849)) (node (lf 123709890977949) (lf 1135026961187209306) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245805) (lf 74770549178376) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778273) (lf 1135014319756378152) (lf 990900775847329862) (lf 778273)) (node (lf 963883583311200390) (lf 6715398554930970476572) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443580645) (lf 860290892853379092) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 8117513225325939146764) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92918464454789) (lf 3227975) (lf 127550328537124) (lf 92918464454789)) (node (lf 57727649128485) (lf 117660831318102) (lf 57727649128485) (lf 57727649128485)) (node (lf 12470512453668972429395) (lf 9297978763947629002798) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 62129454063665) (lf 945860937054306354) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82208726765350394861289480) (lf 3277173) (lf 990885382684344362) (lf 82208726765350394861289480)) (node (lf 62125695639569) (lf 819734304535265296) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120967257) (lf 9298167921729048674362) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950943288) (lf 1062964968028889170) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252196339615170568) (lf 117660831105048) (lf 1044938474622779448) (lf 84628054252196339615170568)) (node (lf 103916399648939) (lf 837769590141796376) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 860278797419986952) (lf 1827023) (lf 1827023)) (node (lf 9445872513899808129212) (lf 990866690986672136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237135) (lf 95665028186147) (lf 7969939306820854759498) (lf 1237135)) (node (lf 663561) (lf 837755300114546716) (lf 663561) (lf 663561)) (node (lf 16577781927) (lf 105015306240036) (lf 16577781927) (lf 16577781927)) (node (lf 3473689) (lf 81367618945044) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 990873288056373268) (lf 90117)) (node (lf 2214830105) (lf 1135002774548742190) (lf 990910671452045392) (lf 2214830105)) (node (lf 5973352457) (lf 9150512887853136592924) (lf 5973352457) (lf 5973352457)) (node (lf 7584161833) (lf 111063492804644) (lf 7584161833) (lf 7584161833))) (node (node (lf 92368641532036) (lf 3162443) (lf 108856349229092) (lf 92368641532036)) (node (lf 57728186064937) (lf 1008926176385433690) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605361377491) (lf 9297996778346138517550) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 1044932977064927282) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 1044928579018293290) (lf 82209907429036952849055752)) (node (lf 11289668611578869858322) (lf 837748703044780048) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136904298930391) (lf 113257214541902) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554793) (lf 1044953867785855064) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 13087146008) (lf 972886377069330488) (lf 3959660571)) (node (lf 102816351084699) (lf 100063074762776) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537184) (lf 891787499385962504) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 846751502105542664) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1204363) (lf 3309863) (lf 7969840197942238478356) (lf 1204363)) (node (lf 319523) (lf 1135007172595253302) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 783718699776720936) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 891817740720455718) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 127550328799268) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 783705503086870544) (lf 12550791339) (lf 12550791339)) (node (lf 51133264076821) (lf 9298140893534214635566) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056519836713138) (lf 134153237332024) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 3441023) (lf 103359462211632) (lf 5570453523)) (node (lf 16443220117) (lf 963849492611383312) (lf 16443220117) (lf 16443220117)) (node (lf 121510733439179) (lf 9298276019115222040654) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 630578718380752904) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 963877533110681628) (lf 990910671452045368) (lf 51129237020685)) (node (lf 12685107357) (lf 119852807913496) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 105012755988492) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 990866690986868744) (lf 2023615) (lf 2023615)))) (node (node (node (lf 303109) (lf 3326259) (lf 1098959680724140052) (lf 303109)) (node (lf 88859811084653856798556166) (lf 113262784577614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556239) (lf 837761897184313384) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639378441600868452) (lf 972870984376451114) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537246853) (lf 3244381) (lf 91264834207782) (lf 10537246853)) (node (lf 129754989936780) (lf 702640712344371216) (lf 129754989936780) (lf 129754989936780)) (node (lf 119311441748119) (lf 981884780365381686) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114405) (lf 990900776048754758) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190542357) (lf 837759150552727568) (lf 127550328799280) (lf 46731190542357)) (node (lf 11437512781245968695318) (lf 85767544340504) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725718605909) (lf 981902374027870294) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558125) (lf 891787497707962376) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572181645) (lf 927848736896958504) (lf 1062952873400860732) (lf 121506572181645)) (node (lf 1630403) (lf 136347495825432) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1044912086343999500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 76971183046668) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 1044926379994693668) (lf 13355901063)) (node (lf 31338833174565) (lf 123151745450019) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465169) (lf 9150566937645734903848) (lf 5436465169) (lf 5436465169)) (node (lf 16040943791) (lf 115461539381296) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3244397) (lf 9002956955159259398182) (lf 13892706443)) (node (lf 855780147877691534) (lf 783705505637187600) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769431) (lf 7896134307331279798330) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 120952655151184) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 1135014318145765392) (lf 846774591849726002) (lf 14429642887)) (node (lf 8120639529) (lf 1134999473395925016) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 105012756471820) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 972852292208689160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778263) (lf 878304193596047406) (lf 9002956972751445442630) (lf 778263)) (node (lf 729159) (lf 8264925057125391384604) (lf 729159) (lf 729159)) (node (lf 7449927719) (lf 945837291984273428) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 81369229459476) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 846758097833099284) (lf 155655)) (node (lf 2214797329) (lf 927841589735833654) (lf 1062970465587003472) (lf 2214797329)) (node (lf 1663051) (lf 1116978477548601372) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 115455096930340) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885787659) (lf 3342667) (lf 120952453529636) (lf 2885787659)) (node (lf 128104447402121) (lf 1135026963804553306) (lf 128104447402121) (lf 128104447402121)) (node (lf 981902380672499858) (lf 963865983540953134) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679219) (lf 108858027065400) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 3187075) (lf 846774590507466800) (lf 720655664502898824)) (node (lf 12550856883) (lf 8043708236831480463376) (lf 12550856883) (lf 12550856883)) (node (lf 16644776150) (lf 8265105228598277226574) (lf 16644776150) (lf 16644776150)) (node (lf 141303956283609) (lf 1098997069152944216) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361555) (lf 878294296783290396) (lf 1098987168514752568) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 102260219002904) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890961569) (lf 122604673957896) (lf 123709890961569) (lf 123709890961569)) (node (lf 974959) (lf 8560136001704948105224) (lf 974959) (lf 974959)))) (node (node (node (lf 1597587) (lf 3244331) (lf 891794095449096212) (lf 1597587)) (node (lf 1400995) (lf 102265520816186) (lf 1400995) (lf 1400995)) (node (lf 15906463885) (lf 9150368779262130241576) (lf 15906463885) (lf 15906463885)) (node (lf 16040943819) (lf 972882534013272102) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206980094170578948) (lf 3359063) (lf 1098993765584617508) (lf 1206980094170578948)) (node (lf 15772115115) (lf 79170474541072) (lf 15772115115) (lf 15772115115)) (node (lf 7852499029) (lf 1116988373153480750) (lf 7852499029) (lf 7852499029)) (node (lf 68727597867109) (lf 945859282216828988) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161191059) (lf 13086916643) (lf 1062952873400696880) (lf 14161191059)) (node (lf 16376021140) (lf 9298140877041540218896) (lf 16376021140) (lf 16376021140)) (node (lf 121510733373595) (lf 1117010363385823316) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 666607515399782408) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 1008913529384468508) (lf 1062970465587003448) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 138546787287064) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 860285394758287372) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 7969939270536971042824) (lf 2105473) (lf 2105473)))) (node (node (node (lf 81373256810629) (lf 3211577) (lf 9002956945263654748180) (lf 81373256810629)) (node (lf 127005338443943) (lf 981897981551394894) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 8265069178910537269288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484325) (lf 1062954526829281322) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973579) (lf 3375457) (lf 91264834273318) (lf 1140973579)) (node (lf 26941189349391) (lf 9297861653864642740240) (lf 26941189349391) (lf 26941189349391)) (node (lf 118211661586583) (lf 1135007169977679926) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 1062958370959122502) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 89619862028304) (lf 1044950569250865200) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 85769423388696) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 9150593984532266614870) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 747672308155727880) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117288054694580748428) (lf 981877088682983464) (lf 8560262131081817030716) (lf 8117288054694580748428)) (node (lf 178127595274244) (lf 6715371533333206204444) (lf 178127595274244) (lf 178127595274244)) (node (lf 7852630117) (lf 81370236092436) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 891789696731381772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1677795335) (lf 3195205) (lf 103358119936036) (lf 1677795335)) (node (lf 26940786663433) (lf 13087146068) (lf 26940786663433) (lf 26940786663433)) (node (lf 7584096337) (lf 1116985074618597416) (lf 7584096337) (lf 7584096337)) (node (lf 1076488969238724782) (lf 120959097602096) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7600842263877932630150) (lf 3441009) (lf 93463857463338) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 783705507516235792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426882073) (lf 102262098264122) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 134153237332048) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 95668450738200) (lf 1098976173398556722) (lf 31337759285257)) (node (lf 33539064487979) (lf 95663149137944) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 115461539487826) (lf 794719) (lf 794719)) (node (lf 141304224522429) (lf 1098953083654111240) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319063) (lf 107214061338670) (lf 9002983994349209714758) (lf 1319063)) (node (lf 7047094343) (lf 819740899725983772) (lf 7047094343) (lf 7047094343)) (node (lf 16040927463) (lf 1044916484390510612) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 1098959680723779604) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 972858889278521364) (lf 1138821)) (node (lf 6509830161) (lf 963877534855512118) (lf 8560262143176444936274) (lf 6509830161)) (node (lf 1486246156383641610) (lf 8265123215508996046876) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1117020816129425576) (lf 127556167467044) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10403029131) (lf 3457359) (lf 1044938474622779428) (lf 10403029131)) (node (lf 127554691580040) (lf 1135030262339436640) (lf 127554691580040) (lf 127554691580040)) (node (lf 48933972369429) (lf 1116988373153251374) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 118760074313784) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662154376) (lf 3416479) (lf 111055640920112) (lf 87970662154376)) (node (lf 16308986035) (lf 9298086833846011674640) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278219) (lf 8265123242996786741326) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284696) (lf 1098999268176199772) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627475) (lf 878301993364799516) (lf 118753162035256) (lf 12550627475)) (node (lf 1548349) (lf 113255335444504) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005191840) (lf 990896930509520904) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105595) (lf 7748524298456525225992) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409359877) (lf 3440943) (lf 9002902902068126203924) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 981886984287633466) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15839346828) (lf 7896026211044618059816) (lf 15839346828) (lf 15839346828)) (node (lf 15772246187) (lf 1098983323579875366) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940491) (lf 3211609) (lf 1062977062656868388) (lf 9731940491)) (node (lf 12684976269) (lf 79172353589264) (lf 12684976269) (lf 12684976269)) (node (lf 102762974726248130400632852) (lf 7896044233139708969014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724918087124272316500) (lf 1098983325056270396) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161240211) (lf 734172510832263184) (lf 1044943972181000240) (lf 14161240211)) (node (lf 31339772796967) (lf 1116971880479064080) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 1135026961187029076) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 7748299118475156291592) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 1134996726765027356) (lf 1099008059235991608) (lf 103914386186389)) (node (lf 4094107697) (lf 1117010363385823256) (lf 4094107697) (lf 4094107697)) (node (lf 1990887) (lf 909832137485139980) (lf 1990887) (lf 1990887)) (node (lf 1056893) (lf 9002983960264349253640) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 9003001981259928535060) (lf 4765048839)) (node (lf 127005875364007) (lf 113262784806990) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 1008898681950863400) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 12818251824) (lf 1957999) (lf 1957999))) (node (node (lf 5301723147) (lf 3490145) (lf 7453331373773036159014) (lf 5301723147)) (node (lf 61026049810471) (lf 756683907872915472) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061472918) (lf 8265123229802647207990) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 972888576562495562) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771907383428) (lf 981874338628845584) (lf 1044953867785797680) (lf 85771907383428)) (node (lf 1107989974220161174) (lf 819747494782369816) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12839366271999406669852) (lf 9150593986731289870426) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672121417788) (lf 7305676339897124077576) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615890572) (lf 107213658914856) (lf 9002920943954426413126) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 8264898035527627112476) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 105013292957716) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 7969885229540465754124) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751602697) (lf 3342661) (lf 115454224236580) (lf 2751602697)) (node (lf 57727112241161) (lf 1008923975214694486) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078771728) (lf 8264961095818015064110) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695729) (lf 105015306289202) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361882121) (lf 3539313) (lf 891806189405798442) (lf 44531361882121)) (node (lf 62125695688721) (lf 7600878292670588829712) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120901717) (lf 981886980865081402) (lf 8120901717) (lf 8120901717)) (node (lf 66528305946681) (lf 990907379560972370) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84626873552489231146975240) (lf 113262784528408) (lf 103359462211640) (lf 84626873552489231146975240)) (node (lf 11585104750433446281258) (lf 95665028186136) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1843423) (lf 134153237332063) (lf 1843423) (lf 1843423)) (node (lf 139104127525053) (lf 74772159856648) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269903) (lf 1008901980485435427) (lf 972888576092667978) (lf 1269903)) (node (lf 7047012361) (lf 9297978754052024352796) (lf 7047012361) (lf 7047012361)) (node (lf 16040911047) (lf 105014500835364) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 9002758786880050085908) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 7305757411287486660628) (lf 1138823)) (node (lf 15100813457) (lf 1008913531129298998) (lf 9003002018643323879512) (lf 15100813457)) (node (lf 15772278987) (lf 1008892085954936860) (lf 15772278987) (lf 15772278987)) (node (lf 8255283307) (lf 134148203995172) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624270987) (lf 3293521) (lf 111056043720740) (lf 13624270987)) (node (lf 32438747488267) (lf 138551552344176) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852433491) (lf 9150548926545760272430) (lf 7852433491) (lf 7852433491)) (node (lf 16577880243) (lf 120952655151160) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 3539325) (lf 120952453529648) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 1116971880478834704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033349713947) (lf 9150593980134220103758) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 1099005860212703327) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 927848736091652124) (lf 972892974139195448) (lf 14698373275)) (node (lf 8389107741) (lf 113257214492696) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 1062924286098661384) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 8707754990291166740488) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 945837291111841812) (lf 2483134469)) (node (lf 30239724216359) (lf 102265521045562) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 9297978760649094119464) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 105014769418282) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940485) (lf 3473755) (lf 6936741474914936373286) (lf 9731940485)) (node (lf 12617859212) (lf 6420169578360718196752) (lf 12617859212) (lf 12617859212)) (node (lf 103367511432038939215052822) (lf 7896134305132256542774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114419) (lf 122608834707526) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944596496403) (lf 783715955024183312) (lf 1098989367538040880) (lf 15944596496403)) (node (lf 30239992635415) (lf 783712100156669976) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 136347495825492) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 747672307484622856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914654638229) (lf 819747502097350696) (lf 7969903270327254335548) (lf 103914654638229)) (node (lf 1441222253529727024) (lf 1135026961187029016) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1925315) (lf 972882532268441612) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 6936642381429482881036) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 91263223513124) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 117658683621460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998018190) (lf 8265105207707556298792) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449927759) (lf 108858027065392) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956871) (lf 3309923) (lf 972868784883367974) (lf 9731956871)) (node (lf 11142328842871013425166) (lf 9297915697060171284496) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 5973401685) (lf 1116992771199991862) (lf 5973401685) (lf 5973401685)) (node (lf 16712130791) (lf 115455096930384) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 89619862257680) (lf 1098999263142838320) (lf 5838921751)) (node (lf 3825655833) (lf 963862685005709336) (lf 3825655833) (lf 3825655833)) (node (lf 16980353243) (lf 9298276025712291807322) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 846751500763267080) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221207) (lf 819750800632234030) (lf 1044943972181082182) (lf 221207)) (node (lf 1035941177349128326) (lf 6862972507520915324956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443613413) (lf 891794096455729172) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 9003001976861882023948) (lf 3244301) (lf 3244301)))) (node (node (node (lf 756683911430455428) (lf 3375433) (lf 129749620228132) (lf 756683911430455428)) (node (lf 31338833158153) (lf 1117010368419266646) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470404365078758055954) (lf 837765193840148526) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 111225898279995991999184976) (lf 972882534818578482) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82209907356971112272592904) (lf 3309941) (lf 846770193803214890) (lf 82209907356971112272592904)) (node (lf 7583703057) (lf 9150404794865009737744) (lf 7583703057) (lf 7583703057)) (node (lf 6510288921) (lf 1135009369001164858) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955258445950812216) (lf 1098993770618060882) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210760) (lf 119859854393368) (lf 1062952873400696888) (lf 84628054252200188107210760)) (node (lf 103916399648923) (lf 927841584031383576) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 105012487651336) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 1044909887320424456) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564823) (lf 95668451278894) (lf 9002983996548232970314) (lf 1564823)) (node (lf 860249) (lf 7896134290838605381660) (lf 860249) (lf 860249)) (node (lf 15503777959) (lf 12818251812) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 846758097833033748) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 1044916484390125588) (lf 155653)) (node (lf 2214830097) (lf 1135014320159031342) (lf 1044953867785797712) (lf 2214830097)) (node (lf 7047094281) (lf 981870486714220572) (lf 7047094281) (lf 7047094281)) (node (lf 8121032745) (lf 111057050353700) (lf 8121032745) (lf 8121032745))) (node (node (lf 1138699) (lf 3244363) (lf 5369167908) (lf 1138699)) (node (lf 57727649128457) (lf 119857707090010) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410953375891) (lf 927837186387722286) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986913395) (lf 1062954527366152242) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724190736521) (lf 3449251) (lf 1062942977796210730) (lf 79724190736521)) (node (lf 11289920815357227327522) (lf 9297996761853464100880) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 136354476007638) (lf 1117005965339295822) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775554777) (lf 1044957723592818776) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107144219) (lf 136352529055768) (lf 990900775847247928) (lf 6107144219)) (node (lf 138001260109995) (lf 1116992771199516696) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095471648) (lf 1004411577682149384) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007735) (lf 7748479262460251439112) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3424553) (lf 8117414150532183326740) (lf 1335435)) (node (lf 352291) (lf 1135014320695902262) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 7895990182247599030312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 105014501179430) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3293523) (lf 129749620490276) (lf 1155085)) (node (lf 11745452171) (lf 819734300642705424) (lf 11745452171) (lf 11745452171)) (node (lf 7852466261) (lf 1008901981559586862) (lf 7852466261) (lf 7852466261)) (node (lf 2007157) (lf 134148203995192) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 3473791) (lf 972880879511109680) (lf 10134659219)) (node (lf 12617924756) (lf 8265123208911926280208) (lf 12617924756) (lf 12617924756)) (node (lf 138003542139091) (lf 981902372551442516) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 7969624018563054534664) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 981874339434151964) (lf 1044953867785797688) (lf 51131384569877)) (node (lf 16980091067) (lf 123151745450008) (lf 16980091067) (lf 16980091067)) (node (lf 13060808272824844976162) (lf 76972189581324) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 1958111) (lf 1044909887320621064) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 7969939277134040809492) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 963883580894396494) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465414) (lf 9297996775047603634216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484331) (lf 990896932791222314) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155205) (lf 3277149) (lf 972868784883105830) (lf 1155205)) (node (lf 15839232140) (lf 8043483056850111528976) (lf 15839232140) (lf 15839232140)) (node (lf 135804250415303) (lf 1008906378532257846) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 1044943978019749958) (lf 16980549861) (lf 16980549861))) (node (node (lf 46730922074117) (lf 878304191582781456) (lf 129749620490288) (lf 46730922074117)) (node (lf 11437512781245968597014) (lf 963856087935844376) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 51133398294557) (lf 9150566962934502342742) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 74772159692808) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730837) (lf 107213658685480) (lf 1098981670956695612) (lf 121508719730837)) (node (lf 1663171) (lf 138546787516440) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1098983321835044876) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 972854491231944716) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 93461709930532) (lf 13356032135)) (node (lf 22542605918217) (lf 123156241842260) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 1008898683024703528) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 115455096930352) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3342701) (lf 8560262118987189125158) (lf 11745222791)) (node (lf 1071961176664260774) (lf 7895990169053459496976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348761) (lf 8265069188806141919290) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 127556167467088) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 107212852920344) (lf 891810588123512882) (lf 14429905047)) (node (lf 8120639513) (lf 819750793317302296) (lf 8120639513) (lf 8120639513)) (node (lf 16980353181) (lf 105013293342740) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719069) (lf 990866690986606600) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778255) (lf 927837191689322542) (lf 8117540278809540624454) (lf 778255)) (node (lf 860231) (lf 783712104586002460) (lf 860231) (lf 860231)) (node (lf 7986798663) (lf 972882532805312532) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 945837291111481364) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155659) (lf 3473695) (lf 891794094777892884) (lf 155659)) (node (lf 270361) (lf 927848737836482614) (lf 1098999263142838352) (lf 270361)) (node (lf 58829979639883) (lf 1134992876326518812) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093924) (lf 118760074313764) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5033271307) (lf 3359055) (lf 127550328602660) (lf 5033271307)) (node (lf 11342758024) (lf 1135026965952036954) (lf 11342758024) (lf 11342758024)) (node (lf 1089988771729391762) (lf 981880382318870574) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896947) (lf 6375997496) (lf 7986896947) (lf 7986896947))) (node (node (lf 79724123619464) (lf 3219847) (lf 97861903990832) (lf 79724123619464)) (node (lf 12282388627) (lf 8265069165716397735952) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007638) (lf 963883577471844430) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641238745) (lf 1098997064119607384) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537361547) (lf 783715955829489692) (lf 111056043720760) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 981886979388424216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345441441) (lf 945830694914506760) (lf 141302345441441) (lf 141302345441441)) (node (lf 974943) (lf 9002857859474782650376) (lf 974943) (lf 974943)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 7748524305053594992660) (lf 7158066364012550996100)) (node (lf 1466531) (lf 107214866645050) (lf 1466531) (lf 1466531)) (node (lf 15906611341) (lf 9297942731852075089960) (lf 15906611341) (lf 15906611341)) (node (lf 16040943787) (lf 972868785353195558) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206980094371930116) (lf 3408215) (lf 1044953867785797668) (lf 1206980094371930116)) (node (lf 15771984011) (lf 963849490866044944) (lf 15771984011) (lf 15771984011)) (node (lf 6241820693) (lf 1135002771931398190) (lf 6241820693) (lf 6241820693)) (node (lf 68727597867093) (lf 972882535489667132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 123158389325859) (lf 1098981670956531760) (lf 12013723795)) (node (lf 134153036513428) (lf 1008885488885170192) (lf 134153036513428) (lf 134153036513428)) (node (lf 138003542139035) (lf 1008926169741606996) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315739) (lf 6936642379230459625480) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 89620667564060) (lf 1098999263142838328) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 981902372551442456) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 105012756152332) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 9002956938666584981512) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3277113) (lf 8117540251321749930004) (lf 1105927)) (node (lf 100616656707719) (lf 1008919577168183374) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717255) (lf 927833889731887144) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 1098983323848310826) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973575) (lf 3408225) (lf 972868784883171366) (lf 1140973575)) (node (lf 61026184060971) (lf 6420223621556246741008) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798002144061571270) (lf 8265105215404137693238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 1098987168514957382) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046451145187332) (lf 107212048072720) (lf 1062964968028782640) (lf 10182981046451145187332)) (node (lf 135801968320663) (lf 1116978477548142616) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057693) (lf 9298167937122211463254) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 747672308692598792) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615939732) (lf 981891932425502760) (lf 8560280145480326545468) (lf 8117414157133615939732)) (node (lf 1630279) (lf 6862945485923151052828) (lf 1630279) (lf 1630279)) (node (lf 893029) (lf 860278798225293332) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 76971183112204) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1140924421) (lf 3227973) (lf 108856349163556) (lf 1140924421)) (node (lf 57727649128487) (lf 136352529055828) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223377) (lf 1134999473396514856) (lf 6510223377) (lf 6510223377)) (node (lf 62129856946281) (lf 127556167467056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 3457393) (lf 972870983906361386) (lf 1187857)) (node (lf 3288719401) (lf 9150368766067990708240) (lf 3288719401) (lf 3288719401)) (node (lf 6510288981) (lf 1135009369000935482) (lf 6510288981) (lf 6510288981)) (node (lf 66528440295481) (lf 134148203995216) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 48929945329673) (lf 107214061027352) (lf 8560235103986494619698) (lf 48929945329673)) (node (lf 32439015923739) (lf 963865983540641816) (lf 32439015923739) (lf 32439015923739)) (node (lf 778331) (lf 118760074371160) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 9002812823478508863496) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319055) (lf 963877534318641198) (lf 8560280150977884684358) (lf 1319055)) (node (lf 5436399625) (lf 7896026204447548293148) (lf 5436399625) (lf 5436399625)) (node (lf 16577798375) (lf 1062954525352886292) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 6936723450620822208532) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 990873288056438804) (lf 1204357)) (node (lf 794657) (lf 981884785264377910) (lf 9002984000946279481426) (lf 794657)) (node (lf 1486246157188947978) (lf 981870488190664732) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 136355080093864) (lf 129755190755364) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 11476770955) (lf 3490127) (lf 108857020432420) (lf 11476770955)) (node (lf 127554691580040) (lf 1135030264486920288) (lf 127554691580040) (lf 127554691580040)) (node (lf 6241820755) (lf 1135002771931168814) (lf 6241820755) (lf 6241820755)) (node (lf 16443662547) (lf 118753631862840) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 3441021) (lf 5369167920) (lf 1204243)) (node (lf 16308920467) (lf 981863889644453904) (lf 16308920467) (lf 16308920467)) (node (lf 67626206978123) (lf 9150566958536455831630) (lf 67626206978123) (lf 67626206978123)) (node (lf 1121531563521933528) (lf 1098999263142862940) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14698111123) (lf 837759151358033948) (lf 127550328799288) (lf 14698111123)) (node (lf 4094124061) (lf 963883575726948376) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564941984) (lf 990866691188293640) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 7969885227341442498568) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 7748542319452104507412) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 981891933633462330) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129757137682572) (lf 8264961092519480180776) (lf 129757137682572) (lf 129757137682572)) (node (lf 9224444023324234301610) (lf 1098969576328912934) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246859) (lf 3277145) (lf 1099005860212703268) (lf 10537246859)) (node (lf 15906349227) (lf 1116971880478343184) (lf 15906349227) (lf 15906349227)) (node (lf 1761367) (lf 8043618185729653817398) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798484) (lf 909835982755938374) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161436819) (lf 878287698908119056) (lf 1098987168514752560) (lf 14161436819)) (node (lf 31339772796951) (lf 1134986279256981520) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 123152819290196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 7969660047360073564168) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230805) (lf 1135014318951071772) (lf 891816085681651772) (lf 121506572230805)) (node (lf 3825606689) (lf 1008926169741606936) (lf 3825606689) (lf 3825606689)) (node (lf 1892547) (lf 76972189941772) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 8707908112678497615880) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 9003056024455457079316) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 1117005968225271886) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998051014) (lf 92366493614120) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 105015977410608) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723143) (lf 3514795) (lf 846767994779959334) (lf 5301723143)) (node (lf 11142049619144025096206) (lf 8264898028930557345808) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 9076798001593970114710) (lf 9150566945342316298294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 1044946177043005514) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 981891930814890000) (lf 1062968266563715120) (lf 1237015)) (node (lf 1107989974220062870) (lf 837761893560287256) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305051) (lf 9298167939321234718810) (lf 15101305051) (lf 15101305051)) (node (lf 114852565098911132447113276) (lf 765686708812726280) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 270359) (lf 1116999921246863400) (lf 945864778902536262) (lf 270359)) (node (lf 118211393151111) (lf 756690506821730332) (lf 118211393151111) (lf 118211393151111)) (node (lf 827429) (lf 860285395295158292) (lf 827429) (lf 827429)) (node (lf 3293443) (lf 972854491232206860) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2751668233) (lf 3162439) (lf 118753161773092) (lf 2751668233)) (node (lf 31339370061861) (lf 1008923977362178134) (lf 31339370061861) (lf 31339370061861)) (node (lf 1728595) (lf 819750797209681966) (lf 1728595) (lf 1728595)) (node (lf 70926084186161) (lf 860290894866645042) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 44533509398541) (lf 3178869) (lf 93463857528874) (lf 44533509398541)) (node (lf 3288670225) (lf 819734302656217104) (lf 3288670225) (lf 3288670225)) (node (lf 5973385241) (lf 9150566947541339553850) (lf 5973385241) (lf 5973385241)) (node (lf 66527500640313) (lf 990907373118521426) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054144109948558278664) (lf 13086916632) (lf 972880879511109688) (lf 84628054144109948558278664)) (node (lf 11585104750433446281242) (lf 1116988373152940056) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1827035) (lf 105012487553032) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 945830694041878536) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564827) (lf 1008901984982138926) (lf 1062960569982255178) (lf 1564827)) (node (lf 729169) (lf 837755298235498524) (lf 729169) (lf 729169)) (node (lf 16040911015) (lf 105014769303588) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 765693305882492948) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 7453331363877431509012) (lf 1204359)) (node (lf 123156108116112) (lf 100066497790006) (lf 8707908156658962727000) (lf 123156108116112)) (node (lf 13893197963) (lf 9298167905236374257692) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 105014500917286) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 3162451) (lf 972888576092618788) (lf 11476885643)) (node (lf 10994736874783047434250) (lf 1135043458626453624) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5704933397) (lf 8265123225404600696878) (lf 5704933397) (lf 5704933397)) (node (lf 16846315731) (lf 127556167467064) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 3359103) (lf 127550328602672) (lf 5570207763)) (node (lf 12685041813) (lf 1134986279256752144) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357961290) (lf 9298167932724164952142) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615731) (lf 1099008059235991647) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 89620667334684) (lf 990907372917112888) (lf 8043618171440365453450)) (node (lf 1548475) (lf 1117005965339246616) (lf 1548475) (lf 1548475)) (node (lf 942181) (lf 1098953083654496264) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 9002902895471056437256) (lf 2056431) (lf 2056431)))) (node (node (node (lf 106501) (lf 3195187) (lf 972858889278717972) (lf 106501)) (node (lf 56628540203047) (lf 1135009371618508858) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523139655) (lf 837761895305265192) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639371844329750628) (lf 93464864358442) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10537279629) (lf 3490139) (lf 8117333095634495160358) (lf 10537279629)) (node (lf 15839232170) (lf 6715317483540607893520) (lf 15839232170) (lf 15839232170)) (node (lf 103367511432038389123694614) (lf 8265069186607118663734) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549875) (lf 945864779774967878) (lf 16980549875) (lf 16980549875))) (node (node (lf 46730922074131) (lf 878297594512916496) (lf 115454224498736) (lf 46730922074131)) (node (lf 65424633258023) (lf 819740897712504856) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 138546787516500) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084797) (lf 74770012209160) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506840682645) (lf 878301994170105896) (lf 972880879511273532) (lf 121506840682645)) (node (lf 1441222253529727008) (lf 123152819290136) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1925283) (lf 972854491702034444) (lf 1925283) (lf 1925283)) (node (lf 1056881) (lf 9002677717688710758412) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 846767993437601828) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 117660831105108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 963862686750916648) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 111063492804656) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 3342691) (lf 1044926379995037734) (lf 11745239183)) (node (lf 11142328842320922066958) (lf 6715398548333900709904) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 66526426882133) (lf 1135007169977909302) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 118760074313808) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 107212048302096) (lf 1062977062656868400) (lf 12282159251)) (node (lf 8120639543) (lf 1008898681950502936) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 1117015860944175200) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 891787497708060680) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221199) (lf 878301994572759086) (lf 1062958370958999622) (lf 221199)) (node (lf 1035945575395639430) (lf 7600842270470639566876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 134156258181349) (lf 105013293219860) (lf 134156258181349) (lf 134156258181349)) (node (lf 3260685) (lf 81367081975828) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79174032212100) (lf 3424585) (lf 134148203610148) (lf 79174032212100)) (node (lf 57728185999397) (lf 1135024764781297750) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470512451469814947858) (lf 8264979110216524578862) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 111225898279995991999184944) (lf 972875382422962226) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 82209907429028706310520840) (lf 3252619) (lf 891806190077001770) (lf 82209907429028706310520840)) (node (lf 11216124826914795094032) (lf 9297978747454954586128) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769369) (lf 963883575726997582) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643491687329514818043960) (lf 1098993765584724050) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252200188107194376) (lf 123156241842200) (lf 1098981670956531768) (lf 84628054252200188107194376)) (node (lf 138001394393267) (lf 100061195714584) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555800657) (lf 105012487716872) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872510601273245884) (lf 1062924286098341896) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564815) (lf 107214061568046) (lf 972892974139195472) (lf 1564815)) (node (lf 729097) (lf 8043708243428550230044) (lf 729097) (lf 729097)) (node (lf 9076870068535266164902) (lf 105015977410596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522841) (lf 81369229557780) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 286725) (lf 3359007) (lf 1062930883168043028) (lf 286725)) (node (lf 270365) (lf 837769597188259894) (lf 1062968266563715152) (lf 270365)) (node (lf 7047159817) (lf 1008892084881096732) (lf 7047159817) (lf 7047159817)) (node (lf 108807751488355205487820840) (lf 6375997476) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1006739467) (lf 3260747) (lf 115454224302116) (lf 1006739467)) (node (lf 57728185999369) (lf 119859854573658) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092909203) (lf 8265069182209072152622) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255348851) (lf 1098976173398679602) (lf 8255348851) (lf 8255348851))) (node (node (lf 88520417976457) (lf 3506553) (lf 1098971775352045610) (lf 88520417976457)) (node (lf 11289920813158002606098) (lf 927820693713305616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15034163414) (lf 1135020364117213262) (lf 15034163414) (lf 15034163414)) (node (lf 136905775456473) (lf 1062968272133914712) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959644171) (lf 138551552344088) (lf 1044943972181000248) (lf 3959644171)) (node (lf 138001260044443) (lf 1135007169977434136) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471083827036192) (lf 105012487913480) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007727) (lf 7969840191345168711688) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3162411) (lf 8560136008302017871892) (lf 1597579)) (node (lf 417827) (lf 927843788759089210) (lf 417827) (lf 417827)) (node (lf 15906611403) (lf 8264925063722461151272) (lf 15906611403) (lf 15906611403)) (node (lf 15906726091) (lf 91265841102886) (lf 15906726091) (lf 15906726091))) (node (node (lf 1206973497100812292) (lf 3342675) (lf 134148203872292) (lf 1206973497100812292)) (node (lf 15772016811) (lf 837748699420622864) (lf 15772016811) (lf 15772016811)) (node (lf 5973385237) (lf 9150593962542034059310) (lf 5973385237) (lf 5973385237)) (node (lf 68727597867123) (lf 103360469008444) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403094675) (lf 3506559) (lf 990895278289027120) (lf 10403094675)) (node (lf 16376103090) (lf 981863891120898064) (lf 16376103090) (lf 16376103090)) (node (lf 121510733439131) (lf 1008923970718318676) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 666607514057605128) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 981891931620196380) (lf 1062968266563715128) (lf 51131384569869)) (node (lf 1548445) (lf 7516880920) (lf 1548445) (lf 1548445)) (node (lf 1892581) (lf 860280996711710732) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 1062924286098538504) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 8117513229723985657876) (lf 10000343173)) (node (lf 100617059377319) (lf 963883583041880142) (lf 100617059377319) (lf 100617059377319)) (node (lf 100948774286038799349235726) (lf 7896134297435675148328) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484331) (lf 1044940128319766570) (lf 16980484331) (lf 16980484331))) (node (node (lf 1286285) (lf 3342685) (lf 1044926379994775590) (lf 1286285)) (node (lf 1433647) (lf 8264843985735028801552) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 100063075008566) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982863588) (lf 1044943972181205062) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046451145187346) (lf 927831143100301328) (lf 134148203872304) (lf 10182981046451145187346)) (node (lf 11437512780695877238806) (lf 981870486713761816) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 68725718605853) (lf 9298140915524447191126) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 972852292208590856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730829) (lf 963862690173468712) (lf 8560235109484052758588) (lf 121508719730829)) (node (lf 1728707) (lf 1135043453861691416) (lf 1728707) (lf 1728707)) (node (lf 860261) (lf 1098955282677751820) (lf 860261) (lf 860261)) (node (lf 141304157634784) (lf 1044912086343614476) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 93463857414180) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 123158389325908) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 9150593959243499175976) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 118760074313776) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3285391) (lf 93462246850602) (lf 13892706439)) (node (lf 1071961176664260750) (lf 8043564121643404345360) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120901719) (lf 981886979388637242) (lf 8120901719) (lf 8120901719)) (node (lf 16577781943) (lf 127550328922192) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 92369915805720) (lf 9002902918560800620594) (lf 963870385950048390)) (node (lf 11511308765289750265880) (lf 837765192095219736) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1135030266232520860) (lf 105015306608690) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719037) (lf 1044909887320358920) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10551960966120767406094) (lf 927848737299611694) (lf 8560262136579375169606) (lf 10551960966120767406094)) (node (lf 581641) (lf 9150368772665060474908) (lf 581641) (lf 581641)) (node (lf 7986798631) (lf 972858889748545556) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 972858889278357524) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 9518673074317735018500) (lf 3490079) (lf 81369229623316) (lf 9518673074317735018500)) (node (lf 6509830169) (lf 100066497560630) (lf 1099005860212703312) (lf 6509830169)) (node (lf 1486246157188972619) (lf 8043744272225569259548) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1117020816129425576) (lf 118753631862820) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5033517067) (lf 3408207) (lf 129749620293668) (lf 5033517067)) (node (lf 15570641062) (lf 123156241973344) (lf 15570641062) (lf 15570641062)) (node (lf 1089990970752647314) (lf 1008901980485746734) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 115461539381304) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170764) (lf 3375485) (lf 103358120001584) (lf 87970662170764)) (node (lf 16308953267) (lf 927820695592353808) (lf 16308953267) (lf 16308953267)) (node (lf 16644833497) (lf 9150548944137946316878) (lf 16644833497) (lf 16644833497)) (node (lf 141303956185305) (lf 1044956072647655516) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550643867) (lf 878297595318222876) (lf 972888576092618808) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 102262098051096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564942040) (lf 972852292678778888) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 909407) (lf 7453376393276635529224) (lf 909407) (lf 909407)))) (node (node (node (lf 1089541) (lf 3326251) (lf 7969885233938512265236) (lf 1089541)) (node (lf 1315073083908046852) (lf 963872585778118714) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15839494346) (lf 7600878305864728363048) (lf 15839494346) (lf 15839494346)) (node (lf 16846250187) (lf 990896932522786854) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 3424599) (lf 1098997064119549988) (lf 86321394720907)) (node (lf 102816082649227) (lf 981863889643962384) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 9298276001523035996206) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681444) (lf 990895278490615868) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161207443) (lf 79167186206736) (lf 108857020432432) (lf 14161207443)) (node (lf 16376103060) (lf 9150593946049359642640) (lf 16376103060) (lf 16376103060)) (node (lf 138003407855819) (lf 119854284357716) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 7305577260705321746440) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 107212853608476) (lf 1062977062656868408) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 1008923970718318616) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 891817738975625228) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 8560262102494514708488) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 9002983966861419020308) (lf 2617368583)) (node (lf 127005875314855) (lf 1008919579315667022) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813078204559) (lf 9298086847040151207976) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941733) (lf 1098971775352168490) (lf 1941733) (lf 1941733))) (node (node (lf 3154255887) (lf 3440993) (lf 1044926379994841126) (lf 3154255887)) (node (lf 61026184060967) (lf 6715371526736136437776) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191327264458147414166) (lf 963870383332311094) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896983) (lf 111057050402890) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537312403) (lf 963859940119330832) (lf 1098993765584617520) (lf 10537312403)) (node (lf 855784546461073558) (lf 1134992876326060056) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718556701) (lf 1135024762163953750) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 8560036922513145774088) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939724) (lf 1008898686447255592) (lf 909835981749305414) (lf 8117414157133615939724)) (node (lf 5839118407) (lf 7600815248872875294748) (lf 5839118407) (lf 5839118407)) (node (lf 7315693605) (lf 747678908379611156) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 972854491232010252) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541666230281) (lf 3260741) (lf 111055640854564) (lf 22541666230281)) (node (lf 31338833174537) (lf 138551552344148) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965201) (lf 7600878309163263246382) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946225) (lf 134153237332016) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9346855575561) (lf 3482023) (lf 1044928579018031146) (lf 9346855575561)) (node (lf 3288719377) (lf 9297942718657935556624) (lf 3288719377) (lf 3288719377)) (node (lf 66526963769429) (lf 8043744288718243676218) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077785) (lf 972892981051457618) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48932092846101) (lf 107214597963800) (lf 9003056040948131495986) (lf 48932092846101)) (node (lf 67623924949035) (lf 981880382318559256) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 120959097626716) (lf 778327) (lf 778327)) (node (lf 139104664527037) (lf 846751500763332616) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564833) (lf 981880387217866798) (lf 9003002008747719229510) (lf 1564833)) (node (lf 7047159879) (lf 819740901605031964) (lf 7047159879) (lf 7047159879)) (node (lf 15638257863) (lf 1098983322371915796) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 747678907372978196) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1044916484390191124) (lf 1335429)) (node (lf 10805813393) (lf 981891933365026870) (lf 9003002015344788996178) (lf 10805813393)) (node (lf 12175328519692063694858) (lf 9150566931048665137180) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136355080077480) (lf 129749620613156) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 13624254603) (lf 3539279) (lf 972886377069330468) (lf 13624254603)) (node (lf 15570641032) (lf 136352529055856) (lf 15570641032) (lf 15570641032)) (node (lf 64327672045651) (lf 8043744282121173909550) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 122610042732600) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 3473789) (lf 115454224302128) (lf 1543675923)) (node (lf 133602945163411) (lf 1008885487811330064) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398212635) (lf 9298140911126400680014) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315186392) (lf 1062977062656868447) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12550627467) (lf 878304192388087836) (lf 129749620490296) (lf 12550627467)) (node (lf 8389107771) (lf 981897974504865816) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564909216) (lf 1044909887320743944) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105583) (lf 8117459179931387346952) (lf 2105583) (lf 2105583)))) (node (node (node (lf 73733) (lf 3506479) (lf 7969903248337021779988) (lf 73733)) (node (lf 1315106069256880132) (lf 1008908582051905594) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129757137682572) (lf 819747498674798632) (lf 129757137682572) (lf 129757137682572)) (node (lf 1941613) (lf 105014769352746) (lf 1941613) (lf 1941613))) (node (node (lf 1155211) (lf 3359067) (lf 1099008059235991588) (lf 1155211)) (node (lf 15906201741) (lf 1134986279256260624) (lf 15906201741) (lf 15906201741)) (node (lf 103366625961301253300994070) (lf 837769593765707830) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936103172250566740) (lf 108864469598278) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7748434236364146507923) (lf 756694357259911184) (lf 111056043720752) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 9298275985030361579536) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029609626) (lf 1117015860944044116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 8559955857719852957704) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730843) (lf 783718705078321192) (lf 7748524327043827548220) (lf 121508719730843)) (node (lf 8657510449) (lf 119854284357656) (lf 8657510449) (lf 8657510449)) (node (lf 1892515) (lf 945860934504169484) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 9003056017858387312648) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 9003074038853966594068) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 1135020366734786638) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 999912930287337614) (lf 1116985074618368040) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 103360468844592) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3539297) (lf 8117414160427787976742) (lf 5301985295)) (node (lf 11142328842871013457958) (lf 756683909751963664) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1777753) (lf 1008906379606097974) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 1044946171204460618) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 1008895936393117712) (lf 1098997064119550000) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 927833887449874456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 1117012562409291866) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792886373586534460) (lf 801715503818473480) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270351) (lf 1134999476013858856) (lf 972886377069412422) (lf 270351)) (node (lf 1035945575865442498) (lf 9297915703657241051164) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906709733) (lf 105013293023252) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 1044912086343876620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454791) (lf 3211591) (lf 120952453464100) (lf 92918464454791)) (node (lf 26940786647049) (lf 117658683834454) (lf 26940786647049) (lf 26940786647049)) (node (lf 50033618231379) (lf 9150404811357684154414) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722499121) (lf 97862910869554) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398537) (lf 3228021) (lf 972870983906426922) (lf 44533509398537)) (node (lf 7583703081) (lf 8264961079325340647440) (lf 7583703081) (lf 7583703081)) (node (lf 66526426865689) (lf 1008908578629353530) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950943320) (lf 1044950569250971730) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107210772) (lf 117658683621400) (lf 990895278289027128) (lf 84628054252200188107210772)) (node (lf 11585104750433446215706) (lf 1135002771930857496) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1827031) (lf 74773166325768) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131196) (lf 972852292208754696) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826971) (lf 1008913530592428078) (lf 1098989367538090058) (lf 1826971)) (node (lf 860241) (lf 8264979100320919928860) (lf 860241) (lf 860241)) (node (lf 16577781959) (lf 12818186276) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 9002776801278559600660) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 846758099175309332) (lf 1335431)) (node (lf 1335331) (lf 107214598438966) (lf 9003056061838852423768) (lf 1335331)) (node (lf 15772377291) (lf 1134992876326748188) (lf 15772377291) (lf 15772377291)) (node (lf 7315742763) (lf 105014500982822) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 3195219) (lf 115454224498724) (lf 13624369291)) (node (lf 10994736881380117200906) (lf 702640708586242064) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135158293) (lf 981880383795314734) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 127550328922168) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422740499) (lf 3383707) (lf 129749620293680) (lf 3422740499)) (node (lf 16443220147) (lf 8043744265628499492880) (lf 16443220147) (lf 16443220147)) (node (lf 104576584825608357357961242) (lf 1117005965339525198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 630578717038575624) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 107212853379100) (lf 1044950569250865208) (lf 1286173)) (node (lf 12685107357) (lf 1135020364117164056) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 860268902083624972) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 945830694042075144) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3227955) (lf 990873288056635412) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 1135014320964337722) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 61028331806795) (lf 8043618178033072422952) (lf 61028331806795) (lf 61028331806795)) (node (lf 1639378441600868458) (lf 945860936517435434) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10537279629) (lf 3539291) (lf 91263223595046) (lf 10537279629)) (node (lf 15839084684) (lf 6862891436130552741904) (lf 15839084684) (lf 15839084684)) (node (lf 119311441748167) (lf 927841586313281590) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028069) (lf 972886377539240006) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46731190509587) (lf 819744752043212816) (lf 118753162035248) (lf 46731190509587)) (node (lf 65424633258007) (lf 837755296490422296) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725987057755) (lf 1135043453861691476) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019293) (lf 74770549080072) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719763613) (lf 837761900606865448) (lf 990895278289190972) (lf 121508719763613)) (node (lf 1441222253529661472) (lf 1117015860944044056) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1990851) (lf 990896930777956364) (lf 1990851) (lf 1990851)) (node (lf 1056865) (lf 76969035464716) (lf 1056865) (lf 1056865)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 91264834125860) (lf 13355835527)) (node (lf 1384489) (lf 119857706909780) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 8265123222106065813544) (lf 6510223439) (lf 6510223439)) (node (lf 7449731119) (lf 12818448432) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3211625) (lf 1062940778772955174) (lf 13892722831)) (node (lf 96218744414351) (lf 6862972500923845558288) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106603545) (lf 9298276005921082507318) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130743) (lf 118753631862864) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 1116999919636250640) (lf 1099005860212703280) (lf 14429642899)) (node (lf 66524279136281) (lf 92366493253656) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 1135030259722092640) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180253) (lf 74772159791112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778267) (lf 837765192095219747) (lf 1098987168514834502) (lf 778267)) (node (lf 8486466157489704943750) (lf 783712102706954268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 81370236452884) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 81367618846740) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92368171745412) (lf 3457353) (lf 97861903990820) (lf 92368171745412)) (node (lf 57727112224777) (lf 1135024766928781398) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470512453668838203410) (lf 837765195719196718) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 111225898279995991998988336) (lf 990896933328093234) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 7969903260431649685546) (lf 82209907429036952849072140)) (node (lf 1466419) (lf 7600896307069098344464) (lf 1466419) (lf 1466419)) (node (lf 8120901657) (lf 981897974504915022) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445145505848) (lf 990910678095855704) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269787) (lf 123158389325848) (lf 108857020432440) (lf 1269787)) (node (lf 138001394393259) (lf 981884780365135896) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537232) (lf 860290892048072712) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056891) (lf 1098953083654176776) (lf 1056891) (lf 1056891))) (node (node (lf 8191210140627507527822) (lf 1116988376039227438) (lf 990907372917112912) (lf 8191210140627507527822)) (node (lf 860169) (lf 8265069172313467502620) (lf 860169) (lf 860169)) (node (lf 1908841) (lf 108864469516324) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 945837291111579668) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p36670 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96e114825a84bb08a412e448b878e122a12ac22904a90f761e183dc89ab15dc26a44d38aee134a268c57709a10d3e1d7834e86a70ebc1a9431b845a0c6a158c22b05610f7e1e183de87b70f0c1ed43d787860f5a1ecc3c307b1123e1e3848e899b15dc26644cf8aee133a2c9c5730b2514e62ba85388a6b15d429a45338aea14ca29bc5750a6d16462b985908b1f15cc2c745958ae6165298bc3c3262d49de2bb9276a5130ebc944532782ee4c9646787f7920a1fda991c4b121210b9e12a825b0bea0b9a990d07d0e8a41da404c80903cd20964828824a63f2124458c8d51161211e4828846a1c7438c359531d85460e22871c87111f53fc67f890e2a6371fbc47d53198bf217c4388531780ca17ec1ef531581ca038401653138b6a008412c53118ad61efc2c1530f8f7e13c42a5814325f24a849855045894a126c2589044891b0f1c2464ff1893612c47f8530d8a964bca985c207072a4c260c181aca60f066406c81fea60b1edc2b792ff08ee22dc45c891f1226232c45692b303aa12e2981c5d70c254c0610488d7035a20164338804a5e7085497952ff83121c8c23b851ea5fb1cac1c545878ad6161a26ec4f709de13745d752fb919e240e4828902a5f315ac104854b0b054bde1b1836506ba2d4a90bc36306ca25a2307c5f10c1d30e6829849d242d1236350848c970b30e45c250e39fe6127487152f5a01212748a7448d826a12324eac9d506c22612979c56b0f7e160c47183bea5e30f1431985c2871b0eb41c652ef8c3e022c2d2829d11ba20be42c882e98730d841ad8c38970b2e141ac8b60a5db04ac24752eb8032008403d52e980b2096a973c5f90bea1ea2972c2a307150c1e1138306a5c70f1c095848ca5c31cac1c652df878e123296ec9c306c225ca96dc04700fd4b661aa816100fd49361e185ef07b544ee89a913b087a451a12bc2290be2095a418d24d10614b5e06782da871f0eb41c752d5875a1cac1c752d3831e073a968c217017a043a174c3b105d14b3e17292cd8cce198c2e152cb844a022c14f52c987fe0f9c8f352c7904e1f62962d2c51eb203cc7e052c581ea03dc79152c38f361e4c38b52c18f5e1d42924c62124924aea95fc03d25714af61d686930d2e0e2a95dc225011e0a7a95cc5cd079521c646488708fdf23243f747f190b21fc295bc5b10b661cda95ac5a90b561cda91ec5fb24794ace277858288b315cc06f8458a563037408752af8f660ef246fc5cb11bd4ab694c87c10f5120ee047829c8227242c41d410d822607b408652ab81be042a954c3c300be03a41ef4317805a490418b8352a54f121467f52a5923e20c2951c1ef03fa042a950c8cd1003244c40052998e4e1c942e1528d8c5619aa12cc22904b148f6114923ca517061429052578af203a492b51a38ad60854441858511c7218c469c8d511a5220e10a83c08faf01243e8d25900591f2e391818906e9074e2ba83ad0e6a1ea20e8c1d103d2074a11ac5c904691c662e290890442010c11b928d234a17648d4881b0fae21c438c917510261f2c44185d7234e4a2c7e79089008617142d685ab07964a6424d91a32336463c247861d0a22105404782b321ed1c6640d87d710e2205c3e888e3251a469484480430bb246a42eb91a70b8a1d1c1e58641234618748c747158e321e5438a529fa522205a941c8ab123e1fca8d1c4b10956126c80991a3233604ac2d685ab09364a0a94ec279046508c61108230a4ff088493f529b8c3a18f294cd27b0796404c24d812b23354a5e30f863ca52b1904949c86d252323f4471528fa3060fac8c9528d87ee464a3e9c7d311f21ad2945d089007646a411085c5046e17142d685ab1026206c3e587d7110621c41e5927b0956126c80991a3233604ac24785110a46463c046861d08294a26374816506a54a1e1fb91a4a50b088411b5283a336148c24752819106242c434527f807608da93ec01b002601f293dc5d1008212c41e552798ba608da93bc6e902ca134293ac20903ce160c403891f119549ce0a5927190321fb647387eca4df079c45c8913101149b6441890b0fb149ae38187090f5149a60ac86cb24cf05ec932c6ff24c71fec46a8906a4c307b40f582e90f420d5292fc1570d9a0d1437f8845123e23fa041c7290a69020604180110101165e2b985968c871c1c38787a88c7f190c2cd863ea4bb1874320525b8b8619ac34987a8a4b3049c09281fea4af19a422c5255876219a4174525387620b9a3bec5790cd211723bdc77b0f261df2928c57908b1493e3c88681123a493648f88e8a497242c44148758f9621d2413c90b104d001e00380030c3e0a7246fc7470c81228e3e988a28f9b1f3446f48418fa6210243bc7cd10ed20f644288fd11412086410890d107949262099247907e20b2444c88312162382171c3b105c520fe3eb8888905320844868828903f242c40f482b907e23f4415524591a21f9647787e4a487057c0b1802ca48305840ae802ca47f033c1778100a47b019412d523b8aea106422c5239909e247c487523780ee01e4016523589e213bc26c8bb2a35f19e433b91aea46707ac0f881cea46312ac24a91a0a45f0f941ff83fb1f2908ce1108232a45b1e643c9818f071948a691489fd05de2572915c2f105f62b7a914c2f105f624f2913c05d00c207fa912c2f105f62bb2911c2150779) (ReplayFast.packedGroup 6 0x505e10484f10286505c97c542d832215640e75353842a4d4aa15c19b071950a645788cea84f0efc0d794259006218a93cc65501a249e22b1c7c30ac5508e3ce939ca7c3060c9f0542183160634016541f8c6e0b129f0c39927c150760ab817aa8371f94406488f9172223a039c60300e61fa2a0cc587282f4c940be54158f2a1e6c3bc54138fc22392a08c7b3072e4e8aa07c6e10f51503632f8448a8171cbc1c6869b8d361ea2a04c65f05b1501e431940591a6161a9f3c18f27cd20fe41f880ea80700f4055540180b601f29ffc63105614ff631b82c0a7f71ca42ab8778a7f31f249fbc81325094b56151939d03e64b529fac183072a06ba9f9c39b0f660efa9f8c8cf27df21f4204465d840a4fb41cc865ca7db15343d88584a7d70a8c3c98797071e07cc9ce53e98abe1de29f3c2a327cb4e743ce838ea7c7060c9f0c72106ed4f7e3d993dd877e4f6e3a993d991f221729ebc87f11a14f5644a88dca7a722bc25d53d180e204029b1c0c903ba4d8a9e7c19126e94f36109807109f64f2e2c3932502f54f262058448a78f01a411c8290a78b1f0c2af9342a787207443953c180e213ec08192450b0d4efe95287e2a77b01e405c810ca7770ef49dcd33f02f54ede9208354a76b035c22553b38e6a14e29d8c14302ed4ebe05c80b10059138627093ad879e1b5c9d5c15b0975197639081830a9a1ec4104856b11962334427880111f20ddc1ba81ad035e1d4c3a8923f0116187c345811b0c7a238441381130b4a0a7418386d50cba23629d4c47105f64d4a9a7c655269d4e9e068844b07e61a029d2c2ef019e4e8e1df935b01fd4e86397819306320e429cdc65705e24e6a9cfc0dd273b0a8c929539ba6c24d1433f5399884a10ca9cbc753272b201448d53938436037c088539183121c8c1bb538f85620afa9c6c299057d4e2e06e92d0a713016412c52efa5de16129c3c5f104b14e169ad83be8ac708642b18594a707157c2ca52cf84324b3a9a0d34102e94e060c88536a6ff1954224537d80e604029bdc63708714de60c285470a431c7c290537790b224629bac4190a6d4dce9949371a53e19029b7c0bf042e4d729b6c41d01454dae20c9256a6d310649b3c19b0e6a14da9b2c14303594d8e1bb829924a54d86103935f8f7a0efa9aec0df021d4d6e3f38862a6b3037492953578f7e0efa9aad2a1035d4d4e3df83bf26a3238c2c2534f81a211229a6c5d90c254d2e4768680a6771efc99d53498ca2030421c53478caa0f3c225534590ca23ca9a1c21b0b294d0640087f4a67f1fec431533d879e102299dc36124454ce62b08592a66f061438f84770a3d4cd62aa8488a6671614998c8d311e14cbe44687e2a65b19a4929532b8cbe0b6a98ec5f125d14c1e7b184a51ed51fa608087e90d014c16451886ea5ff1c7c28f52f78b064bbe3a992e591f2233296cd24502014b3e2b08594905f20bc40852b391b2232a94ec05500ae07fa945c1e711b949e607f867f0fd31fa447952758e3e23ba934c0d1020149862e8907ca4bf1ec42a68582a493215c46b523f8ea2172c3a95217844a4bba18bc3af062d2e162b5927485cf08a417349d58d964c12494c3af25b1249e1d892ce924b13ac93449238f6e4aca48fc35f24bd244e1d6931c8aeb15d498349118ada4bfa486c08f2491242e90b89d4920b0ec497248fda5ee2e1241dc621107523be2b6928a91ab07bc93048c9807e49e245ec5d3250908d611082348607172494e4227844e0c0a117c221045d0a7e112829e85430894150429d844a0a72433c211247d16162b58584848b088c122424184460902121c223048508fe111823e8613089c1844305844e0c12290c56d0a4111262b884488a3b15b428e480b90ce202a432c86710c9215e43388568ffb219c3fe47e990ce1fa20f3c8d503cd200e46a8802912b235444a485991aa22f23f3c8d50fcd1fee46a87fa903b216440e47e190b21f82421c8591085003e464800e9137232444d47df91921f7a452c8c9114923b647788ec912723bc449487f91de21fa41ac8ef106922a648288a8915f2414457487d920a21f247cc913122122e648988b890a3244c42848d9923e23623eac91f0fa922de48f88b69157247c455488d923e2232427c91f109d211648f884491cf239c47c48c591ce231245ac8e711692136473884c918723f4461488591fa221241cc8fd10711f6e47e87da916724344594899921a2262425c90d1095169648585a48f93242c3e4489d921622723c8c9250f2124864948790923b24843c848dd924e1e4246dc9230f21236648e87908b4b23642d2481191ba1692407c8db0b49079e40781e6901b20340f3480b9022079a403c80b03cd1f5640381e6801f1f5400747cf8f9e003a3e4c7c9001d08de11085cb046d147e2b6851e897315bc25c44bd8ade12f225bc56f096d12ee2b784ba888f15c422344458ae21112225c5710895160e2b585828aff15ac2bf45818ad61602988c21526214bf61d692fc810715d404152e984524ba2978c22b25e14b861d692e0a5db0f1c97648838f7e220a95dc62125754ca62e7927e85cb0ec417242eb87620baa22ec57908b914c62ba8530884b0f1421244578af2115a22ac57908a9116e2bc845a86a30ebc1a84355875e0d521abc3af06ad12261e3848887230eb41c8438b875a0e2a1c4c3ad0711)) (q (ReplayFast.packedGroup 6 0x398c18f83b31d5155866bc80432ac154ee08a953aaacf07f40f7810eaa8f3accaa38dd70086541c747849d2abd55963b6870d0d8d551e6bc82611ca554a613082631ca53ace02183212a0e35e47598db71b8a36b424d95609d670c7409483212a0e0bfca9495471d6555661ae836516c9551e021955911793aceaa38eb3076639baab1c3ad0762547aab0c2632abd54a602495610092126c25595291de5558677d84952a523c4aaafd5590465557624d8e8eaab712741e55559aa26206aaabc3ad076218a4a8f55558b660972762c2311d6f4a7c31e4d799d8a35e46f983f707ca3adaaa0c16f02913b166bc95411be63b141f08ee4aaa710a4701555180b251b2aa7c7d92496104aaa6c69525bd552e08e8148aa9321c493d55479d460c847395545875a0ec4a9a5541aa8a55046bc55459af237ccaa1c3e707f23adaaa0c3af0762095c1458df31b020f846c3553f8b720ac2a9ec70d0c1954ee08e83ad075e541c18d86971df554e6192832b2a1717643b8950aaa6f046c08e8df92a0e3822a9ac2c5057618a415855338c4220bc95d55318b8e1754709552f864e07140a9552d875a0ebca95c129063551ce931817690630bcca39883125ad54a60e18152aa4f176c3b686c6aa4b148c24455238d2a4b8aa90c2b10579547e04a82b0aa3b022c053551b8b620972a02c3ad076238ce31980a1056138be3108412909350144244e298ae2035c0f34e1d86ba2a926f9c3af076237362fd806504b935e66bc8e2f1c5237346f984ab1c3937ce6f98e3180861754712c3cb10e620749424e239026206c40b924b0fbe4a4420980a708d218f26bcce251c5237343d381fd03de0fdc1f083f91c62388c6bc85ef008e016c1ed807d24a210a40874e1fa84a06b270ece330646387470f5515811a543a714d5151c5212c47195519897e545e02d83dcaa23023c31084149c5702340554e29aa2a04e4256849d1c5e38a47159507064938aea8a87711c56544471855159be600fc2ea951510364a12a8acdf30baa00fca89c871079554461fb8e24aa1f206c3ef80aaaa1b206447386aeaa171c34a84c6950d8d38ae2ec84a71c561c343638695093a38a2a83c3ad075e541609a86a10635540e052938caa0308bc710c7cd014d20ae0018005053e20ac1844e1d9c420ecc70e531b82924c6c35952cb811602aa40ac61f25951f363ed88168c0f20543e6881725221724339863d0b3e181a938c03f029249c411954ff897e4b8aa7ec4bf29f717bc1ee54f9a50a53de35988e7103153d634586b2a9e71a5497654f1875e0ec4a77c05904a951ce32b9472a9db1c8446c546583da07cca3254eb908a216a9d1c7bd04220bec9d154e9845608a417254e7890e135234dc69f0d3553963908752a9c70c5409b86950655511e0169315288d538601f822ea9bf08140d754dda4a60ba4153824b0b85536e0f88538a81b035ca06546b84260344a358586a9b302fc10b81cea8bf1ec4a2f54d78f8a1c4aa6ac20f00e211b4a0c40db81b2036c01653838f864e0aa69d35b078153460c194cf8e420dd2a66c55f0f8619441d28778a9971ec429f8584a9931efca63c21308da161aa62c6d702b60d12a61c54d035d53061f39132a97f0bfc352832ca97b153462c54bb84f641e29cbc399272d0a16a5d8285211a09dc88e4285850a09fc83454bb9eb23dec13c8f3ea9734904016830d06a51f5e04a822b0fad52de366835f0df152d62a385451a71520e2359482a96711ac22f8c00a96308240c2854126ab4d542c1549786be525aa57c35f02ae1b341a2461783060e643908616a95b139c5d754ab89d213fc6a554a989f613e42768ba8a51f4a3c8d254a782ca13529e5c20f2795529629f8b4ea9471c7c97754a18d961beaa4bc157292d527e099812f03fd52766218c6d27c62f52a4dc04702a55266009801b00fd525e3db820f09fa4f2aa4ac7210e3e33caa49c18f073e0722a48c71f0a864b02a47c3ad031e07fa68fc5590b292c46588846308de347a588cb3308c22c42a46c191083e14daa45c071283952262a484f125e5521e12382eaa90b118468d548388be347aa40c66901d2116a9b6c0e326d9515e0ad9456a8ff06241bb547d86ee2146428885ca6af08549ab4617909e0dda30ac6150b4e185a93cc7bb042649e2a3dc0e504a20ba2a0dd41b01fd05a6109856b02021f8c3f287d511a205a42c354598cd25162a3cc2e303f20d5aa3bc07102f551d638f8752a8e70bcc33f547182f651be3fd8848a897512c0d6546d808e01f2a35c44928d3224c4685467818e0e8c9695465818e0722a30c549041e5182a31c16509a55186278945f8b064b943a852ef8f624bbaa2ed31505d1516e1e383c50a65516607482e8a8af1b5c1a154538842066429b53d38832514a44bd3d31121202e4058896a8ab056c36b928aa65f4cbc08054538f261e5ca28c537289f07cc928544da72a06baa25c80310a94e5e0c18721272e06baa24d3950ea1511e1529252a88b213c3ea837502aa0bfc1a95443830a147aa1fc1f30a6d20fe12382e505c61e84a1f45df889611242ef883f0829510612382e9287f07e41aa543d8bf601941ee543b85464cb6074932ca8731f84439482d801e20b2a1bc0bf2555502e1d6940aa86b011c94e802ca8674b942c1543183e60442a17c7f710be0f029bac72926e9) (q (ReplayFast.packedGroup 6 0x16143edd3310d011f3e3ed87cea4e74d2c4304f1380b201fa787c2c904853bce02d83d89d531ec43ab4ea18d9605643dc83650782217c3fb88af120605ec25d83f30dfd3a66606853f18093a3e39a819b071d3a163d9871f27b939fe114828e9ce715ac2a486ad12464bec37d4e4b87424b82722cb47294a2d2271fc7c5268538ee02982429c734ca4711c08d0c3a388a3eec7ed0fb9386640e93289c2b1ca42984e11834249cc9424dff87560b126fac2c71bdf0afc162839d056137b604680a69bb3064429c4dd78a1e1b742834dd5811a18742094dc5a7c636fe3d98851077936de3f881489b5f1e6c3ca8dad8d8a1dda6cfc6e9294d2106154819707110906091830904824a12415c82b0b3a08c440988270226367a415c3051056210440c822e9b5709841194da78a464bb26cfc305044e168c006829e9ac7010c2ea83ca8edf1754ab046b58592399a2f0c3bd1b921bea14dc5d30d1608cc18382418226204a026c04d102608cc2ce8599060e2084120404d903e044c35a400f9bea11fc0a58d79075e010c2ea85e11b56367c08d800f1b4e36b419982630466204c40f8113060e1684341868f048a36dc02680531b5e0a6c6dd84a702de2df214dc3ad076212fc1ee92df0b62008c158400f8236358c2ea80430ede36b46bc8223075a0ebc1d8833304c632c4638823306da0b24168829b074e0ea440d800f17d6332c02882071b674fcc3ea885a8edf046c2ea8043093a12b425384b11b6e36fc6dd8dc50d2a36b46bc833304c608cc409881f0226492c18382270b4616841208245053601340298daf097e0f64244843b0a22148c20b8db28bc335e411c83b1056638c42f08dd51c72127425684a71cf239fc73d82b91ce654e47428e5104c6386474045e19c6217540218d791c2217846ec84ad095612542508de91bde37846f285d90d2a1c3436387390ede375c6f682630c3e4dc41194dd99c6238442f08dd9093a129c2588dff1e263c3c7798eff0bb21a5438683a90d8d37fe70885d5008654a41198813104e044c19584a7093a35e41118239075e0ec43b88dff059220ec70a8e9d051e0ccc6104e158962129c24e811b1af2176470a955f1d1e1b1c1998683060d3856a9c84291da137fe7368e632a72399a6ecc5d5008635e415c92851bae37b46e988130666098c30f82c9104e207c754829c8bc337fc6bc85e104ce17540218dd7066608cc409881f1bb209026ffcd7904ce1754021811b095a08cc409881f1c2a071c6bc85e11d320ccc6ff82409c2b35e413385d5008608cc4098113103e3852712c207284d38566bc85e10bfe0e4c15c8e150bfe35e411c83b11d42394c70cc28f059219cc6144e159af208e41d78333051e089c1208bcb186e0db416482070f7a509a708c2b31af208e41d78dd1093a12b42538e3f1c8a3904a9c82b91c76391c7258e37051e0ccc1318673186d38262ea80432509380e0218e249bff0b247354dfd9c5223726fac14b064937661648dd29b9321944844da38f720f0246fc637057911fe0a5847f1bf520f66e484b11c3111fe6d1847f11be20f4704849d093637241918e18907b237c6fc8d79066608e41d783b11bb2372425684a71c223834a9c8e13056620f26ecc049038223ee095815291eb16a42dc86c68c83187c320483d84e237d46fb828f0592308223fcdf91af20ccc6d1847f0b9a3854aab8df5107a0dac15c8dfc907b0eb41d78cb088ff37e46bc83331b460eb41d7847f1b9220f46588365199223d419186c11bfa0e5c66548f59bf235e419980491c320c9c34586b3038223d40a98113022a0c1a41ecd79066620f247bc211282120f61d78b7c88ff37e46d180c108fd208e2f7951888ff368c6bc8333107a01146fb882308fe23da411c83d1af237dc1348041009a016c6ff85e9048a544c41148f7875e0ec45b282ef154920f66bc8df704d208e41d78d75051a05ac5a946b584821684183414b9bb2052c70c831f11ed11fe0b5807d1ae9052e6ec814b1b4611fca968dc900820eb41d7831b022a541c704849b0d125594359927b10e61fc40a483651bf511fea838e0909361a242dc95631bea1ad470a88fb085a10ac7088e03011e1884289847f107a105247dd5371b920c7447bcdfb11bf37f41d98df68d6b16e4ab18df52a0e382424d86891af2187c46f800d2a6e372418e8dfd0e8e1ad447a88272ad60a7246fc5b92ac637d430f95071c12126c34488fb1b920c746fe87470d6a23dc94888de91f7541c704849b0d12552447d86b50b72558c6fa83150b7e08b46bc823907621d147088dfb1bee09a416480b72aa601146ba828d02d62d42aa9cd792ac637d41648041044600b40269553011e20b441d556b859237daab2d54911f51fae40f8242829717446ec9507075a0ebc70c869706360c8408a8e091b92127402085c70b9a17142ce8d7904460eb41d786970636007418f8dfd1c26368c70a8dfb2aae37d40a587eb113a11f425a842b1c06023c3e4805329f637fa0a5c149029605bc0d28e0d2aca38426ecc5d51bb155a61308e6caac3010ca948232aabf129c24e8eef0e1a3beaaa3c0432abd54a6a948d789d6701f41464ea9801208fa6ecc0431d66541c6bc954704c63aa46f08dd91bde126caaf4dd9863e37641d98dd29d5335e4aa382630086541c119881b10e249ecab0849d1df6) (ReplayFast.packedGroup 6 0x1f27d3c4f30d5a1c02472c4fb298d23868ee8fa6800f187c31e88e111ca209c40e8007046547761f391dc81f7084c27c8587248a03ea71dc5e91c7558c62ec832eac5f3dcc1f3917e9eab43f41f38f54ac5b13fc48f562b840e58a61cd92aeac4f22e442e562580765884a8e56238076000cb10c7cd046507560c2944d28e905f60be8fb107c63e6a0bec3e707fa47a20bcc17d03aa05e2b0fc1db035958762588e30a5534c5c95482e2ac370f6c07282e2ab3f580c032959eabbb4ac4aee561986f20caab0bc26920c558563dc93baa35f14ec21c5197a35e465c3399194ac272d7c1ad8c36ac23054c195560f850209a479d560d89ce13cc5d055ddabba043a9ddc20d2775071e0e3842eac172d7c62a84f118c958262ad8774ac0b5814b03c3f507fa3d12b02cf4707f24282afed5fd178634ec2788d5cac07019412c52658d9a49949e654eb8f720834a755601841a57feaff83bcabd757ac7a255ff9b921bfa667c15902ae333aafed5fd177a13bc5d355fd89fa13dc69a55fb8d9a39ca917d22f1f5d3ede7ce83e51f6d57e603184c707b952aea558d36abef414482a55f5863e1772af9c6cd02ae4a2a830d0ad04da4182af8c7b7041e13f42c355e7abce3cfaaf7c4fb2795090e4148242abdb0f8c84a55d9842a57629f7d3ef112157ae1f39094abd30f3c99e84bb115621eaa75d4af29d60ef2af3c3e72105574e3cb87a10d86182c38853d7a67a4f5c2c355cb8f6a574a859c21b0b2d02a6ae580a92165572e33995caabc30834af055e5a64e161aaf1c3cf0975578627e95d8abbf07e408455dd81be19aaaedd31111c6488aaecc7bf280e488a056c6cd0dfd02a633b90a2800702b400180a8abaf016c92655d5831e0e32ae9c6cd0cf61bfc48188eaaba3037417155cf91a223b433d55cd98d60d945af55cb8cf24292ae4c2e10cd5571e10b8110ab8b085c0e455c380b60f6aacfc6692b31558608d956e9b5b1e743cb8daca74f11bc9d34ec58b9e3b12120c68f0481511ea749446a9bb4b34a6e5419841e50629e0c20b27810c5e2df8316aab7022cab054d58082556a750c4e71d41384601d8e109ce71eb4739460784f2181aa51c53f2945530e27d94d4a8d7119ca3548318cae20c293cc46924f1522e10494c2a8c31ec4a3053cd8416522a9cdc7bd27354e9610893a493ab11b49e644e389c6275291ac5eb2b3d137626e9234ab8300ec11955bf807e08caadec03d079549762e6925ca96b1504a5a53e787464f9a9a3c461268d4ea610993a8a66f151499b49238ad6248aad8c28b2b6156560b09594a9cf1b84a7354d187325342a66c72b2999347e10c8d1ea91b1574a4653f3840e4fcaa16c21928594fb610493eca6eb156c9ba53cf8aba4f3a41dc2251075232611088c8a4471efc91155bb83d207cc08755b9ab7228f41ca89b2ab730e5c1cd89949c0717542568e02ab6f0a1413a82831e9156d6045861f053956ce20e80e308ad518e3749462ab631764386860eab5f17ac2f687a8ab5b08843e48813045d39ce2778e7286871b341a155ab85463a3aad4c1910a69569e10c8590ab4b16d42d6860cab431cb4ad055a380c60f627cac3f907c23e52ad0c1910906157429a559dab3a5684231846f1a315686ace8b0d08c22cb2acfc6230bae170aacec46d08d6117c587559b8aba123aaccc5f307b5565e02f81feab2b09341aa54bb85020a1ca5d558f89da13ec5554bc1ab1e34e427a8bc0ab1f13b427d8baa9e4b563c79280f301ee3f12792cf2501ea3d8aac7d13f1f4203c47ea5051895612c4828558dab1a0fe4ac7559387ca0fdc84a5591ab220f941f0920eab2347c41fb91deab1f0ffc1f391daab1b56347d283e51f2156361fb83e11f3155a66bc82672ad1562e6bc826504c235eaac4c57901be07fa98fc20d02ed25e625c931f28ad25de4bb89790b8552b61038211041a2a7aa55c6eb295652b2a50c4e32941561e46188a09a9715ac2b78d4aa46b48d45df923509be352a9d3c65501a2218c43087e7112a23b49d38100ab0b19842e155838aaa1064ac0d3d30b2a07a40f685372aff1e7492851a38f7e468aabec0d108d21954225557b8d2e1b1aabcc7970f3a1dd2abbc21b021d50de10b9436aaeb08240d653f5840e4fd2069c0d101a61f64053557386ba0d6c5df54a18f6e5282ab8c8d710ca220aab7c68b060d55b602c807c9d333a6460355419a0634d42338b18892704742499540aad7127c359556598ca117c6265563844a0b2441d5557aaae307aab0c1a70155557e4028920aaaf35642a08d5eaaa7029415f430380760c0aaa4c113060954b6a9680d4aa731ce42b355378d1e0ccc183552d87fe0f941fb95299d763b246c553d5842a1efc1e088e32621202e9ea844a8a2f202c22445158a2e1454945551380b64b6aa53c0a508613c162e4927e91b71bdc48188da81ab15cc2bb80d51e094bee97d86fea94b1744871d0e30795509e30e88a111462214437841500064ae2764c5770af23bca3e9c7d310dd035606a83e31d91504669e82f119295026050863308494f8e3b885669b6f01046db927a9b3315cc2bb850681ab15dc2bc83fd07b2016c6cc40d381a603543e453dda7b21d3a9b8c35306aa0c3c9a5c24f0b853916722934b176a15345dd534b8a82151c5e04db79b6e21ca998c0d728113c162838f04a5c3)))) (q (q (ReplayFast.packedGroup 6 0x2cd298fc2190b2d2c8e55d8add16464c7c0a18ae296472bac55d8add15de5cec366839b2bfd2b96bb48b2315c95cc6bb39730aed30bbcbb4576785f65d9abb4c2fb19315cc6b988b2c96470bc4591576785de3292912d767244a0bbc6555767a44a2ccabb2d76505f60bc4551576595660bbc5b9573185e22ba2b89c4ff2e253e867d0973123255d8e18786a2aec350f4146575f874e053c0e456998f3a1e84b4c575dadde300abadc35d16792de61ae8b78aeb30d744b7569f80765a7a510c35b14415d568c9974987c2460ab9fc46b08c22e62b90d7252e925c8c31180771cfe5c84147971b2e7e1e84b709754a8671534a194841873a0c2c420573f80f21e84058973f2c195d56b559754aeaf1af41878326aeab5cfc3279584aea71e9c3d2812d2c815d461d382c4a6bb086c9ae46178c2e216aba7c7bd07795d3604e971eae97143c38c574981820afc162839d2e8f38cc2195721ae4219ac2fa828eae8b08b409892368b7b16dc2de866aae871ee41de573f87865cfaba0c2f1191d5cfe1e296dd2e7b037c22b55ff8f7257fab9dc2f1041a5ce61038b3aae6f1e74159838d2e3d5cae66d972b2e6b0d745c156018f725802b06d59529712ece5d984e909fe13d46954bb3ac1a2ea426d8bb2ae3f18b415856e3ae6a5c7c27f96e2ae6b13ec27c972a9f2b3e547d083e723ad5cce7d083ff24095cc60b5903cae5f1764b64572d8be60f5aaefc1eb2bbd5cae5e182f116e95b8e5de82f116e10c5eaca8316a1cb5ac487254ab83d65b8a26ec4dd295252aab94c22b057d5c9e31682beae4b030408657238bae5b22b90c7a70f3a1e943cb95af2d9216a433556dd8b6a5b72b8dc7a70f3a1e943cb971aae3f35741788ca68123024c04881feae3b017c1ed52c98d960f3c96484baae374b9c12e571989061352b8bc2ff0f9550c60f494309c970c2c725971583e20d4ab89c4fb09ea34dab88c02302a55c3e0f98390adc307acb70570b86ca5c2ab78d6f10fe55c3691c94e4ae1713dcb7757098a8206145c252a18a9a4a84a4557078a16163aa39d4730dfd4ec610193b0ae0b0e7caeac3132ba951e61158229045a51e2b81c06902e95c061e7815909ea4ed444887f7115e05d424e84b6adfb117c1e796fd0b0d5bfe2f58610adfb51a49da56fb803e0f6ab7cc22905195bde24186a2adeb084c2338586ade7081c1cd92af1b925b12b78c1850fa95a3e2d985b90cd5587e101961f07794c7e10687b90f3a1e5c0ab96eb263e1a94b4756ef828608341cd854f255e587e42f88630fee200cb0f56edab321352b75c1570d9a5a22b74c3cf096d5b9e0f584d0a8570c4ca1556e586a60d440b08258adc707e408856e183f2043ab6fc15509a95a562a79694adbb16ec3354e73841e39caa30c72128c15b6e0c7839f2db30c2c1c656d7845208b41a856d58ca6594e31b9652ac3f587c0bb56d3a9da1c841cc96d1921e1d42b67c56f266e1c7c48ec8b912395b362a796cba9a20e640c1944aad9317ac30646fd8c021bf2259c6a5096556163329584ad8f0c4c1c656c58f5a1ab437d5325a64a05d2b61d02f07ce3cd2b60c56126855afe3d387a524b2054ab5ec6bb29ad5a3eb478776ad77063c72556b982720ca2056c60101595ace12396b2ad6f01240a9482190420c22b5ac24705295ace187835082c71344266816307b55ac61e383c309995abe11683c70d42170ab56c0a508655aae1878352ad5322549a340ad86ba02b2b53c5550b295a962aa8530ad47011403f56a18f2e1e8435d8710ad3f173c1195061845608a4ae847018e024182872d24309a51c0613c826121c91bf638087810df956deadb828105095a761cb87210d5a1d42a99d53305b9598e269966309995a6e90283e523ad5a6629c81f109a9225e0ad8896ad2f1c7c0c296958ea24e569ca81aca86750cca7255e186ca578244bc3cf0dae225ab48d19507ca45fa148d5c305214376b4890dcad2702fc21c50dda146098486e569184f209b482f568f8fee0e4c42f83bcad1b083c73986ad0f0a5182b45c1910aba14da3e7c7cf0155240648086faad1351cc37d53278f6e161a2c0d3270b015a1e1859288ad0b05941ab4ea9a8663aa2b41c15b09715a069e39496a6034c042c24c3382ae056461952a1a542160ab3fc31b0655572e30095caacfb016c22b567b84720a3ab29c46b2ca559e62359664acef1ec42a48582aceb0c2c19656738aaa163a44bc897089559c63d087970e2159be27f84f51a75336e1b2835b19b559b6ac990a2a5074a0c0bd566b8a9a0e6caed566987260cbab33c4652ccb083cb21566382be123ab30c247051d597e1f290fcacbb055c9e5565b83e20d5a1a1c1570685596629b8531032a4b7ab26c601042a59329a8c7bf26a2488a480c8f9120121261078848acaf1eec2c3565582ae05dab29c6012c9959462ab8536a59307842254849a95e13f4424522fa59248ba48fc60109fe247ab27c45f2bb1593627c9642ac9713946945649a4b2059ab23c0bb24815916366835f0dfd590e3dd95cf0b0d57be3df95eeac8304c40ff563b81be58eab1fc6cd02ae499ab1ec7bb08d657bab1dc093012e5624afc8456ac731d2c3a391ac87a317a41e856378336064c247526382f6498c37d563582ca0d52b19c5030e2d531e03e8059051d247e3da891e8fd71fac40951dd803a) (ReplayFast.packedGroup 6 0x5fde7ca97f587ea0ff47af57f38bd65fc62eb8610984f310c1ca8bd493a731941788c26937326e417b82ed13f926e64e982f113715fb6bf697ef9ebe0ffc8a157ed87ee0fe47b35431a95650c408895892e395306a608f6707ca3d72a60c3ff29814b863dd92e0afd73dcc1ff919496c35fac27c84fb16c15fae5ae84ff18cd5fa6281848cafcf5f9c7c583f71f055f9e1ff83f923815f6632897d8afcb0fdc8a957e386ba2deabf0d13f07f23d8abefcfe702d64222beec44d25195f6e24884a51f595e161169784afb30304a7557818d425e02a80c08b2a015f5e22b841903395f561f3912eafa744441f38f58afa31b142ee57cf87fa3d9a899d7cf07ee0f8489957cfa25e0f948a157cd897e141abe5c7bb0fb549ce3de927326c15d6e1fb969097e32fc41b2975aaf930d741b28b82af8f595c30087daaf8b18043405573842a08344be4cd9aae633641b28b8094435d6451057c3842a590a823c49b208d5f0665b835b171d5efe0c285412ae95936235964ca1db3f148a9907521da1724b125713935a150454254a9a9525c4c5d284f3177d5ef68a983f7227d5eee3de83c0af73134c26e575986ca5d6265ac185030632d2bdbc7bd0cfd3ffe24d8ffeaf6b08340ba57b399ae0d6c5de5407a80e220abd8c12902a55ebe10a97ad8f7e161c4719356af5705b480557a98d821c42bd3c6c10e255e9620c8456af471ef433e97a1a68a4d7abcfc8fb0d455e6e3c28376ac8f02ccb235371adae4dc29a5d6d702ca58d4b55934aaf330c740254cf9842a08341038b4897ef33e41cb839b17ed33e667c839518395e5e0608432af270a8c0c783a3071d5e3e390818327295e261d482a306264bf2ba6c2a3074a0af2b95c0a505755c8638f81850a8e147a9cad3950ea52fc65f8835b169952160609576a9070a8c1ce82bca4934fb492493e099b355cc66c4d5da90652146ae4cb997220d6c65c4a2194422612b3fd67f065d337e5e3835b19bd1e963d387a50c5a0ac4ba6809903fd5b5617d9798ad1b5e0c56456818d5a13bc2a4945eaca7157c21c54eb87520b12591c4ff2799185e27f861690933f340788f728e7b08ac15d456580a609121d5ce33057d0b2e16583ab0ac9185e03881788acb0b2c2b282192e4248a45919751074e5b5415d822b2d191596b9092252eca0d941658b232ea2188c1d382bb2e425cc491297650c2e15944248e332e9a08acbcc84fd041648a43d0873d1c3a594c91983552d5653aab29d72105962c8c91297650c2e082cb9884fd0aca5e6442497510c6e1edc29d8583119a23e42ae94950e9a1ab4bcb473d8f6e1e7432995fb0e7a160c29d853f0a6e34ba39ec6cd0f6e15ac46788cb11ae240c46c88650df61cf4911484985960e9c59182bb04565d44b909765244a13f430b820b24521e740c797052db60e3491a8e1d2e560bfc0ab8849068603dca3845658416194cb29975087570eac3ce87970aca5a0230bc2cb16465d4432882cb16465c84bb292250c2e5cc4bc496d584322c8c1d382bb0f3a5b6cb6a5789ae420b2c91297651646185cb9883a704320aec115975124525a36b4696d5ae9a15840e7568d8f3a5c1491a97888c2f5cec3ce86172db65b545818365072e5a3458c56d5aea2083cb6a54eb849e193c2e14617841e5cec70e83652bf62c6410783652e763874afd9792859753ac59197212452185cb90976505965c8491282fb2f1e5e629b2c54f26c95e3e1778be52e163242165d721245253ac59182cb0c2f1e841d482c505765b5cbb386230c9a0ac400980232f365e3c91a42cbae425d94a75973b2e42083491287b92ece2afc30b8ac915d62c0c1b292af10a20b2a30bd721244a5e0c1b297212ece489459187a10c2d0b2e0c187210ca61e84a6893e105fe0b2c944835315ca05542b786cb2515185e9158721157e08343dc92af0c2e217c42d885d05321fdc42788f9057e534431b82ff0e9e4a241a986a515ca055419584eb2ed304e40bb54ebae425d9491284ff29d55c36b8693e08c2f0bc4957922b0c2e2aeaa75d7212ed20e4cbb2820d244a38749e3c6cd06be57fc2ff93c6824f011c0938152a78f055c1af9615278e53aabb4d78916465c8c1624e1daed2387255fc39707362afabcec2fb2f2d3e9e3288fa6af370a3c12785c32f1f0c3cbc7579985de32b2bcbc2ef19215e5658c979385e22b8abc8c39d071d5e3e0a98324af1b08542c342dd85320b72bc5c64d0b855dce9158b0296475c8459187a12ee65e2614b828f00b25c6abc3c8f90e995da617d9768ad0319443bc48498f6e5a044245785aea600b2ab6c28f008a55b2bc1c2f115755e0609a848eaeff0f9c7bf577d879e45fabbdd1df07ce3ea2bbcd71d09a95dde09c832aacff0e74b3f57678f3a1e841ce971586165c541c653e98d9a0d74aff4fa78f3a1e5c1d493e8964717fcb9087a124524894bb28b232ece0d9427f82fb05de1ee49328c74964717ac30697232e4248a42ff87a12ece4894bb28dad06ca13fcb9d80c716463e9c178839b159136b61d48dacaeeb0e9c19343d180a60f42bb9d2292ecd5dc6022807caecf5b5c05b80c52c193876bb38af895f72bec1b28e1c95f72ad41ad8afa9f4f1ee410697432bfe217c366890315ea3e9c57e576f83d21652bb6c53b2bb55dae178895aaed30bbc63a576785e22b72b9dcaef05e2)) (q (ReplayFast.packedGroup 6 0x39c43eb8dc701ea386c02185d50ae215ac1fb83f507c23c6c7868ecd2a2617bca8b825f097e08cc77e881b0fbe21c444d80a7079611cc04684950cee3b6478a84271e391f5e73880471ae615a41fb8f1b07ea0f847868ecd2a260f0c02d95d70bde57e4a8b828b00fa037cb1a8e3524aa3a94083963b0fae49640ff8e4f246e5d1416489db06663a1ac60c68f090162fe3478306b17b12547184dab8baa36aaa14d657285212eac5dc54d07364ea2c2cc7bb0b09552606b98589057098c199822f1056204c2d19548905f08944175351842a4d42c5cc6b90d7e5612c5bc3af0dbe1ea2932c4ff24c9591627f9644b1170bd43de988aa093019482458b58dba1c42913d22704b941262fd83da8e031c0482458b38dca134ac58c5b10b52184a7aec3e31eb953e62e994f8a897060ca2593e08d331a7434c87a8a153126c85458af8be2096a91cc72127c248e43a858ad8d261a443d458ab8e3e150c3a6537d85ea0844231937cb153053c0a89314b14f21441b957bf9a9a0e5c678532b81ae4caa74bc39b2f7d3a4e74b8e9303fd62962eb860ca80f1ef410a846b280d628e36d86d90b8562861e081e110be1fdca3b589f84220d6ca1793ccaf17191cbc5589d8caa11a433f54d38422534ac4dd19b093646a23f4c21101a21ef432a84690fd113ae36584eb0dfd62660fc845aa4db37b49368dd4a9a7534c080589785f65eeaa3bc20b28ed4cfe99f97bab1231eecc4858958f6a11c4c4888cf11a2240c47686f731271e2c3405891842611c42c3588f86ca220a265c4cb00c60f72c46c6dd09a5622e32b80cf00e5431e8638f6307fe454a566cacd18520bbc56b57cfa2ae12848ad5795af3a5e52863c3fb2f9d099e13390c704fa09c482c58898c4e1092c43c5f70f516216ad7860cb10761c430a577f8be20a328c5d77f23152b3617d82f11599614e2739852ae5b50f417486692e596206a74802d262a0164174587f95b20bec63550cf84c209d4867587d84520baac3dc21120c561de10883bea74f08443de93a7077d5f163da97c4b0b3197ca06985905b5614e32a87b50c021a0447588f1115e61da820d8532081538e2df94e2b0f322c4c3bc89525914e16108938501f1538e2e094e3005961aec358454b0eb1a542445873a28212b47fe5871851a61be2f8860ca00316cc3064825904a4002b7dc5b72df5609636584e72bc55c762d9971ca00760948ad84b1200561b619783250d2e0c6a133d11d04ce41a2c35c3dd00be4942c34cc570c023152c33c6010c06318ac32d14b093a4012c31c6510ef557160f681f3017a5714baf815101b5618617b865508c21a02be3c7b508d65f1ac2fc0c703a161763c9879b2f51616e1d4877ab0b3225441b414d8f8a165a0a3c14d000a051ac2bc5ef0c212f265e482f117a961562f5953c979b0e5c5e6585387ca40aac21c3c3308561461b083591701613e1cb8c1e84b30b8412c58179aa2357c2a38c1a93a7605c4e95691ad225d6c1f09186b09b0bc461544e38a7a138aae4c62d2b915ff60e197fcaca31ca4b2855d58e5e5752b55c6e32d555ace37196b286870d7c1a1542b8e6a50aa9dac65f27695c163979704ac6b1ba4b1a56038bf6580aa73c15f29cd5236398948cab5b00fcad645158ada1452069c08701a5145e2b8851680e711bc0395849b0924472be5d7cb2cad431e863826320f1567e2fa959eb09724a41aa80452dc161261f2911084cf099c85f584787ee4472c22c36106c62ea2c21c5f30b854f0e9e19328a64b083c9925841802a007403f583f87c244c2412c4a5094e4022144c289104a217ac1eca79150e11dc5355821a1ba6082c1dc09d070604c40ce5789af124b32c1cc017003e01fa8e5c3f72395476e1f183fb07ea476ac1bd0a121b63f5488092050b92099cb1258358bd619aac19d045094e1244825564bac9634d2824d07522a6099c8624ff189e226027f2cff107ee3f948245831808e5afac17c3e107ee46e2c16c17b267e0ee2c15c5f3089a570a12cc05904b160a61e598278aa25ffe461886ca43331ec1ca8bdea093486424e90549fcb126c2588fe504ce4122bfdcfe52ffe3faa7f2c49b09623f9297ac04100863f8a7ffd7fb1ffe4bd2c12c4ad09564022c11c2ed05ee3242c10d0712286099c8614bbf86c62efac0fc21b2555607606e8108b0370a8cbc8564bac962e9cc0cc4d91761592e278964ab02f0bb417b8ca4905f1884417883aa6671eec999867eb02b2d7cc09c2f116a1308661082f1186d604618592fcb01f137c62d55cf8f76573c2c255c98bea5722c06c1432c3d16061078580a0c7418c9af580ba23a0ffc7ac580980ea05eac02d56508c211ac62551f187fe0f9c8f857b78c0a180c69d4ea1841a3a829a2c6c10a1d418e9a297b69c5f023c7174f4f98460bc462a4f4ba032126c8084f4984f63d2a79dc32f2f620c9a139c2731e9e3d2479d82711e7d3d3e831827d04c63d3a831d8051ef509ce139828704de09ec8314273b012416c139908cb01309fc13290ce84b317d412c5807a2c212c4803580584ce3d32930c5d524c136b63268dacb007132c29c5801896212748d04fad9f5a3ccc24d8f389f5b12c424e8facafff12748555001a2ae12c480057fd809223ea7b3cf6704fa3cf2bfdc4b125e95fe623b814320755f56bea83f907c23d72bead7d51ebd) (q (ReplayFast.packedGroup 6 0x1ab46f183651aca3b1c1f68eaa9bc715c42b48b9f19a74e0c3e1872903de6212602c09b09ae0fdc3eb856d01e6334c6f18e651d3630145dc86ad17764f14557846f176d30162e285710ada301468a8efd2d92355c22d846f01be2ca277ec56d0ae234542e28ef987a6183276cc36106b6318c9a58cd4980b0fdc60283f70fae0fb47558ecd86ca3b1e3c681d903c61e0ca394eab895e127c7028ec29d37135c2b68ecb1a622e8c1b28d6500d201c49c98b149ccb026c0798cd309ae0fdc3eb856d1e22363469885511746382e77b8365097e35941f68ec69bc7334c28747d187c23b1a2a8c3f70fae15443e88f17114610ac4378dc30ba256f26edc78d03b21e0c1b282f10dfe3724bdd4db981be116a669c5c5013603cc2b6856b0a0634b42b88d1308362ed436e83c51b423a6c1b0835b19a6317a6d0c4ab0fad36362558f1081e715b42b780f31a8511461b280711ac903ce2b7856d0ad635042b88d0909ae0fdc3c681d901e635142378bad163e0d949e295ff1aca351c034839b286e303a079c56d0ad615bc6a08e3f08de2c7a04dc5710ada15bc2b5809b085203cc6848d411a8611bc9ae8b1e81e715c42b7856b0aaa1064685409fad9218342f7845a81373aac73283f70b8a114404d81f3013e1094079850307c2363422d96c91d8d36362b687d71d5603cc281845101360fe42b084d707ee12fc0938ba31a6230161b28d64824f12c424d8de3024e3632079c3f91d563994228809b013e10940f983c5180a12fc099845b0ada15ac6a88a8107ee17141f080f2980b3aac73284510136027c21281f303e20f142e287d71192116c26283d30ad615b454081f50ad234b460284b1093606d46f144519d560f142e287d70ae215b42b4856b03d607b40f7858b1502344c22888c908b613141e98d2d0962126c6f181bd1809334e9a58cd29acb1e340ec81e30f06499a602c567255a143a464c7a1089a1352228c5c507ee3aac2b8856d0ad6162c68981ed097e116c54083c52b0a539c6a895b307c20fe4079c46f1d8e360c59292372dfd026e7558e650fae15c42b685690ad603cc2618451084a344c67f80130136158425888fb1aca07fa228c0f3097e11440fe87a708b5114675580f3098612fc1e287d70ada15a42b581ff2b12026c22880e711922a0469684b10ad20f841fc8ddb1b0604aca1a48c9897e15a42c48699091e005403e83e107f2360a079c8c91d5639941e283f70b8a1f5c2b8856d0ad215ac2148c0509363bdc6b58db91b422a046898e71083a339c26a9243008e577c6c680f3164936861e285030ac23a1c75284251ce2339c26a81f92d92116a673c4c7089e07fa602c1390a76135c2b681df03b2078c3c1856b1a5a140c2b0855f174634c46028d3307f205d43fa87fb1002241c0d696450732330cb438ce691931f5c2e884291192126c3e888a310de49ec1e5803d1b4123263eb8de324f621cc40e88c91c153b2e2b8856d19fd3aae73283f70b8a3aac3eb4ebd87f2365a755c5290a460f142b885690ad6109c2aa855b083229346808d1d0962126c3568ef71df235ac6f18d1b1ce21d1c3878eab2b5e0c7435185c29d6b56bc2e14ea5802e00a40a94e8780265c42738c5ed0dc2170a732c41f0fae15c42b6856b0836344c281855f19fe345e68a86ad1a2d393e02394009c4723142a94e1b82864e5220bc5710ada023c31084169c2f0b1c6e64e0f87ae570c6c784bf1b19381677a84bf1e01380600e81528b8b17143eb4d9d8ae215b46ce4da58ada15ac6d247d18ada15bc34484788b8b16bc2d685c50b4e15b42b4856f0fa20fe41fb83f507c2365c6b88f031d8e570cafc805b2a2e12fc77b849b0d1211e4451886f1c02037c1e5927b005e00f46f58dc31b36385a700c07d005e0f2a6e5c1072b1115462b6856f0d12125c2a8958708f115462b6856b0e8a125c2a84d9b8122041cbb84d77812a00b23e8c5af0b5a16ac2e285a70ad20fe41fa83e11b361f446c78ebf1ada383caeb805b0086226477884cb1aee0f2c93d84ab1bce4bb478080470256149c01680e303fe06f447d4d7780b616bc2d6886910e6492c40e840f1da623246f380470256107401647d18b56169c3e88d771b06010c44c8d8d097e0f7400e92de913315b42b78dca8fa315b42b787d11c02010c44c8ebd1b97126c3448e1b2571226602185ab0b8a22646d88e091c62388c25584b11d6a3b0c6d38dda913315b42b58899257221a4437924b118a103c75a84291d8636963a28550913312ac2588ec32ffa376a3e8c5af0b5a169c2b495d72a2e57e402d84bf1b4a35ac7058899095612c477a8de32a26011c305807d0a1e037c2c5935d01221f4244cc0430b4e545c25f805b257221cc435881d1132372c6dc969f1192097c96d8de29b97011403e85710ad603b423986771cc9369602d85af0b5a17142b685690ade126c34484791146509c43783cb24f64afc01780431b96369423f8e05012e113c03e8e17805a041c92c4d9b8bae17142d3856d0ade3b2c70b8d9b1e12545c02184bf1df2126c34483cb1c374c1423c440f8ae215b430e840e9be309f4adf4d9d811a10423ebc7d71be201041fc83f707ea0f846ce8f1b1e1a3b342f79517097e3bf424e8dc7114621bc1e585d51c3538d60d185529b8f15b42b7811d08f535ce095802c8faf1f5c1fc8d9c8faf) (ReplayFast.packedGroup 6 0x2a042b88d130ade350404d85c503f262cc26987a10dc21154079c41b0b85026e2b8856d0ade15ac04d80f3024e3504689818d097e5cf43ba418d813603cc2b8856d0ad6049c689818d24a2317e06f8775964a11bc6a8441f89363bda0c6c56b024e03cc2b6809b0ade35042b88d1308a20f4c1ea84c7098a495c5408a83083e17143eb879d0f4e56142298d510d4611bc5928d0d2b125d4c3ba8c1328420634a1b8047246e4e2462f98571fc91dd62b6856b01e6049c6a8846f164a107c3eb819f0ee9343610b8775afb215b42b58c131aaa159c2a78eb488a3115422b87a103f21352093c77501e6026c2e2856f0ad6343409383c71a3235bc6a68a9308a135be3ba809b1ade156c67e4d6f81e65f340934d198ade15ac928845503e612fc9ba8d4c824f34343ba80f3013617142b58d0f180a0f0c093925119c207cc54987290a71049e04d879d0a7237643ba80f31a1a343c60283d519ca107c3eb856b1a3211bc2ad8b311526049a68cc09b0eea03cc6868ce50ad6156c6af4d0f99ca15bc2b5855b1a99343607985070136346467185c501e6107c3ba8d0f09ae15ac60283c31a1a338451b897d192e15744d44d6582865b32686c5c501e6107c3ba87d70136343c29d8d1919c630141e184c50f3a3764686853907aa135c2b5846f1aca049c51b89a9192e25f2093c195033207a41e1802d01764aac03481269a1b1e740ec856b151e33dc60d95851a1a2ef26b2c79d03b215ac4ab8ac7160256145588d0d8d46050c6864d198b8a026c07987750ad60f1c28384bf09061154b9e958512ae11bc5474d11ae7a2c842378d489a1f3394be68cfd88aa115c3ce943e99cb14c4299879d289d321e2f784d48eeb15ac2b880f3083e1dd468e8c871732026c26b85710ad64d9c6728c9717fe567405f8430992f153c64b4c878ae215ac079856f1a161f5c20f87751a3a1ab468d8b990dba293c526809b09ae0fdc2e2856903be1e0c29d8cfd097e149c24185250aba2ffc64b8ce5075a34643e8870f2b5e074c2e19235259a18b42198c87071e02941c982f11c49325e0a18c9699fb14ec2b8856b01e6107c3ba8d1d1732026c26b855d17fe050c6718c9719c9338e0cd93b2992f077c0ec81e3073206b41fc93408eeb03cc04d83f70fae156c39485310a6e07d42b7856b0ae2342c24184c10e52293c52685691d56143c3878775246a1ea220fc0f30ae215ac68080f30ade15ac6938c97083e03cc04d85c50ad632ee5328a671a72338439495850906156c2984c9781e62fee2b68b098ad634b220fc0f30ada15ac69680f30ae215ac68085c5013603cc20f856b161211541e18a6519c12c263ce87a10b8a026c079841f0f121e0c2b58a6514ce34d4ac2846f09062c5cb4c85311bb214e435180df07aa14ec60381e90332066c17f978519d2534405d8399109e243c3a98637086511462419584883f03cc2b7856b1a4d03ce04d85710ade107c0798b0908a2560c67e4b09961215c42b795831a21114622887c501e6347c20f809b09ae15c42b78c9703d207ac0f6858b0a6e14cc3cd879d091a49441a98b9517f632ec651c35b2ddd325e07984510f8a5a9a079c41f013615c42b681df03b21e0c2b78d091a4a2eb492b8c9701e615842af8c0f1a8e0e6c9b2880110ba0efc1788d4296131f0c6b74451883e1f5c22885550ada15bc6a2855f1a4a1ab46a34451883e03cc04d958101364d9c20f84d707ee1e342b881d90ade343c6718b9506ca57fc6b2839700e234449e28b08883f026c26b83f70b8a1f5c2b88503083e11446518d951b1a368466995a50c1a18542d885ed1bc62e746918b1126864d2c3c98cc127020d6cbae4da19df211526cacca30fae17141fb84d70136140c20f84510ada15542b08cd308b236543568bbb1832050c7664d958ada345e594846f1aad328e3eb85c507ee135c04d8503083e11442b68797259e5b246c6858b0aaa334c92b8ca31aae2ee460b846f02862ca46f580df2d7e60c4024810a99470fdc3eb856d0d5a2eec6518ddb1ab1334e2b8856d1a2d11462b4855f278a4e0c6c681ed19a61144b64925088a315c42b68b0b1a2a11445cb4d6f8aae5dbcb284d0d85fe5b2a670c45524a212fc1e981f30aa214e2602d69908a9295658a846f1a5d154639687310b85107e20f850307ee155474d441f8a060fdc2b88e9b083e560c682441f87ee135c281809b1d364d9c3c6857103b2560c5c98ce106ca3594aff8071072e2c1c9e28d06813715c42b7841f180a10641fb809b0aa2343c26b8b9506ca0fe46b245518ade15ac2b88d0b084338fc584846f1a19107e60284190fae15c42a8841f0a06341425585510ae2301420c841f0a0629546828e0b0842026c1e284d70fae126c77a8e05090a3b0c1f68615162248dc6ca441f9c1615446028419083e026c2e287d70ae215a42b58a4d1a361c3c6808da11ade399475ac49b1de939961e28e649b4315c42b58c05083236846804e658a5e120c75a4e0b8aa2301420c809b07ee1f5c75585710a0636346824551980a106404d84d707ee1f5c2b88e651e2236345c985511c153aae2b8856b1b1a3402732ce650dd6143a732c6eb180a106404d84d707ee17143eb878d0ae215a40ec8cd31bc6341c5c983651aca57fc03483ed00e21d245838d6f1d86086c2f794309bc7171437583f70fae))))) (q (q (q (ReplayFast.packedGroup 6 0x5e9425f844d0a7206540cc8ce319ca376433083d501361a943c481df03b21e0c2b5855b0906210e549897d1352210c51b4483878600b404d870d018a10cc2ed8483308536f62d785c10d8d365eac180be9ad7498c20296008faf153c3eb48438a9e0e643ebd44926c902fe09387d71086494422b84bf017e026c281972f07ee3bdc1fc849d092a365c6f58f11008e162c96796be817f198404d856d0ad62a046a8984308de176c2ec8b25086610bc05f97d10acd35a63008eb090870f143eb81270136210c24784bf0052116cac28d678bb21f42673c5d90d8d334e33283d308b5210e09387d71086339c22d83d319a5339e04d844d2e5e1f461fb87d099a70fdc093845b19a61f5c421809b0ad20fe46b38d0d1dee365c24e84951bd63c44023858b19ce49640da81529acf35c4686c5d90c19334e09387d70a1e210e1e2809b0ada15ac2818a811086116c1e9841b120f1b0c2e148c987ee3a7a421ca81078a1b0cac247d7824e026c3eb86bb013615a448388c9108662b2464c56d0ad6354c04d86950b8216fc22688c92e5e355ca7381eb08de1654594841d0852607c91b98670fa1241e3c181e303b215b43c6809b0d2e135c3528569120e210cc56844d2e5e325cb448bb70c021f4264bc365192d210e34a86970d0615b42b78d791ad6359c0918481114e35a44219536920f15b404d869709ae143c4838c9701361a5424e8e90992f4a245bfc35d16fd241e0a1836501361a943c6856d03b2078c3c186fb120e1fec0bd947700d24b3c56293430852607a3ebc12724a2026c2d598550905104604d86950d2e1a0c208448381361a5434b868307ee10462b6856f1dae3a0c77b812309022284442840f082e367478b8e49056e370a093c09b0ae215b42b7856b024e120c3d086690fae1a0c34b86951a1a134422681f103d6165c5da84f51da63bc473e81230902228444284170822367472180852e6e36f23ebc7a12d62598c1ea809b0fae149cac24483824e026c2b4925108b6120c1e983d50fae149c1e280f28faf15b42b580171502343c859807c824f049c91d4483b15a1a5434881fb09a1049e3d3809b09061a543d096b10cc2199409385c28f4f026c293c5d90319120e3d08e051a19049e3ce812703e21064c018456824f1e9c3ce87a10ad6134c268844d2b062a3c2378957024e5624293841f818210c2093c56b2b064f3c4d4822d045607a49ba839112fa2a4c51b84f5192d026e04d8127083e59cc093841f0aaa026c093841f19a61e4c3eb85710b2207a410d85370906340c2378b069a3716cc2db83d31a21334e20f9583024d32760ca802c8907129424d84ab1de2148c780441f8136107c2e241638906058a20fcc9d083d058e3708162993b17bc64e441f8ad615c420f856f1a16026c3eb8de302c61b7468d856b0ae234042798cd29bc711d41fa83f91c1d3446ac2845508b6108c0fc98b30b85107e04d841f0b8b0fd41f08ebe883f049c20c83f5193a495c688841f0992026c2e28de324a2037c2b597311cd1378e3cb87132d913446093809b0832344464e85ef2a2e343a688c56f0ad6344220fc1270832107a687c3f507f2363a20fc56f0ad6378c093809b0fae343c20f853903e649443d087971a4e1ab43898d4a883f049c2b7856b1bc629cc53a83f70b8a1f5c3ce855108aa17bc20f8d269c1707c40fc957f0a71378e093809b1a1a378c3d08e058f3a1134a6d84d09bc7049c6f181f92475378e04d8d0d024e13443cd923b1bb707cc22785389a1b133c26681f918bf1e8422d41278fae026c0938c5f1a1936861af92649a331e5c3894d0d8ada15ac6968bb509ea334e24d8ef098bf026c2b681df03b2078c2b78d1918be351c6698d45029a086c10c8bad163e303c69284f5028601c41cd934126c9334e2b7856d1a32317c6a387d70d5a349262fcd19024e026c1fb85c50fae317c6868cff19a60f4c306841e99ff053436e96e698bf33fc62f4d6fa7b60ef262fc09b024e13440f5814d099a34642e287d718be0f4c3068c9c99ff026c2b8856d0f2a1e842cb81ed1ade494467f4d6f8136049c3ca859703d6133c1e186e50dba1b8468c85c51ade1f5a6cad425077936361b284ff1d8d35be2b68c5f14be03ca68cc09b0b1f1f0c2af858e9a1b15c42b68d0d03d607b410c84d3311a1e8422d8cff1a2a2e5c5fe814309ee3b32686c14d0b2e1e543cb87c309a6626462f4c9d813606361fb8d0c824f049c64e809b07ee17142b4818d2166086c3cc87c5293e123c2d9860d1a1b0fd4781418d824e026c3eb856d1a1a163c3e287c3031934366868127013615b42b78d191a26350a68cc09b0ada15bc2378b1f1a271b74a6b4d0d824e157c3eb856d0319327604d87d70ada07b40a685970f86317c06f818d831a11bc6978d570d5a356262fc5710ada334c67f418d962a2ca43568b2a824f15c42b6856b1a26317c2b8856d0ad6344c0c692510ade350409383d307aa2a041e3809b07ee17143eb841b083a170c2438d2d005a34342b5856d1aa218442378b2501763272686c4a51e0532762b5856d150248dc086418d8ada15ac2b88d13013619a46a88c9d1a5a2ed417884f51cd1049e2b5856d150215c4689856f1a820f1c04d83f70b8a049c22d87a11aa22ed42378d2d09ea2c947818ebf2b665bfc1f690e500f2363a093c56b0ada) (ReplayFast.packedGroup 6 0x79426b86fb0d8e24242ed85d910ca07643c18411078219e478b441181361a943c681d90f0619c433b848283cb02fc3e180f30dd6049c2f0809a81e702fc07981e5082103ce05f874d024e1e5c04d856d0ad62a0c5408d530e1635443d3846f164a037c66980f324a107963a6878f0f1215b40ef81e50f8a1f0c6ad8d5717720d6c1b08cd518c64a24b1a968705fe08e41238cf519420e5c1ba82f110a620d416d4411817e10443a6c56d0ade15ac6a087c51a89104605f856d0e9a1f142088bb88e9b02fc3cc87970f26026c2b685690ad6354c385926b1d3e100474a4411824e02fc04d87c50f8610442f0c7a70d8d149e10d8590882302fc3e2856d1aae1f0c6ad81270136135c2c48b1f0d8e11bcb7785db16525a4c60b4127817e1e5404d86a50ada16e42d585bf0d2e104429387c50f861d3426b8127163e17846ad8d57177211bc76c8b292dde4dbc60b45e18a4e1d3404d86a5017e1a5c20887c50f86135c093856d192e1782532c36516fd178605f85270f861f1404d874d0d4a1a5c20884d7024e2c7c2d985ab0c1a162434a856d14ca35642f08bba94cb1e343c186a50df6242443281d92e860e4c1e086950ada5bcc1cb8a552baa4af460a82a305e22f8252ac56d171a33cc2f0c6011b1a3bdc24c8f10824f1e342b681d90f0615bc6a38d4514aa049c2f04a558ada15bc1c9839b072e303c9168cee90871d449ec97428e9b02fc29387c50b5616cc306818c8a4f104404d86950b8216fc05f87990f2e1e542b6856f0ad6350422684d103e207ac0fc815f176a494420e85270ada15a42b58d2d09ea3bc46c79435093a379a293c0691a1d113605f809b0e16143a208c09b0d2a02fc3cb879308321042211d3d9077d104622a8ddb24a102fe04d878903b215ac05f874d1086149c29d84230b561a4c34a8691089a11445fd8dd919c6382c6ed84d124a232ec6038ce91a6a61541cc84110cf219c49ef444d8e9a02fc2b6856b083234b2211c8430e9a02fc2b58a55089a108c5328b092b0a10646704b098ad61d3405f852714aa34d420c809b0bb614ec352878903be07642b5855d0ab610cc6038d39014a0e6c62d44238f4e210c52a844d0e9a02fc2b4856b14ca108a226c3c7078a0f0c6024423ab0a346c68885510b86108c92881fd089a1ea252ac74d14a9149e3a6852714ab15b405f8b088a4f210c3a680bf013615ac20c8ce519fa0f1c34a83d3097e299429394510aa2176c217452781361984293984290871d342b7856b017e349a3a6c74d2b06210c07680bf0ada2952421c0bf0ada2eb48598842975b02fcac18b1f8ada140c6988ba309ae026c352878d03b2078c3c18e9b06ca10149314843ab062c523a6c0bf0ada15bcac18d24824f15b42b78365175902fe09380bf0e9a1bacb8388430abe1d32421c56f108602fc3a6856d2b06351a421c74d2b06210a549c35d2de5210e093874d017e4b3c54988428fa3026c2ec85a70992545c3e84a938ada15bcb858bac908715b42b79583181d1d3609386eb017e026c2b6856f0ad6350458f874d108630444d486c70bb62a4a4d4c6930d2a56a2421c56f0ad635342a7856f0ad615b46a0878903be07646a48d4d0d4a10649b48cf10732529c62d474d817e15bc2b58b1f1a9a15b46a081270dd6026c352878d0f1207643c1853b108618dca93874d0d2a245448189a9182210646718cf107325e3c6a484a70c021bda4d4c6930ada15ac2b789a8908702fc2b7856b163e35342b68d4101361a943c481df03b2352429d84190aba10cc60880a518b60e4c1cc8cf10336338c246884298b751349604b1f8ada15ac2b780bf1a82026c2ad856d0ad615bc6a087290832596434a8ce494e7066c421c7350719049e093856b017e15bc4218bae93534f3c6a04843817e049c6a588430135241e39a93ce908715bc2b58907182229cc53a856d1a821a943c4856903be07643c186c30d821aec6a69585108626a40e98cf1163e243c48d884f10ca0dd495782ff06c20d6c62d8ccd316e0d441278550963f1d443a7853b0c6e2a4e20c842e93531e6c9e748438ade15ac5398a750ada35041c988432f7d241e2b7856b14e629d42b68d410d4a1e240ef81d90f061b0c36086bb1a9a56143eb8393073233c4421ce8f0556628c0e94127ab06049a3bac7290aae1ea40f785948df317bca8b41278ada02fc2b78bad01361a943c481df03b21e0c0938b1f259e4f146078d47089f0e6c3eb4127817e15b42b7846f1a8502fe2b680bf03da037c093844f0df2165c2818d168df315b42b58774889f15b42b58127017e037c3ba844f017e07b42cb86eb01ce037c04d86f907f20f846c195b12ee258d46d88e8b1cb603d457d46f98fa2113e05f81ed0b2e165437580e701be07f404d856908a6113c26298ad0f52549c3ad86c70bb210ccbb884c987ee3af2241c3c11b921be2226c79b0992376a093c127017e07cc9ba958303fa15a404d98ad089a1b1c2878526889b049c20c8455017e07cc9ba81fd0ad2026cc5680e701be07e43c481df03b21e0c2b586dd03a61ea4398844d09a2149421897711a1d11361e983c32b06106435284bf19ca15744218906824f02fc0fc809b0f42114c2698127032b1c343e841278f4202fc0fc845309aa026c34a81f326ea359c36340bf817e48ec0938d970a1e02fc3ce81271b2e)) (q (ReplayFast.packedGroup 6 0x179e25595bc8bc738340288f071b76178c15c8eac8bc7014478382b71c8208dc73d8043117a0dac4098827257610ac7684237aa0e3bbc11b8f0b093638c211bd5071dde052c2ea86a506423794a9d849d063e38447564051846e3c2c0288e7b2a0e0c847068eef1bca127471840519c1a014411ec82710263822028ce0d047a39042e68043250a205c9488051014a003c11b8f0b0c820c8c756836b0e96090495d8eff1dde3b44182c52329e5014611e8e411b763834045803d0c3e17346b68d7903f607f40f781f527ee209c40a95b506da0dbc16482d105a64ca49b9881b102e1f7c94880ab014e18f410287af00e63a4c1998050847b0ec41d68e331da218746bc8e0d1cce098476286771db908de2e68d79044635b41d683b119fa126c77795071cf61a2c7068043046e3ab411e8e411c660acc7688dbb0c3a0234464932926e6204c40d873b0e86492c2d287df1baa17a42f385e3014e0344405423d9c1a010c67e849b1dde541c73d85cd1af2187c9428813104e044c11e956f001a1ad414e423d9af207ec0fe81ef03ea0ccc74942379c1a010c67e849b1dde541c73d868b0d4a173431b8d7904461e7c1d6879907620e4c3a382370eee204c40b81132522497476894051c82187c1b583050b4a08f46414cfd9c62383267ac3e11fa503fe431889508d2195406893c901a211a443188610fce23b407f989d014a18dc21a437190a20dc2679c577281d184e2d985ab0c2533c6063975099df1a6c18d4ce588c22e72670c2fb08d2418a66ac0dd290933366d697888dab0e7415d46d1909e1534390818327c20e64a7694e5247e522c36886d5242d32ee31b9750993b1a2408e931a86f70dec18d4c9785165c8c1744c63873a56aa5e1ccdb1785040e0238d7281fb03f40eb810298b71ed442f8861120623b4c4986fe982f35e46ba826b1bed30460f8838c981f1ecc0c285471c49301610882fb01a24cbcabe4c03872a4d840c1947c97fb1cbcb634bfb84c609947ac4bf79e9242fa182c68b06d60c125f0c6df0e2d2eee27d85868fb70bcc32b87bb312211c43ed4bb98a4a1222464c5cf11912ed6c008f4a975b5e046cf4b99a512142a5c6c179041a50ba5bfc3a729b12d0609198be8f1b0bb43c6489788c2195444b4b298c12182c2e14b1f8f360e32584d64903fd29962189889087129562db85af0c1926a68cd849d202524261b08bc2919300ec71c48ada412126c8fe48538b6216a43064811845661f23f5c5612b4d1f761d7815d2c82047e36f835280a300ec1178813104e56d4168861f0b9e205c9488113103e20741119625252e08143d7811f048a01443ee8810823f16842f3830711ba047c0f347dd8d1a4a2a3e8d67b1af11e9e106821115611e3ebc587768f1b0d6411d90be844b089404587c88f131f740a444c98aee15e426442438592090a2cfc7b11d5116668f5849b23c1090e045859f0b361664121829c8b3f08cc3ba88130b3e209c14e47758fd608ca3a6d60301d2412233cc54d0412517a2f0d89111c6625a0e6c191043215640e645c58a862442227c07102e910862a2944288231b742664195917222b20c6d6f102ed02fe1d886670f51026e1049354810715bc3c181e303b215b42b8878d01361a9405f8195031a020c6848ecb0a062e5c68a842108222ff2210c195031a15bc2b680bf0ae2020c6848503013634545cb8a491496135c352878d03b2078c3c1836524c601c42028b0b2bfe0e4c0efd5c525a1020e0ca818d0842140c2aa809b0106158c68f819113521e4c29a86c7097e359a041c195031a108428180bf01361a943c687890ae2077c0ec81e30f06020c2e28d051806113c5ce45c5832a06342aa84d7017e026c352878d0ae207640f187830b8a2d041b2926300d201c4b928ac08b8b06540c6850309ae02fc04d86a50f1a15c40ec81e30f0617145c98d0706ca0e6c6b545c58d4a1e343c4857103be07640f18783089e2e7c1cd8a930a9e2dec7578483863e4a22227c44f090515a62378d02810706540c684210ad21f0c9c181e9010613047d38774884306542aa818d017e15c42b784210a1513262f783d68907341c691841186ca1042041c557010506660cc8c9c832b063404d8195089b1c342874195832a02fc2b58571209215bc685963511922e641ad8cbc832b17142878195013510460a184f72d11063605f8d0f031a575c2e24127affe154a079d44d0ea102fe22687a7017e104407981270f321e5c3c9809b0ad215ac9e98419279e1d9492886c703e6037c93584c90906357c2378b30899334d42378b16890715ac20880bf0bc21e4c04d86a50f12077c0ec8783090604e419083232d2a0e345fb44838ad610442f084c90905178660d846f158d132622681431bce10046f54483977a11bc558444d889a1046ac180f283cb0a2c30a40f3817e10443e181e501e61bac093809b0ada1b1c2ec87a70b121f4458f8a6525125a1cbc0831f0ada0d9452a8bbb176e0e5c6b444118ad615b407981e506ca2ed20f2c1e501e615b42b5848308223542241c1e50ada15ac6a8856d0ad615bc6a080f30dd602fc04d846f0c021f1c592876301be3c5c6698d0c83cb079405f87c301e61bac093809b0d8e026c352878d0ada07640f187830bb21e9c26484d700d2498c5db41e5817e1f0c07986eb024e026c352878d0f06) (q (ReplayFast.packedGroup 6 0xdc6235924883df342cc2b85d703de575c9969459263a17bca8b861525120c3469182c5072653acba882ff2d0e0a642ff8069079a20ac70282f719f22fe41b884fb09da2e9a5fcccf9177a357c67b8c1b06c237121b8cbf919f62f1460f818306e24cea5fcce0d16962fe499d8721314d38363d8854d0b06232c46b884f10ca4f8499d8b8e9c0b33e47028b5f18ca2f54636949d09f6153442a88d3262138167028e0d16ba13d46294e0d9c1a38e470884fb16c538e627d8b389c2335d4707c6772491383627d8b549c0b223c5ae8c4118d22f4c9f0818310aa200c9b28c529a1707bc04080dd2e5a016c3b4923d02ca4124996807f008e5a8c94482a71a16381419785db0589381615a95f4836f005400981b703391da6a2c959905d11d7e3b4875f0f5136c62ed8db09bcf0e64b864de58616047a612d017093a467a610c6c30e2907be0f78080860738341aa41ef9c0a07bcb0180690606379477996351bce605461294971841379e2bd8de69bcb38140f78303184a6054707857b16c24dbc5e483650ca259ac6f24e0f9c0a15ec0f7830316c2016cb5182c50726605461283652eda10e2706c5f70dd2545a702c05b00fe011cb5181ef2c0601a41818e0d1de658d447e9815184a13fc61081570d9a08343dc8e049c1b4d744e94e0ba7de4ed2702d26327761a94b3443038606580c136409b8a96026a6f5d209096240f268fd043093a480268ac39729c93096c268c6a860707bc02d85ef31624c0c18147018a9a082497746bf8f82141c38b46078bee1b74a8b437f8c620dfc15841ef80b607bcc2b85a90bae0c0e03f96a31bd507be303936f00b65a8c9ae8cf913a60c0c26b960304da1afc25f81ee8d7f6054b01805b00d20f341ee8c250bee0564c258c211ad21b5cb09846b285107beb01805b04da181c06f96a3021e07bc9b7935d13a660e418192db1d920f0c2838dd707a658d468f87010d7e1c42136d0dd1a2a09b41fb96169a3f1c2c3e0870121ba3f94c11470180d260546108d1f02ae0d6cb1e460780b60c0cb0195d707be3bcc281806913a6379cc109815309630840ab835b2bdd0c0e02d8607020e01fc18198570b52175c6f5430380b6181c10b810713a203b4b0183c306061c04324841b2f2d1c0603f87011bd708dc1ce82c48e03274403f80473072274c0768deb0c9e194423598a31a3e0fd43804d1fb02a2f246f284fb2cd6612cb09430380b601fc02389d30dd6580c6f39821302a13ec6f583028c0f580c02d83c30182043c06f96fb2bae3bcc1ed85b12dc2347c08780d901be3814bcb8607087138164e8810f01be379c06c96e11a3e040c4e980ed1bd76084c0a84fb306e3f5490290a1207a0ad42e39623028604ec70891bc9bcf274c22f846b19120bb4ab249d1843605324dbc9d105e226da6f2cc2d05e231b26f1c6230c4a1ea26edd66b1571372649b82ef136d354617b8d509b87193c32485c29b770bd459a46d585461b526d8d2cd0b8618a49294d97874e07426a9cd5316bd36366048d352cd634f26c1c7930d4535de29185669aeb1ec42a6970c9ae71b0c2ee4d6d9ada2fe41cd8cfa9adb0e54c2746078a461092181d207214248147ea8607060535ae56482ef17c935a636b815925064eaa6b3c2a5016e0afa6adc7c5263d355e15382bc9a9313c46a44d5385ea2aca6a8caa105f62d7a6a6c15f1a3d352e34a848e9a8f1e843cb87169a8b42b437890ae9a8761fc17b82f51665350658c82f518a9309662e82f118490f7e2fb86dd07bd348e115805b078601146bb4d1f8dba13423cfc5b90f3d346e17b82ed05ea2baa68bd57b0649342e1e182290bf6342c91e426d9a2a416c136908c9a2b09e486746efa11a1bbc8484d11858a025415e4d0f863e42d2685d6ab0b8534267179247107533f6b01923d265a4a2498b48c981ba0ba2447c46b27e2595a35fd8b90d7e4ab2415c7c50a0642ca40ac213264d202e37496848f93148cbc0479f854e249a3a1c5b30b56183235ac25b04ae01749294621808e3c4a2f1c6950a46123a184d35b01f90a7e1ca936084870d7c27f95ca8483060c1cc81ae83ab151c0ea4237802601149c7422386b650720fdc2f705f62b6a003c5cf04c20b2433b800680a3031c0e7404f848607ec0278323001d013e0fd8e0d0486013c77f8e0306463792027ce0d00a23c1c0fd82b51c8217540219285103621c43ef88132496209c0458243046e39ec6bc82230646379408d87c900a6013c35a86212b7a4aec41d8e2f29aa1054a8e92cb06de0b4c231844b111e10820fdc2431c1a08dc73d80430baa014478383ad07623ab40fd85e3250a206c3ef82411c8218a415880851cce029c07a8edc84834a144098113104e022c1b5829f04824aec2d18eef1da20c2434a8523022a123a0fdce0d046e39ec75680511e0e010c6bc81fb03fa07bc0fa8dbb056e39041b5882b1d25178e77f8e0d0486010c2ea879f03ea4a14c5e8e0310363bbc6f287df29e6556c29b94051c81090e70682371e16178c1218ead065a010c45e881b0fbe014478383ad07621d0c720862905620214055819f1d0d1d0e2ea8043117a206c43885e71dfe204c41382371cf60144783836b25761ad62138ed0848708dc73d8f0b008617540288f071af207ec0fe81ef03ea0ad472092851026044c749833304c655bc733800b0485) (ReplayFast.packedGroup 6 0x46ec4f5935514862e1493280cf12992e164c283c3078a0f1c5c28a672b06114422a8a710ca64a2a9aac5711bf946ee71c820312be261473d8a4306ca576c931857114ce218c0f38cd523754d061cc895f0f5a1c842df85ad152e1b1c3568751121e213ca6882ff0056067c00c9610923b2474488533b930a008400c850b1e354cbe4af894d14d628446d0c7b50c023682993c365041a625a98fc7b906ca6032706c95f07860f1c7064a97952e3abe1e2855f1d5d4a0e3d084d4a40f114498451a18ca253aa8cdc4772d05383636586cd1c1940d632a8657129239ec49e4fdb8caa195c91d8e7b13d93f6632a865f13f9220e178835d110538961e183c70d961b349034a9d9fb2126c7ed4a97930a143c3e6495f930a1f344af850e9513126c8214a6d89360f848214a018786126c81949b187860f141e39035207610f4816495f9362466c103855f153a0e6c4af855515121c7c29d8a97078a3354bcb8a010c6e0bc49ef495f9362466c2aa8a890abe2a7438f853b152e0f144af820514da10cc31b839b05f64f7a536c9b12336257c2aa8a89030a157c54e92830a762a5c052839b05f638924d8ca9714da0f1421784310ca22a7420f91a1018e257c4d882fb0736153c893531d80e2250298dd5712f194c5e10795e4a613117c2358a52a607232c44688cf115e60941e781e1088d29ee1e183c514f54bb632b865512da39ec4b9521387860f1c3659212a5b711ac54d52bd878a0f1c46c94ed0e3e47e2955c39d06160c92950c65f2df94a5e75e898523ce236e30088da9d7b0f0c1e386cb0d9a3af2941c7af0f5a2a5a538c56f0ada29c2933c97302b2291a932c3c3078a5cf220fc3c5083d498e1b2962a9d870f141e38ec2a4ab0e64984523b87860f1c5068d9f148d3ad61e183c71d69487e22b8948a42f0f0c1e3815902ae3b7290ac7b7130a0f0c1e386fb2942484e3668edc93db0f0c1e389dd1b3e27b24dec3c3078e27246cf89bc9bfb197c6fe5209818e365a903ca711b3e285a902d7871199480e1f286f6a3c326143e651a1878a10bc15c843099c31954670519f8f7e1ecc54a50bf93ee0bc45484e95894a12448d04a7b81be11724c2d1e109ae16fc2d685bb0b6a261474a919f14b9261685f84f3130a29ea8fdc7b329a528d6390871f146947e65418ce3147147a63de82f10d01479e32a8657149e39ec4fb51e189d2136c4ba4fd388ca1954ae749859fa626144ba4fd389ae3a544c28fd2a37703444a6498589ea135c74a84f31309467e27a8976a33715844d84e1f9c3e61da86ec56112c9433e32b8a52a17f29b427f8974a13b28c46718a70a06f081c0c281ac9fcb1c7c3d9875090a32144a684fd389fe29b27d3c3e123d107de0fb87a892173c444854f4b8baa08c278ec231093653da788c6df06a13be60c783888f9b1f348c983c32e911f367888eff004200641e1807d00fe03b412f8ef90f9a425c2ea8043045e206c3ef88711e3a37b47e94f1d878e0f0c8f0802b0796127478e902e8f9b3bfc00c802100fe3d2c145825f07c21f3489f8fd521b6428402985e90baa010c3ba82c922020acc1d991bc8f9b0f8477c8eff0032008403f8f4b051601f4076803d011a44fc86d90a1014e1f346d54ef9878a44e41d98ef89e970f0c7a583e12d353d2e1e191e707ee5a6a785d69b07c20fdc8f3459987860f1c2cc83e52426126c90f4ef9878a42748dd85d5008609d4119881b10e20f2c77c8f0b064647ea7a4c56f0ada120278ec1c32d6d0886110803b011a4fe278dc07d1dfd3c5e2ea95469e230f0c7888f15a12e0f848504f119e223bfc00c802100fe097c1e183c70baa010c119881b10e20f2c24a91e107c247f2788c3c323ca0f849014f0d8f625c22785c3c5078e47e424e90369e13127481e4f07806a173c75b82329e031ec49504eff87863e5277ec9c9079e270a608c30b06a20d3c3cd8c109df30f141e3849b23f13bde3cd87930e253bd63e097a68acb17a42b24ef1878e4114777d04f093a485276eca251b3e29fa133c26d04cd3b6626b98329daf18dca514eab85463aa606082ba9c2b3aa475589b48aaf155c70a4ed38a0e375c26a4ed1878a5e5a039c2f901a219540394ecd8dba1352765c0a504813b1e2b889729d8725ec67189709d7f0f0c1e3815702b23af650d8d9f14e919fe31b867e9d6b25046cf89509d632a6c51f8a59151a2a744c38a250caa1ed40c4857101a21c8c10595f29d5f19442174eab9d562a52756c6112b1935d61cc8d749d5715045464e15878a0f1c70a4ea99d52151c2a68a829d5326ac29f89a69d3f3a7c2a7854d14cd3a7e4cf854913553a6e15182c09d2b1b74b5846a986160c9a2f2c39903061c843d7865508d203442b8854f04824e5c07987ff0c76213c44688d90d524f849bf957d0bca20ba749c5591ccd3a4627c97c69d171b7428196b09d070e64a724e7d8aba399a73dc66907860f14074845c9cd30f1c8ce849b2359399e0c8945a9ccb38444cf4e5b86360c9a724c3c3078a194c32a845d1485390e10a8397294538161e183c5019e03447024e418f2e165271cc3c3078e055c0ac8e0c8efb03a43be4e11818e0f142184e0d9422367c52e4e0594861df44f547cb90a21f2a6e2c71f266e1eb435688b72da1342e35684f72dd533deb0c832e8e9b1d349294bf9872e5a020f7c1ef0101)))) (q (q (ReplayFast.packedGroup 6 0x25546718944888703ec4af86ad0886111c07d843d0b7e16b43638451005600641e3920d2402158424e815314d914661e283c7213911461e191de888f03ec4af86ad0f5a10342718985078a0f1c51c8ebd19c62a0c38f8751122a240cb62836512fd110e07d895f0d5a1eb420681210ae210f42df85ad0d8e26141e183c523c22fe42218ebd143625fc1af96c511fe47dc8ef84412579110e8f08bf90736257cbac80fb0d5a1eb421e85bf0b5a1b1c4c283c7241a480486e849d041a5bac2b08992887f4c4c4e0830b121510368f0857b0a1d048609080fb0b7e16b436389850a1e56942cc412187860f141e3840d08a20482206c0fb0b7e16b4363895f0b6a0f0c52c86ad0c1a5642090c0fb087a138c4af802b00320f141e381210d5a28fc53f898719c6248454681532ff226d2090c0fb087a16fc2d686c7005600641e39201093a1254544920d0ac2054a07dc43d09c6257c1e283c71c1a28b45378ce30f5a29842b6871f01f6290c73d926513d6253453582f30cae180492740fb887a0f1c1e283c301f6473c1e78a5d1b3e28848c640fb887a257c53787ad078e0f142718a2d19c6298438f80fb078604848ea851323b215844cf840d0caa29aa206c3c7078a138c5168ce314c21c7c2b6895f0f5a383446c885b24c625d2090c3c7078a138c5168ce314c215b4706895f130a0f0c22083e5079e236452e88ff1b3e1bfc508835f12e903ee07d843d130a257c53783c7078a138c5168ce314c2299c29f8a971196223445b852103ba111c38f851d024215b43d68e0d11b2196c32c88cf120624ac20686ab0d4e203c452930308f910364af8a6f0f5a38344c2920281f7299c206899f130a257c21e8a6f078e0f142718a2d19c6298429f8a970ada1eb4465871f1c1a236432f89eb0cb619642df85ad0d8e0f0c220844301f6143c8f540fb92be1eb449586ab0d4e169443483cb2b7a00dc07d938b129910361e383c509c628b46718a610ada257c53787ad130a10f4533853f152e232c38f8e0d11b2233440088b70b7e16b4363819f24ea159c1e383c509c628b46718a61081a14fc495895f0786196c22091ef0d561a9c2d28e9710d249ea21ec43d07860f1421f8a432e7a29ac237894c887f1184535443d8b7e16b4363843d0a3210fc1f0849d005600641e18153206510fe1e185190b7e16b4363843e8a3310f4015801907860f1c24d84b107c2054c816443d9c22257c29d8561087a1ab424d84b1152a261c909898507860f1c10792171246233c3fb88af02ee12e41af8edc887f0f1c21f443d878616fc2d686c7078e10f421fc3e123c510f62ae85611bb216fc2d686c712be127421e8e6508ee254221ec5610a760f0c1e2843d2066070c2198637087e2a0c2328a86887f10fc04185191c92484c54a87b725662e12724c083130a1eb4c558919121e234c46c93111d7925464a89309149d25461e183c5078e499422889511c9229d2732c3c3078a0f1c525856124ca114454189551c9311c4c1e4e058d9a38126ecc3c3078a0f1c6ec849b07c247426ecc5bf0b5a1b1c1e183c507c2474a54bc7b70afd28c6366835d0df528a65148e7b13c514c61e183c71462367c50445099a2a4b9498844e38a6214241e183c7124215846cf841f09c64cbc4ba44e38a1214c42b0841f07860f1c4908d9f1d26257c2718721072e5d6454b8211041a24c254bc6ad0f5a26141de884310be150c4818e252d8914c6015801902a614c44cf85bf0b5a2a5c363895f078e25946ec899306be2ed26ecc5310b7e16b454b86c7133e26147788bf987860f1c6cf850a8a131424298895f09c626ac5fc899e8a1314247338e491bb2299a724c5090a6239944af8bf909c538161af8e728a1314ec4af84e3130a14247248a671c0a2842724c55d12be138c5fc8dd89c733f6486789e697f31c8410a8bf89c0b0e5c1ae95da9bb3138c4af8721150615b454886ad0f5a4a5a48ed19b032a1712284c3c3078e367c4c285090f99138e2988a9712be0f0c1e38a6f136a24746cf8a7f12422a542718e7d151924862b0841f267524764af8a9714de14c44da8921144a376454a8e93151a24741b48561083e3ac44b1491d8ada484c4c283c3078a0f1c73d8a05153624743da88dd1162466c2288a7e9bb32a5c5128531136a24844af8a6f1bb22a340c4853d170a232c45b851f0a7a2e14467890306ba126c90a4dd9952e14c473e89b4970b1edc4c292db0afd24861e283c70e361c8c6ec8a8c8a632a5c5c28531152a29bc9878986923b195c54d453192be2a5c5c2891d0f7214c248ec3c5078e1c6c39196a5151914c64af8a97170a29bc298921307860f141e3892114b239ecac18a05153611445388a8d0cae247453f4921952e2e1454d857112be2a5c5c28a6f0a62484c4c283c3078e195449088dd0ffa21647028963083e1554546891114fe367c512898706be485c9d84e058ae2257c54b8b85242619540c1820501a24a2c90b89868a63484c4c283c3078a0f1c29d85450a962a3454a945b0a62560c20f81f10f361c6c52c8963153613542b8865508d21ed453f987911b92e160cf895f07860f141e387210f5a2e1429d8e9f0a8e153c20f8a611c1a2534535945b0a62560c0f881f30f36290c7028e4909aa15c446e96a914b92e169a08975268238341cc895f0f5a1c840c182031c72) (q (ReplayFast.packedGroup 6 0xd8496e89bd1272118c1e780711f2110f6010801900fa10fc1ad843d08ba4c7221ece7b0042006403e83c3078e12dc75a84e32476367c068843c89c739ec5098a4714f20bec3f485ff2d6912de73d84b7141a250423183cf180a287a25bc021003201f422ec247051911463448f1c888f219c9df92d6887f008400c807d2452107e1e197d4881b126ca7c42dd86b6107c16e840d128210f44ee843f14361efc98e846d11ca110e9228866887f0d6c16e80fb1d16284c206931d1282107c1e383c519c6285c21e89dd05de008400c807d142211dc7b0443d9cf6283450f8941041a26143de82fb08d210f450d96f511a21f9498e8100887b250423480fb1d16284c98e83cf180910361ad82dd078e0f146718a1706c20da420f844113ba287c9328a0d041a03ec4c2840d14363a2c5098159079e4d1c44888af088612da206c2f108ca595c46592a5111a4cac99893b5281a159441492ba85bb10f407d86df083e08341ad83c7078a338c1e18de51c9605540fc82dd081a467cbb3845d12924b444c28a4b149e5c244cd440d887e49942068a42887f03ec6f281f907860f1490f440d81f61b7c3e28de502aa392c1e383c519c60f0c6cf8a7124ca292c91d8a592d82266c99b818524dd0b7607d830b1e22083420f843d087e091c6f286df1c960f0c1e38d9f078a338c16e840d088e1144271895488a310f407d8de5083e10fc16e87c503d6114429d859488a310f418580fb0dbe392c6f2820d083e10fc788824705ba0f0c1e38d9f081a111c1ad84e301f60c2c788824707860f1c75a893d126a11dc1e7839f236e0ecc22844e381f61f140fc81eb2d8204444c789a3135e01a432f84612e01111e07d87c5129a5b044cf440d82aa0f1c1e28ce314e2083420681850faa201c3ff88af09c6151c1cd844726ca2532271c98514fe29bc23b96e8888f08340aa81850faa1ffc0fc839b035e0294abb440d805600640cf8153078e0f14671836901f626141e1851914c2050c1e7902f205a2804815870d07ee40c216ec0fb06163c4412386df1c960f0c1e38d9f041a0f146718369130a467c16e89f115064a8428c42dd81f60c2c7888247047237940f881550dbe392c1b48985088e258c49e89590a7e197c2069311126a232c1cf92a505ba0e22223c0fb0dbe392c8cf830b1e22091c11c8de503f205541e383c519c60f0c6cf8a71041a0da42238a7513ee24b454a865f0e3e4b444d58e15030a0e6c3ea8809101a37f448788b9106a1b3c369923f2a6649d2223c0fb0dbe392c8cf820d078e0f146718985088e160c29d8e111c29111e07d830b1bca05541068985119e1fdc1ce87cd25560c9c38681392e060a5a21fc0fb06163c442d685b500320f0c7898eac887b03ec1e183c71b3e0d841e28ce301da10f421d843f06163c4412389cd13924bac4e28efd00e211dc7c9443f887a0f1c1e28ce30786367c53880fb0dbe107c1b0820d06b60da46f2830b087e392c0aa8f110472111c4f6851914fe0bbc27184b3106e268c0f3839f14ba150c22884630a365522271c2ef2655111e07683c7078a338c01080190786111c4f889eb08ee01f403883cf1f25111e07d86df06163c4411c8de502aa392c07683c7078a338c4c2802100320bbc9958833254a22bc42d844730ee0e4c3e683270e1a01f414b4447930a1e043d984b9151a11dc537443d883e0d8421e80fb07860f146f281f9088e03ec1858f11047237940f881550dbe392c1e383c519c60f0c6cf8a71041a26144f38a4b14b20bbc259899b073e0e2414c82d510664aac3fb8139089d12ce0c28db288a303ec1858f11047237940f8898507120a6416a883325560c9c4548139096510f607d8e7b08a1107e1b0820d06b603ec20f8e7b087a034450684519386091c1858f10888711dc508443d887a0d6c106841f128211061ce8eaa887b0d6c1068361083e03ec00c8de506163c4412389391e2652aa20fc0fb083e1b7c2208e4b0879110606483c3078a033c068844713cd10f620f843d083e03241e183c5088624f44ae90350882111ebb3845c8887107c1e383c519c60f0c9328e390882279c4f889ed13fa27ac23083cf08ee4752220c7b301f607741e383c519c6035c525923b14a6379418582f103e23c4452182390a8611dc97f88bb117e20d443282d7077e0a641c98388887b28144b180d714b25d9c53d441f93ba033c06b894124ca2832206c98512c63c3422342438dbe0d520c6c7b10b0504862b6818c81f70484768865101f504860908985004200642878f1a831b050c0c641219d5e03ee121840d136a048407d843d0b7e16b4363802b0032261c0a98143151226c2206c40d04862a544af83c3078e24842b08d9f130e107c54d8a251b42258a121c0fb09c61104221854f08a21664220844301f6153c28e8121087a138c4af83c3078e269c54389210caa367c7618243142d16664af85bf0b5a1b1c21e80fb0d5a150c906895f0b7e16b4363843d01f61ab4220802b00320f1c2b09201093a054c82144418a3a03ec4af86ad0f5a10340908571087a16fc2d686c709c60f0c1e283c714723af46718a833156477c48792bd088247da28ec40d01f6138c1e283c70886150c8fc844301f6150c39f854f12be1ab43d681210ae2138c4c284511c4a2a1c32a88da88a30f141e38ce31d26265a223c3c5078e) (ReplayFast.packedGroup 6 0xf14010c021003201f428e43c5883e0f1417b8598878b15ec2c08027130a1664aec8393078a16d473d85a50b5a25ca2dac41f05e249944f343c5930a107c2bd8581004e57641c985990caa0f142d685a513720a5c2ff96650182507a2d6c57b0b02107c3dd89850f9a009c07d83c3078e01a49e5941902aa04e4197870509aa141a2d2c0dd004e26142bd85812bb20e4cae385a5131659acbec89d88b4b26143e680fb0b7e00ac14b828d08821c341238e5a878b107c178896d078a4e2cbcb8651130e0e6c4b24599883e009c4c2940688a3009c1e19849004e0f1c88b825f01f61bac386912124c21144834451d887a14722c0c41f08d611bc32c89588aaf1eec98b441f8786009cb4880fb23c21c34013802b00320f1c20f8a6b176a48c4a978e68883f29ac07d91e10e0e1c34013898507860f141e398012462107c74584d51522260c0aa92070b01107e1e383c5083e00ac2df831b19c60bfc50f8027130a29e4c1e86d702b625e2298c027130a507228ec027078613862708f70887b0f9c21e451b8f7e4c6a21ec02707860fe48bf441f93060f0c1e38d9f0a3a478421e850707860f1c6cf8a79004e00ac00c926514d6294c20f83cf307a3dc474983f9093a146a21eca7902b20834013898507860f141e3806902f61fcc455843d1522499452983cf2bc646043c0983d2776338c74985571ad910f601383c3078a10f4af7451d804200644ae807d13060f0c1e38d9f14f20564013851d15221efc4ea451d93060f0c1e38d9f004e00ac00c8a6b083e01c4c1e8f711d2612741f0851b82a6403a28ccf7107ca3dea271c3e707fe461a270c3e11ee512e61458610883f009c1e183c723020f9c7ba41758dae466a013c0210032107c03e8027130626143e6817501f61bac1e183c5078e5cf489989730e1a118489d9071227a103634480430819107e0ba841e887b5cf4984417582ea009c21e82fb130510f6013893082eb05d4013896905ee260a0bac43d19aa009c0ba843d1cf625cc4c1846101ba01a41da83b3130a16fc2d685bb0b6a0f0c1e283c712fe595c46788cb10fa213c25c85ff05164cf446482e312ee5f64b4c82990546261c4bd8a3528fe25c225cc3b5130a009c1db843d130639ec4b9846112fe595c46688f91002233c45788cb0caa3b1c16380fb076616fc2d685bb0b6a59844b784e112ee1b744ba84b7130e152406084b90da2142465d8964897325c47618ed7290510f6013896d05e2260a0bac0271306009c2df802b05e225b406e828d048e110418d817485bb0e747544027887a009cb924175930a3bfc07d802b00320a5cae3870d2c21009e21e835b05ba2614010801900fe1f3428c828f004e05d4271820d01f6261401085b507860f1c12e8d9f0dbe1afc8cf84b90e221e5c53d8a7914a627f49508a9082eb009c28c8019004201fc1ad817509c7598450f417581f610f4932821b0f8a15cc28c8019004201fc16e828f047235e42df85bb0b6a097436f84b72dba138c3d440278a320b7421e802719aa05d2271d6a70e6d05d607d92650f8a15cc3de8019004201fc14782391af216fc2dd85b507860974b6e86df0f5212dc388871b0e6e1a94749817505e244ca0bac20d13c628144f5898f072e060c3eb40278a3226143e68019004201fc21e835b05ba0f0c25c8175004e286cb3090bf2265009e16e843d01f60d6c4c287cd09721ef410680270b760f0c1e384e31b3e1b7cb3086bf0e220ac43cb8a7b1c7211ac2c388d111da146c1c983b30cfe0af228dc9852f5a0bc44f18a050e421ef44c297ad05e219cc9778e43286614ec4f88e67131d138e16e835b130a1f3425c87bd041a10f42df802b06362824193865907260ea41d384e3144a264c339943289730f0c1e386a5268a141c25a8d9f0a62286c5128a11072e51820bac7bd041a146c2b589850cb2161c46788cb0fee22bc0ba920f130a16fc01583c3078e1a2c34386850d1245b446c831b0ca619547ed8d9f14f6499c25c4175a14601a4021920f130a1f3407d86eb07860f1ca7c84b10a0e375cb6f81748a3726143e683c3078e166450d4519930a1f3400c802100fe10f407d820d06b601a416e85bf00560f0c1e385ff05161c3428c87bd0a361694193832f063604e46cf824302aa05d43fc87f710fe23b446786590a3a2eec8f386808cb30f0c1e2846108d65cf452745a5930a1f34106839307520e9c2d28531147211ac44797ad079e0bc451445a587261ef410685bf0056169418d8a1b144a264c195846b0a9a060c09c93008b4b0f0c1e385999b3e141a28ec20d130a2eec53a90bf1cf64cf4527451b85ba10f407d835b0032008403f828b041a17fc4c287cd0e1a146407d843d1d160d6c28d851d1425146e07d843d24ca0d6c28d8a0d0a3b090c0fc94848a3705643de806905ba26142308655079e57a499e8e0b0f0a1b3c369887b110221f4427888d0ffa23ac9a384452f6a1a0433d81dd02720ecc2e6832f105e0e9c1bb8a2d0286265a28cc0fb07860f1c50f8d9f048629e40fc8519290a2a4228cc069130a009c2dd87bf0a320ac473d930927ae294a28cc9852ba227f4950926514a5138e16e898506b608345048a1b144a0e5cbd644b78f825ea221fcbfb17ed10f621f843d0042006403e85ad0b6a0f0c30889b9298110fe21e8021003201f41e18e7b06b6))) (q (ReplayFast.packedGroup 6 0x8b4114822b22c643ec19d90d4865b0e4c3a7880c81ff0c0410980ed0ad600d4196822904561efc1b7844905f60dac404935701fe53a417187a10ca60324a3c833d14150dae01a830106de112417d822d045644341b590ea889308ac391844907260e5c3aa8a98889303441098229045653a417187a10ca61e740f981f928f22874224835b130111263df922326a25764431853b09ae22542258449079a102c269853714ee2a1436b815b0a290dbe01a830106de08b4114822b29d20b8c3ce970f14751c8e1968a5086df1efc109832d045a0bec1b7935326ae03fc51383c71492150429f89992d76295a07fc53b05f603fa1b7c32d04560e4c3918a270e7a0af4052863724f10c061808035065a293454786550ae208b4114822b20c253a41718957100e1e843ce80c903e651e41c88a19146e0cf6116822904560bec3de8211221a43ac861833b86da0dbc19d833d251520462779676901f0344a694807860200d4196880f100e255a407c301006a0cb42388469149920364a18395126520269d49353100f11944a347f98a9a4d4a3c5d713151d1c8e116822b07120e2c0f9879d102117961cb9876865b03a43348810860300d4114822b29d20b8c180856103da3902180c03529d21e5c115822905c607b41808594832b06544884301806a4184a74822928b208ac17181ed0f4251e411681f30f3a0e440fc87970ca61704014801f0a76165c26b93830aaa123c18087f910120cb4052842d057a0e4c3918a5b14fa28bc4d085e514ed1c8e01a94e9045208ac17187a128f208b40f9879d0722194c3918a33100e2652391c571006a53a4114822b05c603243d094790ca620344d98a9914462a2c102818308d21e2c36b815b0e46506c33a928a901b15c401a94e90f4251e4115822905c603243298721101a297c534899d141e06243d7820528a9203601a94e90f4251e440689a5150a179610285e4901b244435f8189117e264440294de9013258449f894312a6252c35f894e8ff3295c5058a41148a289c35f8a48865b0cb43fc8991132a26944ce86bf13651fe63fc8a33100f281c5158a3b147a1ff636b87af2d9d1fe611597290c6e0aec1c9878b143a2a1454c86bf14d11e2e1028ce08d7f1b5c48e432d94fa28bc4d08399040a5ca453b863719c10c063d096ec843f08ac15e82bb0c6e02940ea41ad8c6e5ca2079c3a70e9d00d601a80f3045a034e1d48326806b280c3c5898d0736081c079822d035a58a44318803006a0cb409c80d313c20f1c4f78547206d034e1cd8207030606a4052873c806b280c3c5898d035a03cc4fd839d13c2081cb14885b109e53440c188631006217c3fb886507361ef4116821f04520cac35f813913ea4c2c0d4854713de560c4f2896b0ae21954a7686c906a2276c1808157067a05cc0f3905b006a034a0d6c22d045225ac1b2835b035a27fa3c5c0f3045a5dd23a7c0c70e791cfe063942c81e71dfc50180f307360e5c4c6878b13c103ce4fd877f14061a943de822b01e626343c583a713c21cfc390874f123621943fc92af042224ec05e82ba8ff308b4114896b1b7a0d6c0d6cf1113b503ce4fd877f14061a943de822d040e06b44f781850a8e1c7c3e6969701e6246448d81390072029442c886524ea4fcc04682fb064a5ca41ce863713c25c3405392c7107506b610389fb0efe280c35287bd078e27840c187210ff21d4448c8803035a25ac0a189e88ff3153c4f447cd8a8e3f923c5c22d04560e8c77c477f87521d5e11587558ca20af239fc22b0c6e031c16146cf84563aa235fc2090a9a235c3d88585123608b41cd86cf10c6200c35f813906561a947f2875113de1c841e389e08d9f0e6c11686cf13c20f1c4f78fe50d4a1b4e1ce83268d9f4fcc741867713f50f1e0cd83c68d7f0e6c2a6820924aa3a5caba89e113de05fc1e346ab845a08ac1d092fc8d4f13b4a0340938032037c1d781650dd20d4cac497450126043a343c7570efe1d5233fc20329a2153442a96cb11a605bc0c6465b8032333232cc3cf111a22ac225878b2bc516fe00b801f00f9110e22194c88b770e9c19741df8032077a2dac139297d16b62f8828b25d1169625f943c815b13fc05645998e0a1c2c3d445818baa171c83c45318db617f2228d0451db23bba21ecf9507fa0fd41f18f90883f15142a7854b1aa90f1e116822b0e6a0e421e2cd1b15990f0e6298bd12cd6316207dcd4105f60bdc569402b9aa2354a010c3e707ca3e2a00cc41f004210f41788019005633544b6402b878a25fc00cc9850f9a0064015850701f60f0c1e38ecc80570084013c0c12dc1006601080fb0f8a009cb608018804f008420f843d05e233544f54019805603ec00c815300424994745802707860f1c22889a313360f3c806849d2301114601389852dde050c01093c50042499407d8e8b004e0f0c52c8a7f079e403221ec5990042261420f802701f616043e2843d08c24d0c4b98a430abe5b0452c96ef133510f607d85810f8a008420f8027087a1144bdd82072d822592228c9850f9a10f420f92ed0f7a218447686810c0611444b4443d883e009c10697bb10c223b442f87f7130a1ef41e1843d02f614c40ac8fdb0d0217fcbad4581883e1ef41e28027130a16048f3897f041a3afcbdd885f10c21fdc476817b07fe1a022ccd2650041147603894d2878b) (q (ReplayFast.packedGroup 6 0x9dc78349378be218421f4c3f107d110162d8938887df10041f784072a510fae770840507d624dc6c843ed87da36441f4c3e91b150fb61f883ed1dc124fe5658ac50a7e2b1a49bcec91d8124ce0088e0091132c542a48b2a904311a468047d385e2418a3bfc4ef25f1197e36b9457078e12ec34788211c75197610693c68b5f1e843cb86650cc20d5c38941f7aad207da2cbc7b113a911f64ac8984878f1b5cb4143698c8a192c4bb43578d861aec2e141df874e077a1a0c20d0f7258fa19dc33b16d613f4649433b89de13c45ba42f3823a127423e42738ba212ac3a287d32571007e00f825f0b5e16dc3088272810711b432e401f803e020a11dc6a5065503ce91f823a810724dc03d839d137e0e9c4c483a913ae0bcc9f9885b0306081c01a80cf01e6020c19d87d481e701ec1d389890752275c17993f310c6234c10380f327da273cac1899713950bce01a82c712cd08ee6ea88892535087e20c843481ff1f14928845503da165c28183dc81e7087c079846f08c2251a079c03501e6033c10f82f30cae01ec1c980fe81e708ec0798932847700d410f865704760f1c4a389430efe25843d78369030600d406b857100f60e4c1168229040e0efc431885b1c524a94a76815505b61b241a08357127d0f1e03d821f072600d417980cf0cae03fec3d80ff274508ee1ce807a843f03cc528877f06d22a644d68999150a0f1c51d87210306256c4d68205006a197c2b8807b072608b411487b3043e218c42d8e2911b20554364823b06ae28724ccc95b135a08144cbc07b07261c7c2a3892301fe4f7a4b3c2ed1b910cee19d896680c7018cacb499583361cd41ce96d89327039c01643a186ba5d0a005c3a1130e0aac6d785c280030004005814893231c7c29f88d9119606324c7c5f104521764384926b315a18c42e144b98be212e24c6c5f3310d06560ca8174803300646d8498b8032370a4c3c0192f15261600c945c8f3f00643cf41038032040a4c1c01916511e3e00c878e8aa300642a8497f803239c20ccc019033125ee00c988092f30064a1049778032628a4bac019315125ce00c93b692e30064b23496f80324dc24b6c019269525ae00c960c92d30064ac24965803248d24b1c019288d036e00c80da92bf0064a6e495d803252e24acc0192599255e00c943492ab00649d749278032249a4a9c0192559254600c9298929f006492d494d803249024a5c0192485252600c9236805b006401645c38032170a49ec2e1057d09ce114893d04e5251634594f892830834c16493d84be60e21b5c36b086509c629a8a6483ef35e470982711bf507d60fa81f68a131ecc284473d84121cf249dc2091e0124e617d93a68bcb1ecc2f247cd87361f3249ac7b31a2924c632b91e884cb09944db492d874a4b52495c20f1775248e1cd8c0e924309845fd41638b66058a2f0c2150bc124760218daa8fd30bec3f4490d8422622a485c0d126f923fe2ec9854862f170418b48df8f7e5e3246dc69d177122f6ac58c1686f704c41bd48bb807622f22f3c5d10bcd17262e48df08f4f08543d348b98422625a454c50319fd22961d098109123020c6ef488f81063982446c0831b1122060418ee690ff020c771487b8106389a433c0831ced20de0418e8c906b020c71e48338106381a417c0831b6920a60418ee8901b020c767480b81063b6a404c0831dd9201e0418eb88eaf020c76f475580320b1c01a93148e9f0e64bc7473d8f6250ca273c4e725911c8e01d95008d9f080c9b243178dc60c5a2dfc4fb2cf114de32a96668a2b1eccb4e444b86ca5852224c46d27810eee1af8b228317062cbaf436f8db25af21b6d32d25510dae21c855d084909be21f905920d209bc79e4369806a0bbcbb58034867f037c928433b845a08a40ab81591376202c4e3432d80de03e2169ca8f1fe229a2132c2ed006908f63e193fa80f71d5c03d423b90b64a9443180cf04224b5c1a081e6843f1eccc3b93f3126501ee03d873d04520a3406085be835b020c753407b8d9e087c0d6803505da1cf403d80c72b71087e0d68035058e08b4114822b13ae26fc10f87b30d9e372449b90c11cae43a488580cf04221794169836d10c6216c0f394ed02aa0cfc36483571375087e4eb8397137d06b60d689d704ca288c01a82290f1906b6116822b0712063c1328035045206b410f878d0736264210fc39b131106b601a81ad047a08ec10f41ad845a08ac1c4818f07161c6c13283c7006a28544dd899105da081c2a381ac847b08f410fc22d04560e240c783c7139626243d98207043d06b660781ad27bd08f61b483c7045a08ac1c4818f045242ec0bf8035047a269417687b306b20eec431885b10b24a94995832d121a1482196c543133908f6114905d045642ec1b4832d21b20cec86b842721a608f495d433b845a08ac1c481e907161e4c1e3853b0a9a151c2ca8a80865b08ac46f4301845a08a47884265845a08a4115838b07121e6cb2d401f803e08a400b8eb2835b18dc05282c280f7007c114801720d6430403d82651eb503fe05281ac806b00d418080ff20c2201c391846712b503fe180803501fe08b4114822b20c253a417187a10ca61e744ad80c903e651e41c887bb042a250c49f856b065a0cec1d48961067a0e9c499433d8e4208542b5818327da15344659351109e1f5419a83748677) (ReplayFast.packedGroup 6 0x42e10d810a92f301ec0e781d1008e25e26ded4bd17a1028e0f880a3129926ae4bc89aa9b6f12342284db58bb61b1a6d9c7b125ed36c60ab89409b5f2d741ad8c3498630d6c6184dab8f52054a2bbc54b0a922f5a142c577050925c64b895de9b43476c7854d9b80823ee26ccc3f5250d365689783e3227d306683890c304c6445229ec53d18313646bf58d8b87f20fdc7bd4d898b4e16cc363452b884a14ac21c406780ce06626c2c3f51f4d33d61fa8cf487030fd41c04d7787fe3da26aac3f91e79354e1fb8f1720f1354634f83269a830c444a44d37a22a0f848884d19b166097268ac0411fb933feaa390709897041c6254cef94be0d4a672d27d051933861fc8fac99b7189439b4ccd8aaa4e62660c433087232ee2aa9408991312c46db4c51981e0a32625c1050f52252261cc5d10baa173485b4c178bb21d744d14c15894e414a607c5f1133d3016aab854d0a7e30525ffc2e105192fee3d08d1897f31ba44b54bf78e5e1ccc4c14bc38bde62ca296cf7d07ce46221c0c3e1212d06de1c0852d036d2eee807919123322ee693d930505e52e160b2850697034c6438886df04b92d6eac9966d07c24262594c6db04b92c8e6e68b15a51250f2584c69925bd2a4e20e92508ec31b34549458b8ec2162a57cca5f0af12bc61d882e524a601745484acf80ba096a4bdc01b12f52b36281806307b12b160388ad695373ec41ff921c95331b7c25b4a9786ae1c4254acaa106b62b3a548c96704b526f625689bc951b26f42588c3895172a9c1ad8af095132aac1ad8af4950f189439785c292f700444bd46e599e61b942e14a8586ba2bda541c50f316a141a540c3232f3d29fe5618b172cd62c72444c8890a7a14fc58e4a7d981634dcb358d3e87234e841c88a7b8e66170a53ccb0708ca2c5a53bc5512ded1dae29194088b171dac2bc41bf837e162c10e4a759aee10ca538cba706b6331a537c4ad096246b2536c4ab202929ae4c683da94cf299c79b83e72061299e1ff83e51e5d298680a91ad093e467252fc6e70dc6170a317c62f0af12976992892a94b70d5c1954a599fa20f947eb4a578c52170a505c103141528ae51583f907c23e02520c07b12a228da51fca4102e228fa529c3f51f0d29467b783e722e1293e79183e71f95293663b835b16e9292ec1791c107ca46d2524d65f220528b64bb8710804300845164a4786b62be2522d85d146d290e03d81f303da25d40e44a419e5a05bc7c34a3f82d6408a51ecf6f2f5645d251dc2391af21a6c1a589ad0b8528e61ad8cdc946f1b043e0877692f700744bd4a358f361e4c3884a3380b641243b44a2f808e0cba516d1b907fe3e02514c3b105c217c451443198632170a515d1b507ce3e0a514c60d144f25dc4a94a2586260c9a511d68f12c92886094802c8e971d143a5912c943f0154b3e4a1b831e072a50bc94b09a928560cc853493eb11ac4fa4a13816e10d405082be804f015c013807c94230acc1974a0f86621592506c12d02cd282ea82832a941327ec02b807c940f49f46f74a05aa1e08ba501ccdb2e6a2f0a4fec9fd1786339423089fe94030bc4bd149ff86b633024fec35d2f920d942308b7a93f7090c1aa85ed0c1927de15a832e93eb117c65f49e393c627324f8c74b0e9248424f6c5d32b7d166e4f4859b13d927be2e989e981ea00ecb1089e893db03d4046954f13d127ae116832a93d300ec6f649e7a10a445413090ca844b547411287d893cb09a413a905e93c7274c17682f708be32224f0c46108be357a4eec46117fd276e31784248f1b2e045ae878d16e11e2601c87891bd92766862915720ea44c47e291390ba608860298220832f065c0c9802c91bf11ac46f49d789f611b428d48e3abe2238cc4749cf80de082c1b093b9117127364e6846b08c22b546dc8c4a939b319456b845f1b7231324e5c97f21c9272697886290865271ea3a937725fd0abe157819727c927162eb985693871d5417549c180c201740ff42f38d120bca3a6d59f0e9a580a4dfc1b103fd26f64de84950956412a4ded04720a526ee9448dcc937302740ff49b78dbe1c424dac2e12e3d26ce3d085f7067e0f6a4d8c9b1136605c40b68fde93673cfc0b78f2693635f7c7a349afa0021b1a06ac5cf0461018e06a8062931f03544c7498d81aa26322ccc0d50b3126b606a8de28ebf03543af49ab81aa2c22321c0d50c85269e06a8cee817f035405f49a581aa366a3eec0d50fb9268e06a988481230354048469981aa1a624d0c0d53159267e06a9226933b0354c5b499b81aa56ba34dc0d50d35266606a948e92af03544ab499781aa502a4c4c0d52539259e06a92e692a703544a9496181aa49aa4a7c0d5129d1ea606a92588af303543d441ff81aa07fa2bbd4bb2b6e3d9a272c207072a365498544d989b215dc62984e518a115de278980e89b32d645ad84d916b915ce4bb871287d3035403183da81ab54b406a83e90ae615dc2bc95d707c20fd42838ec081ab366406a43efa87249ea06acee107c625841f780d489930164145938688030e6c9a843f1a53e4a6a1f6ce211e090fae2d985ab0c210fa61f484d70ae615dc28383ea87d30fa41f5c3ed07d603521f6c4c907d90fa61f883e901aa10046c543e989920fa46c243f1880e0fc420180d512c3132475d495b854e170a4a3c33316810fb61f68ec09287)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x584c29784610f1a4102297cb5706b630ba0fecda109ae090c1d38bc907520e741c989d319f214bc23585f90d4a07f22fccda109ae25dc37596712b2214c42e985c304621a0c40c88e70d5e1cf4a5185072e3230fa173c2b50006022c0f780811e260b9c02385f88f1b050cc0945f98dbe03b4b70811f063e59c438893591b721f144f19591208258745ad448f8a9a2d0a1f7c39718810e2e1c5963707110d661ac8c3081176104a4c98390102000c1f785db0d76022c02383231b9201fc78980db042e015c17689992a69022e1f785db00061aecc209499307202040459545064a160424796ff12c223245eb448f891e44ca2c0c2bb04b21604a77939f0635160615d830b0bf254d2247c5db057618a44bb86bb1316551407698430bf62324133953517ae4aac2cc8579091e3aa43e2877481170fbc001808b0b021c344f3477589da13d43c64581a266022e04082b507de0e742ed80033072181cc2b808a891f30c4724408b863e33f41a880ed04ce1dd435d86c10b02123c38589ad06ae263439b808b17ea30ac1fb8fc70e4643ba615cfc30e4643aa247c0ed091e43b44e884ed1b5d0fbe00183ef008e30ac1938f1300fe015c121805b3082526415d95452266175c30896ff0b660c6c1c2864313cd30ae1f783a71b910fbe19782b50656000c040984107de175c30885b30db617c46f1967e87df0204076871507de3ffc24684bf226530366e4821712ad277662c839b17a1167ea5989dd18350fbe7188fbf20fa41947ee803d07de54720fecbc913a633e41c9839d03fa14bc618854b0b3e0bc46164a81af622a025fad073093a3f721e1d7cf094a12ac8a841fd8786274c1c981fd1792152caed41fd93a607f4aed43c3b0460f0a5a8cbf5072e3032410c47110411dd66d48e531bee38dc70887228b0316046a98cfe8a5f2f546368c650e7a310a1f6c96908b50bb64ac82e884cb014c3ba41fdb0460bdc61582ed0a9e32b2045c52f0a4a10c2001c08101da07f447e800303de1854b4840039f8241a401d8615223a3c141f6881b011602343ef90e72226000c15a8427221e069c88d41fd83fa020475c8ea703de02040fe83a70752193c3248cd52dc2099452f83550c1e5a445ad827516a25732753c08103fa3a9c75cc2bb0c52193cabb8cd52dc20364a9a830b19dd3a9e04082b50c9e1924b708cef045a297c75383549d6b3f3487a872321093ac6a3d896283fb143c0fe4c2b97920bb45f24b5185ee0bc45e48c2d18562d44b858c229d5f080c0a1854f0e9d3a9e307874d226524a62aa8589256e259a2fcc2531d4d07f630a81fc891f44641fd911c85cf53c402c94ef01ba0b9a1f4cf13125107f60408eb111fa3abc2fc826730822d8410d935d2aee149c85981f303f207f42aa87951766134c268848f07d117e691e94ef25d203742fc95772dc2389a758ceb11d265ef2759c2530b853ac6758963517653ac604094a926ba4124a318bb29d5f44640f7928e9d5b454c7e2913920ea00f404683ec9d53454c7e2912520ea3c1401d881b07da1f7c04680032272069c21391509d4f0b7c00c4e9fa2021c8c7ea4e9383de3682746c83b248e5442602c57b18090d061b283408967081c2594d0b8f5a342a00cce7300313a2e2e7864094631ee4518465b8d56196a4c2d4e913091e7e2d4879e9cd31ef47344e7d88c2614a4b6c6e912d9257e739895e924f39cc493438b8e5e0e2a60cce11183139ee104925e855f0384157477f8f6e1dfa73bc469269d39ce830801e92cf08e44b34e1f840a387a090c20302411f5e10187d6896715b42594d0b86be342a64ec49f1939269600d89a4815b1ef4056444785de111a738c4f7263d37162a28dc49cd3180cc304e678732512a732d7f52fc12576b6b895c9cc355ecc3a81368633064c18c4c158942129460a4e5b8922129c80849c98b7227226f8c8251be1110e23684428a5714ac219437b86560dec1974de587ea37925dfd5ed214125361a996d712992d765df8b5c99df33bc114834e9caf0afc1bc82b09c9338c48344e4384ea3d8a720cf7304ee42121bcc2bf06f20b12633cc5706ca2d625dfc361177d2d76633836516b909e613c919490871eb44214e3d869e0d541168a5e92e75b5c4b94e39a30a0f9c7bc4b8786ca0d745c34e2789ae5ee2712c35b198938861d48a36871f0ab415f431980f60c641c74e15826207fa618cc3116b137b66f6941325352f5e15d8bd72a6938466bc826304d237da1acc36106b22df2706c3f507c645fa60ccc191af1311603d80da97af0e141924bcd979a0e6c1ca8c44979b2f345eb431186220e221c5c313071535be10387b31add382e69c839719d1381e3d993dd255d2d265a484f5180d0e36b8f801b2e350c6615583190719252e4a584d09c030274158448f8b66123a6cac7b1240a1612490c2ff29a11b9637285788e7b0e6439e426b887e41a479f826b20b510fe21f892104ee09d47a64c199ca609846fd49e79b2a0fd4c1f49e593ce279460c4ddf9bbe44626fece3120d537c671890749bcb38c48384de3adc20d526efcf7704ee42226ecc14f02a200b2143d3dd077d09fe13f8287212609ec7c5428784fa0a1c7a0427fa2f2420413f8f6e970b46f41f191b483eb0c7c5c2811e836f06dc0fa4303ac060c0a6e4c0473082054a6e1c3f51c6257b24b3cd7912cd) (ReplayFast.packedGroup 6 0x7260f981ed03913b8611c8d789dbf1d549294d6f9ade0fec1fa83fd1f493b76236846b15ad264e07189929db7017422d41bd92ce261a0dac1bd036a07fa561cb1d07362b0a76cced9215242c26decdbd18a53a3e3ca8eda983b301c1cd8d3887df0fbc634438b9d1e5e041c54c13983a150c6094edb8f361e843724ed989561254855448989125a3c34c4ed78f361e843d186e49da347c47db45398aa214e2767c49b23213b362a78bd29d930e6c9a94ec7aa0a1cd4bc04ec392a21dda4dcc54b27a9026604c89b881ab18fc94f80d49d830f841fc8f428f5310e43d484328a331b74b1943df87b20f7cb1944e389c6146270ace1509363e7c1f08f929c2b390c7d44d539c2a354a664c35b19913afe67686349d7b0f847974ebb8a0e29ac26a4eb987a6141a75bc07104264b644954eb5ac7246cc3a491aa850f1ecc1434eb395b60e5c5684eada25a44ac3a291268da70c4c3694e4387c23e726a8cd511c0d187e30f8e429d533cd42588fb29bb72b546ed8ada94df0f9c8c1406783e207cc0334a6d94de29b480c40a383f2028a753c20515613a961098209153d3a4e74a989a9c87173c75b928498cf611463346998d32122270ac36106c62ad2708c2ab2f21381e193952b065d18d68c183e71eed025e04b82ad0c690a0613a82811e8937c6062804a8f5310642b340eb81d61ea26f2cf591bc70ff488c4ddf9ee605b480743d7a0920f5a6e4d43d182133461158cd09b875204ace4cfdb15e09aa666cddf199a377c1408cfc887f18ac219426fa0e23d7c13d911484d709bc135843f2c1d212696288492229366e4cd85c287af58d41eb95a30bee0d526b7d73307f20fdc7d74d5395420d9456c46b58be21ad24edc09713b50d4652f835099a335241ab4cb3adca095a5f6ccd117da1d3c6594d498c5a18c44b042eb83e60baa68ec12d06351ade3d496b68d631adc2ce86b099ff0834bdd4cfd9ec609ec83a4b258a8e2c92676c3fd07c63dc2666ce431e8d31064b48454987f301c1ca8ce88a7b107c2a4853c986345941f29168985b10e4219852913b52fd65fa83dc98570fd48e54c0d87f6428a1b5c39b1add09b61b5826c96a31ab47034b0196a20e6c1ca8cec88d30e74b3a446796620e5c580446588ce119459884691a391196232847116252f7632b865517b92fd695b898c80ff1d8c3ac807e8007000c0404be180f60704752439183260e42001c0c10005119e59a8d5f08ce3482546c02d025b04b470a49bd937a2a325ebc7c517c11e663d187990e212f263e0871096af155471f44df89be5f92317c1fd057d18ae315862e95f331542358c5288bf5cfc5cd845f1779122e291848a952315542454a75a10a4664b0e900e93930a0c13a90a28f4b0f84818476b933a2a4226fc3f509b30fec8a1427984f24212202c45708aa52040f681f90f490fa61d786df13590eae1ce83aa84b357dc82884ad244101fe1d78af88007272403f83e90e0e136412c81ef293202040018def01ba5f64ba895772dc2137c21c43e9800627246b9825903de60e4040807f2dc25d4416282bf29d60e7421c84331c6618cc66a897709bd0e0e1c18303aa7e0c6a12cd841293202044e4807f00065d4416282bf06061c3438784d90e0e37bc1d882590b5a1dacb7f85ab1b9259fa12cc9c900fe0c0c38383e90102526400184d91bde0ec4162839d29d60afcc1c96e10486101412c8643256a10e42948432880b090cb55895b080a08da4adc2a71d650c0e00189c91ae60b141ce82bf30720204b709133060648f4219982b119238ca181c2432d564124181943d07a6256a4f1c3a91489274e36f895c939b07fc16f8242939301fc00182bf0102143c3c6d35d0f1a24262d885a913911dd6ae68363121113662d885a90c2101fe03f877509b120961ab8bfa89b33a4c03f84d90eeb17ac30a8bfb0d5f176430844d980fe000c04096e11a8e1e844e988fd057e09641aa407fb0720204b70807f00063a4c0ef861513a207bc6dc80ed057e1dd426c8f1504ea273471881fd23fa372478444d98c2a07bcc46808113a21364357477583de0204b708e930c2a62344e8975509b2370a03fc7750c2a279c02d985700fe1b0c02388251bca37c23bac0810006278c38a89d12dc203b44e982c5057e0e7418f811f06b244cc91e88c91c661dd475649e38102000c16282bf073a10cc7198cd529525ef24e9d11907ea44523c6c4392aee036466644df8a0e29d426a44d989b20bdc26f98191779137e26f8d488ed715e4464837e8d5f592c17b84d88bf3608c7a74581807a366a1c3c7a105cf1e74351896884db29d421c41fd88661dac21c408b999a10e2001c00301166104a4c9839010207f4aa282bb0c5209b417382b10c9e1604b7f85f912c22f5c1c38c0c8bf3000c040983903fa0aec314826d05ce5264158954530820cbc1938383181916060f78a4b07665a42173c8c92fe659c4333835684db6104a4c80811e26011c192832f0d7616020fec003011607bc0408637056a0e9c1ce83a903fa175c30896ff26b217c42ff80ed2ace5b846dc824304da1f149a1899b0aaa4ada136c9d319f2278c4f28eb51792584c29786551fa616fc2a68b6283fb0ad4001808b010218dc17395d10c9e19241d3826d179207bcc20949930720204ab395bb2dc25a445ad824303fa086c9ae895706b2)) (q (ReplayFast.packedGroup 6 0x27443e2870701b610fc04540db8f8a559c4e8850326ba5744abb86090c161c1c5ab8489259e4f149a1853b0e1a135cb708243019256ec10d8637135a577415d864307261c6c06d81392f62054c1c8812102f21ef40ca83b50fea1d4c5a78b43168a2d1c35f8b3e8feb2e4c5cb8b89173d1d4e230889727362db21dacb7b16ca2cf4230939a832b0d6c1068bed041a15bc0ac97b50fe61fd43ea88f9196a1d4c5f9417994e206540bc83b4832b2e3c5d88bb7032a2e0a1dac35b041a4f7c66e4179876e0ed40bc835b196e2fbc3a78cdc82f32e3c5e2874f16950486ae88d37135e048448a891b0fee22bc432817913923b345d88477176d2726ba782f12e71048609087f702f21d4c7ae412190be0484ba782f10ea608345bb41218ea62f1460f8d59199e04824d7d411135e24543a9c7b30ea526be3fb88af02f22e845c993ad16f9036e4d789eb01b526be01481370d36260a2c8c0c12aee03649ae95d7000601dc03c825f14aa00b44d7874310a655dc06c96e126ba4f1404585d7314a17b42c884d5026a1e341954591aaee03649ae808b278a5b84add821b0b22272421885551cc2142c2288f17070116460458591266a10c22c8c21b084e142c2c849af818255dc06c800300f201dc52a802d022a0a2c3af935d2bae5b84add821b04be040c094834f057e0aecc5285ed09aa26bc4e4c4270b2a1e4c13849afaaee036407683230a162ecc4e489d914060e0474f8cf508c21c8c2cd90fe8f1b17644d7475f8182000c115901900f21e34ab3821b25624d74011822b0bae0ad43148a232a6a2a1c2f6875f1c023cda543c629056a08ac54383189e6f18246c48f3a939343945d989c88ebf1d7c79b501980f2036c4a480952aed36f678b907c8aef15dc6de4edb9b9a3b6c12e50159bd62a4a7ccc3bb28de0d0a6c1c3fd07c63e62622c7951b05073e10b81cf029e05446224f8187ce47622f9c5f32fb9125e24b8f808cbb331c69d865d174d1d2e157802c8e931d243a59160a02345643a3915aa0035d0469a4c45838a31140da4e5b9b6e0caa4d4ce5b13513fc639587c30eed26364c683dc9fb7156c9a44fd98ca2278a7ebc48d06553f4ebdb98689fa3403c24e9190975b2eb49444c5198a20a5a7e3c22900ca00b27e2c54d17d53f06b5095d312d13a8eaae8ea29f731c3430a4fb787ce40aa7d9d7f729f6431a7d8d06720be0b2483844b381ae12ca7cfc4611979316e3008c5a9f1707fc096809c9d9b2e0c1e38bb09d4f080c7534ec185560af2720c7b10b0d0b060f080f8812f025c156c2ad058127be4f7913e98d3091ca2c4a79895612548a749c9a326272488c49ef894e3ff24e4cfcf2112463c4f791a888cb11943568a7885033f3c84490f701ea1c8a13ed7951e261ab4912426f84de0a04720427984fa272413c427da28641c413e91148aef15dc7668c689bc3129c2488de09d33259c12e431980460c641584e11aaaa381a68bd1490936456a0ccc1990acd289e68b832e8c8f191c51340eb9d0e03ac0a94db18d2e262a523ca47156528ee1808a3a93ff0d944ff4c179d8257aa1c1c77d1f1506f611481bc813b02741c142ed9ce60bb21c8c029072114663e28518977f1ccc708479f9ce61e7a510c22d1441295e1158a568cbf056c32f46d18f621b42514c229145126462b68990952f1d9c60b4a5d89f6297251dc6df152d1aae1168a3a80171aac005433d872a0cf23c7c07b0f1d0e061c08bbe98270d6c6d8453d9d3214f46094317862e093c4c54a79aa82208453c4a5f94be3e7a5cac0c72d6d2e265ca86bf1711281601d8a049f5f06948914fa982de05c47984ea5841e3a927d3c2472c693e964ac92529f3f028c4b74ecf9d9e46627ced47b04a21e844b94ed78f2a3b5a7cacbeb06ba302a7c9cf7f09363dd2782ca5f12dd35b61528f04960b0c6c157825c959735b42378abf957e2c141ca8aca9f230e5460444afa4a2115c33283dc89331a8409a8f90892f126425784972075309e17d8c269f23264c4b49250960f2c642308b069f17115422b805d2e3536ee7f1909f093e429a0fdc1fb1b7631b27c0c49923fe127c81f4499a086480424c920c9efb09244b141bb92c609720d9c1bb036626227b3d27b0f4b41041fb87a49ec700548ee4f5d96ee0bc45e24265807609920e4c2e505d20adc0e44f4f9326116a7a6c46b18093d1e78b90768333066429c4f45854a1d52549cf172141137e01689931525136626f84d88d171a2c7a1d50d0461136626c913e9e6f1f0c9a14f279dc6373278ec3fd1eb93c6e2558f169b0f38c47ee4d819b0e0f841fc8d809b0f550c6c34f158f8a4b3a789d6d52e753b8e9968ee287b35cb407280e907b13c3621582ba9dc73b8c82485a72c35019e2aa80670a693c2e1d688bd17993c260f685948ec70e5467544059c6610123acc7590ec6268a783cfb309363eaa3c3c787266515de2bb8dbc8eab1d541714f05849200b24d5c15113551bee3db86fa9e032e9c17d8aaa9dff358417d8b369dfb08642b094669c03086470041d18ac20742700c561039e4b4c700492d8ac2482232dc65b12593bc601b80411e4d3bbe115824b05c2289a776c1b512652a3611c8d7904560b7c12482a5151906f63ac87630d7a06f2774d43d24ee3732773c4bf09190be66b68bcd03f60be455f4ee3a65a4124493971d05c5) (q (ReplayFast.packedGroup 6 0x69625181a5028d173e3c585cf1eda0fe48b545cf86560024023916b07c21c021f8c5cf07e224723c5c78b22dd1fd614580028fc70024040478b87ee45aa380d40122cd0e6639083990e011c4e2ec870d0e26339a184c2fb061222e23b9c08d24ba504ca0147699fbe1274843475f945e01f23a9c07b0f8218243058ec2863700b4126831a8e471e9c1e047138eca1d6c4d08d9a8deb19440638dfe81f3084407c46efa9525d2a35fc08907951a1e53c8d168cb30a3c001464180765454ae045bd84be167e00182848b2f4b2ca0986408b231bbc37a86f32169161e0238581a98e000a2abc4fb11bd14de17d846f04d914a6145945885ab08e416a44898dbe5102242c2ff2d7111665fb8a3a82d31ec42cb94c303c2076c0b4437d8f6213f4107858706fa233a21fc2f706c20f021c8c85f06fb1fdc19ec15909d251da173c7c5133a0ebc22c93431b7214a4a1e8bf518220df4788428182b213a4c04426d841601c427f87b906ca6284a694265847258d211fc0d124d219643f14195800604320bdc003022104fe2358556821f30b4219928d0af1036e2d7845a81670ebc47e408980861602043c85127e5021617897a1126100962e98f428013000c05980db0516097c034810f2bae0304012813f02f6073c22f800304be073c69b82f10cee00241f08fca801300f400483e121050026106883704be03b4391822f1026206c40f87df014e00240428089010e06541c9974f10c6079c0ab823f21a20ad485c41cfa33244548bf90cb210a3f342e982f10bd209920bdc13f00d2000c14580db0166043caeb80c1004a01e40bd81cf17362604706964f0726077c79d41cf800602cc08795d701825b8409f8e0d0f7e01a414580db004a090cab395bb04da0a042dd83a7039d0a062cf965d17dd09b600180b3021e575c06096e1027e38343df80690516036c121966b2fb2337469089e12cb905ee09f80b300060a2c06096e10486043caeb80db00d22a3c66b8bbd1c1a055c106817b03be5f643fb8c1b1abe217cb15413f80060a2c06d80b3021e0304b7082430bfe09b431b813f2ba20a04bd9828105a60aec1c982e712fa2dc40ef939b19f20e42173c35b041a32f4639865514010a0616982e705760a041ad84fb0b7e14dc32b8c6e85030e4c10a8281073a0ea40ef839127360cf45bb439197ba280459d433da7361c043908b6685cf0aec1d3839d07520b9c51c8bc485cf0b9c5c18cb717de13ec39e42e786b62dcc5c78b9b1696035c19e42d388be0d6c4fa845f06b60b4a09fc26d00d2000c14580db0166043c060802500f208ac0ef813e85a73e7cbd9426d80d2000c14580db0166043c06080250c16182403b8079057e10cc11580a10c664bc40fe802d185a25dc18a86a2804b559c30487030e1200941ab862b135a10ca012c70d2dc2090cab385ff004a39ccab985bd12c230b4136863705a50b761008506844312c478b42018dba285a0cac07b065e0c9c0948948821f030400180b30c16036cab381950442043c5fd802912d21e842838487062a0b9a087c00301665b84ab380df021e085c0ca82210052008c08a82010516090ca2c860b0c12036c12f8db90df2181c4a982dd0b72121c6a684d70e1e190c34d871b0e5a1cbc2b382b1064e10e41c98637072214f472294b5083e330c696835b1e9a57621c8c0ed07222a7476c803b0e4643e485e90f122120ed6199829a87233d1ca088db320010b7619f841b13050886014870d0e061c24110833f134218ac4c14221805216ba0cac00300ee01e40ca802d04560afc001807900ee065401680df021e085c10080b305165b8412180db0bfe18dc110841905a60a0416e898106b6287216ec07b07260a04547878b2bb509b612f826c85a70b4c140c07b072600d432b8a00844318dc001807900ee0654016807b072600d42e080df021e085c059828b2dc2090c06d825f0bfe01a422b8431067e26cc29d87730ca61e5c11087130d4a09b45e082d30d0e1ebc48b88ed05e219f2136c07b072608ac076826d05ba0a044be846b13010a061ad828118250b7650c846b1439088638681532cfd065606f810f042e56ec00180b300ee01e4012841d26da137c21985af0e1a04fe15a8f3a8167000c03b80790e8629540ca8023016604fc26f841d12ca10ca09fc19501b202cc0878217000601e4011808501b60a2c12f80ed2bae52a42878153072242847ea90db23ae40f42ea8f172c46014c09f95ac83a73c5c23f419581b652a40608853032a0b741518def032a2954001807900ee00b40608027022a214c06d828b314a5c8c32883b50bda17bc6dc850d0f8e074c212839121423f5486d91d723e61754110439188be35741b29748832b0304ab3885301b606541c882b1057e6294b918651256e17b43e38578876b62942878bc28723214c001828b28b203742128c97086506560018079004e030452a8077005a214c1458195090a0e4415f82b101ba23243b492828723295442985d7314a25fc64341958182214c06d800304be03b428686f9032a0ac415f97231b7209b46ae845f06ca0a0488c426d9d3e42820cac0c10e86214c06d80030516097ca2c80dd11920bb49588c972e5e1c6446a8fdb04da3364501846b115a2a4a0bccf1720d1048678b908881b7000c145807900d21d7c060935d2aee559caeb80d90b22) (ReplayFast.packedGroup 6 0x37da113c14b009a089c05982cf07f20f846bd8e4f1cb10b3e02682271cbd09866bc8df9066637ea113c14b01660c746bc83af0762089c6fc8dfb06663872113c3231832052c0598d7904720ec448e8f171026044c1e2828d074e0ed2059c0092545013602683231af208e41478e9d0f3202ca026cd791cda384c48e8813022637a45cc803d074e0ea4026961d1e3101366bc8e6d1c2609846b88239075e1a9418f8e81051e3a7408d8333044e01341838bcb18760b3c34681a3076e5b4a5cccdc1172f052c00743b5863a011c1da4b8f9ec6054a5c4cdd12c3a39325c1c5f119652dee25f954c9293002406c80031cfe25225b6d0252042125478b4b659326115a4a5ced712952d4e078968c969f12d41794b478b82170a5a2c2f5184d2cfe1038da2967b12c460a84ad24352ca6253804e964b5fb44e297d4960b068472a4a9d953a0fe47db4a9d9d7a3cc2517c3f9203d286633b901e92a3170c4a889ad0ef126fe0a58c4a934b1b0451743018602286221fc20d087d1b8637197628b831704370438d829626920c6c54903190c46170838c8327064c188413184123a9a04ec1310139095612d85b30452169c7d28254837306e40a589be951f375c75d465f8cbe5312368c56b0da12a1e00d8b04941300245044a7987623bba1efd24d07bd27361d889cc93231ec44c8468b8ba61a2a4add7db1e0d126611684988dc316cc370422b8456256a03fc5db00fd24a62af89288e6b066c39a979094ef55b414b4a558abe618a522c419067d28ee0608a32947318dc9c64a3394660b1205ec0bd2ea20e9c519c027057528be1d48288943b0024b924a198dbe25aa4e0c2391af2267c4e089d281630d5c12e89d301620e3a317c7c50e2e2f5c59443998a9a083e9f683992492233431b829910023b2c15f418d841e13c40c642a986ca117a013c62f0006193c15b862904565b847828009056a009c32c8003277a0aa250bd71b1b9a36e2154c05904560cbc19382a9025235b470844c5898a0f624bcc00902191b960019724855308ac1548d408d2361c414b40278c5e0ad400485db0d22009c3498a570bf65a4452583b322651a4631780090cb1085e10b8978804f176c328802714ae17d42fd862f047235e40048db50b323682013c2391af219440138cd505c22684325c6bb0f8d009e34886970b6618bc001807700f2097401383528c5f0adc08645f792d20cfa267ca0308d6336223fc64b12a21b921edc00909b10b4e001800905a6285c06096e100ee0f6c6eb84d520920a3a1edc4d1099e17dc1ed42d38c5e000c03b80c12dc2285c00482d3143211fc25f9690943318bc169800901ba28ccb48447f88fe0a3a317c3d701825b8450b86e900060d4c1168d9f0d4218bc4c5824f2c69285e22f8a1705a60d946ae80c114325b841214a198182285c169845f06ca357436f83010012000cb70824f06a65aac4c582c5063e141c38a4a179de60024b484a0187ee409a44dc5d50b8e428a33ccf17210918fe33284550bde18f62fd86588c370cac67b950485930b24821447384be000a164c3f907ee3ce482a8feb20120b2482181ef08e50b2682182c92bae11ce1f09032859340241458ff3123a204c413847320ae186c7de82b71fee0b2441d842b2071186e2399057051610ec8048ff3123a206c438825f2086166c81c83f507c2358c82790331046109c4de4473851610ec8048ff3123a205c948881b113621c412f85d50086410c31b867707ea4ae41f083f10c7e18f482790332072186c41189bd08523ef416280f50726588c33c847293eb140cc4646e18dc229da4f5cdd3093a398a4f0cddd2c3a3baa4eccf1720e1272638f853f1b65072e0f981ed0395251eb1a86ab251122f62ed80650bf60f7426283db1be608a438589ad0b861a4c34b8cf30cd226ea3b7c1f906a62b3a3a4cc05302d173e2a68b2488ff373468c434f9d5a1d24808416182c20d3a0fbc1f7246246b20fbd231093646720e9c35b1995052e052847f03ee3064052814b0ede206c4388813022607040e980491ac60ed66bc88fb02a63a8c08a83b50b9e251c77d43b5808635e424d83b51cf11f4624d8f1683ef02940fb47a3801a0a6a0fbc1d302960c9a0e9c9c903ee0c8c0e941f78fa23a741ff8d7c83a70c840e987d1018222f40fb83ad0f4602cc25b80c7179922f60fb8d79075e3a2473a8a9506662d4c03880811afd1f4606087d1009e074c1d783211af20ec44e488bd078a394c7288d7b066605c45a949c983a6000a3e8cfb903a735e411c81d303860a34082c04902a604147b142938e1a1e32082c0090209074e12f80a51af208e40e987d1052636042ec85ef0c1a1c3402783fd0942364a3e8c7d100123d8c5ca49b39d6a45f48bb874522f51adea8d82b0820f274c5cc4105820e041435b8ee10cb126be27a96ee93575dc402c86588eb3176c3ac49979ec65dc428796b700ae015410c89be93034d4c58b497f87b252020e3c1c7086502460968d1d06360d24048497d935636aa498c07b032e265a01dc03b2a3919c684686712109245e39082030306153c70d4905a8462412344c6892ad51d4eb3096c928810a263a98a4480eb01d410687bd0c060a2421f49159b42570c6b748d5a87a520476d44cd9d1e13320e4c2b50391225e2de85f104d521460b28f268f1717bc380c5d92a79)))) (q (q (ReplayFast.packedGroup 6 0x3f140e940bb891e2eaa035c7bd0b064bcc46588cd100223e40358bab16fa2d0c5c586d10cde3a0a035c8cd11f20d6c0e98beb1962090474140339c4a2e9200cc0ad017a33e42208b9701da5d3c42f886310b61fdc4698803109e006405d95db174a301c69c8ce9198a49549f093f5044600cc09d806b044902ee06e84d7143a02c661087150d76257a00cc0bd0882037420f80c101622f0400c857d27da155c5a1401989ae301c4918ce927c20a649969253057e058c333801917f502c605e80c108822e5c06e88df174a301c69c8ce9198a4f84a68822304060a6417f80690272068c929832b052e23fc7e740ad817a33e45cb804f01625d3c42f88631206234ca548a7d11be2e940568cc4816357f46c64091806a2dac64887bd143a024405d8935191e1f14bec8519052e0a3c645806900ee01e40ac84e90c5e2e049dd87050d860d6c63886e1049e253c4d680b0817702ec0488a1d072602f45ef8a33052e04141cd8521282102ee05d8393147502ee5b5820d19224d7c43188d30176155c64740bb96d60834648935f10c622540488c9113a20304a42850326ba03246459347190902466498c910c022dac0488365143a4652048cb6b192613fc648860106ca287401a846108d63214647834118e2086c06f91a50a16024cb1a968712e24a24c0f96ab017602421a0cc9108d6323c9e28c9508c232145b584ff0c0208349f48341073601a4a1b8bde926b5f6464a8935192211ac20080bd17bd24d65b5820d19220d941ad8c9318e2155c46688f9017a0ed45ef8c7b0a9a24d4120c63704812e7643188d30aad2e661ce8e9a972f0374123966111920b8c0048bfe9713319c7d3804e96db3c241f64b298abe2c26328985a960f060c1ba4b0587122c1a23fc97b00f9003e007847e92a3003c4a8497d801e25f2566c00f1b5502460078090932f003c4cb4759801e1d620d9c00f03652a5e0078acc821f003c0874713801e1c4a266c00f09992636007898c951f003c6284a7b801e3e2a075c00f01d5191e007864694d7003c77641b5801e06d234cc00f0d3128c60078a8e945f003c5844a19801e3342500c00f1a9104b6007812c8c57003c315476b801e1daa2c5c00f0b1527fe0078a9693d7003c60749e1801e29aa031c00f00c5263e007898e8b33003c2cc49ad801e26b2321c00f0c85269e00789a69347003c6e549a1801e268a4cfc00f1341266e007899e9313003c4cd469b801e1a6a4abc00f12ad15d60078574930b003c4c44953801e254a4b0c00f12c1253e007894e8af3003c2bc41ff801e07fa491c92309ea13a46934923975e136c5d2492185f611c4bd7491d9a5e34f44918c088a7b003c170898e883f14f4a5a841f1a66153469643b1895a0ec2482c1f92ef102660078099056120ae10593d08fbb3b7456a846f18c91b8641586df0f8a086caca80df05ce12bc3ee93430f3a198433295d309160d5c370896884470834111483d9f523e823fdc72b1c411e6633188248407080cb2a47898026008c28f4569802615a2397c343297e28c237dc2ff06850f261d18226868b217c42d8847109e5e6c1a24241919a2004465884f07920902320c6bd0d8a170a2cdd77105751646123883f054a25ca2b4c0231e890cde10387212d9a153c272930b066e557a290c3a90d820cba28fcf7d130910062a684008793540c9f043b5873a0eb2164c4a5094e0b221d7c3eb05da0f1218cc3af145e3cb418c805914760a2c7fd81ef20360f8c81195b10ebd0c6618c83afa04e0fdc80f43198632406c1f0901e863328bc7968fed1ff6402c1348fe1123a204c40f83b52c6217bc7fd8fe1145e3cb41d79029057a0b146888d23063218cc80e8a1907e10c6603d85c305621cbc18c43b59fda0b1ca2c8e3b2bae406a1d8c4ab05910ebe80f83af076210b47dd8ffb084e40741fb902707c2406caeb81ef04be10ec2cd8fe08763407c1fc8a0107ea0f84796902320362714411825f16da3f821d7c3f91e590eb603d86df18221aa4b8a824f0d861aec53d43a5909e248419542c180e21fec3f382c128ed0e262318568859f0bec9f9411d8a8e1c7c0c2820710c6200c42c9037035e148428f811d0f110a56105933f28ed09861d28ff0844f0a8c1c481f31209052e2c88d45211103d61248754809f013c1b2835d16f9013e6648ba8809b27fcbf18b9c801f013400783f71cbd0136027804c81671b3437d404d801e17fc6bc82390cb2003c2ff8d7904720ec414a92a30789003e02680f5001e02cc723804f1b820ec41d68e331daa3064709953113d23b92059c04f016635e411c83ad076254d467283c4809f02945cb400f81ea01347368e3707620eb47198e5d001e052c6d4803d011a013c0cf80ab0fbe206c60c82ce809f3954007814b009e35e411c828d058a1944785404f801e052c05983ad076249f4a9a400f844e013c007422787620eb47198e5d001e37dc60c85d50c8103d607a8299009a5cac00740f5853201340a582ba809f2c146e9404d809a089c1da83b1001e02940598799056a346c0279795001e0f2441e8b892c4a03d44f0404f8f32194418f800f014a02cc00f83af07620f1468d8e1d04c2192478b878d0e1a260c02786951bc11e6600780a5075a0ec415f8e332d5a003a1dac227009a374c6fb961d1c62380c73789eb1652542c73542cf9e96) (q (ReplayFast.packedGroup 6 0x49e41781a31052049c0ec81a7022a048c40585e306e1069e41781a31052049c0ec802911221734419927f10260dc444e81a7060a202a0d3c56d0ade63020d1c1a3034e202a0d1c029024e068c03d81d90eda176c448869529e6122ca848525082e22020d3c02903b2224419088670ada15bc091868f0902229c40e8e091065068e0ec83231121049e014889103b20fcc093887f105e15b42b581a703a6154a093c02911220764191887f092a202c2508757005222440ec869529fe201c97184c1098604aca79937b1052176c2b584310c4e0f9c44683e529362204001942d12de20dc3868cd8805320bc01e856d0ad6049c414802910fe12b418492b8805300a444081a307f61d5a0d1c127005222041f2880703b211044058695097e5494219402983b21104405882f024e20a42e68695007a176401484a70eae1c34a8487390eb61d943b8898900f606b42e181a10b2e1dcc41a8633101900a60ec85d90882202c41781271052173434a85710ada0a0440685e32a4a00a409792a7083625a476b85c30e2617bc269412783b211044058695105e15bc2b581271102068c2139527101a1bac3868d9d0eae20dc44384a70681068e093888103b2176c220880b105e21fc0d1843f0eb25422093c441101620bc2b6856b0b8e122c43f84ad0346049cade448b83b2176c3b6950907f60f941ff8757100e2234385805b097e236c4c64441905e12746e388a111462214461886f257e20a42b6856b1b3a20342138e3510fd10fe0ec856d0ade15ac375870d0eae20dc251816f0aa6140445988c0882f25944b04411899a104447a43f3864606b21e8c68f02463d22141c56d0ad612b402085cd3051080e312896083c7098c78b41d983b2202441781e30406126c40584b12ffa2242101c1e31012080c41485cb03b220bc4198043079621a4925840f04d310a440641e39012080c414887f03c636940e9c8c510de074a0f1c4ab1011076610188091052076443f874504d1076640482031052078c40580a507e61d5c41981d9112204ac1e8880d091612fc403932910260f941f38875110222341b4897928da016443d41d983c6202c1f987570b9602942b6856f24f612c4141886910de148c3e488750226239c6928867097e5584a7a880703b22e8a1f9c833094a00f42e593c307950dc6406857106e220ca0f1c03d113107661af84ff03b2078c3c183692c5a52bc1f9947087a315c41b8cdd51c32222a1b4c5710ade0f421a0c16f116a1402184c86f0346388a141c82f101a1744258828084d315b42b585e70956609a101c88f040620dc14188810bae0c2412f8269126e21ea141c203106e223c14183099e2e20ca140cd9d250256f2101c203101212ac43f882f106622ec409924b1b3a109c40642258a06344a101c809056e10ac2168835101a21fc20b84ab249621a40e9cd63106504ee1b484b6817348bc1fd8d8280d717e407d82c700d502c605880192f2902c600c8ae316d6082c05c80350276074c1ad836118e2308c36f8c910f7a08942ff86090c16080c64a8e4b1dea254c26b86532f961a0464788f301622194c3b4203844a17fc648801915c62dac09d8361184602e403887e9190a1ef41ad8c710dbe56540e983b518f61794431886111a61f9c42c88ed11ca20ac3408c8f0192194c10194fb08b5089605c8b6b02760d6c6388a99192a32443de83611846074c00c8ae3076a31ec1cb85e50e42217c431885d0fee1f9c47c82250d4a1d441408c8f0f8a14645eb8c8b09ae01c40ac80fd2f6a4b3c0d18bde850302e45b5813b06b631c454c8c9519220d8461183b518f61c843de801915c6179442e88f9072e089435287510a76218c46986df2b2a074c10580350a9a3904a658bdf09ae323490492c328a63762112cc91017204ec5b5835b18e21b7c00c8ae30e221c543e284d71242323a0bdc1e1105504ee00c8ae316d6082c09d83b910be218c3fb87e710b205ec038833d1916074c9348c85040702e42818d5b0b1e560c5ef88a9192a323423a972083a70064571846f192105ee00c8ae302f62daa09dc13b10c61f9c42f87f700322b8c5b5820b1922074c64780b100e211bc080830903c202940b9813903422f7c10c949283a7006457189d716d505ee4eb8c8e82772dac67f8c908177260c96140b9992600645718b6b0a6e3242058cc7b24320e5c2b18c94803301ac00c85f901722dac1b08c9119fe02c4647821b10c223b47348c8501be05ea058c01900d617e405c8b6b06c232445ce8cfe80d75f64035407585ee01d2035c0dd0032000cae380b919aa02c403582f702762eac5a180bb08d63b2209dc7bf173a10fa035cba706c201aa058c0b11a6a2e9460e82f726be2184476836105ee01d4734823928b2340205cc0191846037405c948518a502e606e80032b8e02e45e88b590af60304aef8af909f65784aec8c5706b2047c17f830b187a19fcbec8c5881732f444ee83950cb630f2058c215041a2e92056c20d02b20a0427487f30fee22ac42f84bb0f020f02048c12d06550066048801907263aac06e80bd160228cc05c8f3b0d8a1af44af4019afb202f40488b9719aa00645d38a711a6a01ae27d8d8c8033024466a80ad017a33e42208b9701ba0064019813b00d6135c5e080b10c16257c35d8bfb26b20a6427d8b4306e22e2a09dc0bb06b6) (ReplayFast.packedGroup 6 0x421a048c01d315e097c0488f16814700647804091814600742ec85f104ba0244114810912b21c04306871313521c244b0988d0aa21a62084c5f10d2a1c044d440a38bce11e4c00409183d6028c07d81f9012204b408480a301f61f52096c349014603ec19541098dd6028c07d806103f207ac0f885f104520cac1978349025a28341d3839d075262bc2d689eb2cfe1e4425a95050c161a0c34f8225027e04245308535083d04262f3813f0a6a042420f803f211504fe2b38539083256745dd41098a6a107c84594f92359028e03081eb03e2028c0b2815f315e10444f540a383d6018405198af03e227ac2ec81f912be16e42f8822906ae1832051c15d014655340f580610fea05742ec80fb0be208a4c37870d135216bc1ab86630c461334bca8de4814717642f880a30e121832051c34d0af217c411480290c6218ac0ae8061021200b405b80a2821303ec084828b1be1042611485f1069a15e4014863100c207e426140fb80c204442f8825b02ca03ec30886210e3250f467640fb83d6044431081f9027e012408480610be2096c0b293872bf2059cbe98783273a01242eb85ab25c6176430a864329d6141c07d92b50aaa07da0b3c111126d04fe0308125022217c49c38229005a18442eb8d6682230a2c2f886b92bf2138414586b90be257e4af381eb03f20a2c088880b0fd2097c0308125051617c435c87012bf2462c2e98231102e20e426b8809149e04fc296882b02ce0d241239765064e0ea41d38f132dde2d4a415c1eb03e205942818a8f1053370cb17452dabf2097c0f581f1314a142c2968165151e0b1cb17867705f904fe35c87e900c2049426b813902aa08e45558b19027e2c5cbca824702ce2bd4281891f1635202e14587e90be21ae4afc80f72c5d2026114812500c2012405b802c8d730a2c404880b23523ddc35c8a6e901720241458ced05161ae41fe8f7e90130a2c12f880910152036a7d8cec90171a942f890890c6a132c7498f1690130a2c12f86a50be220242658e9307fa3c5c79f4809851633b2403c85128791fe679f83fd21111fa614585f11eb2378cafc97d28fab1d0cb3f479192aa607235cc5d900c217c430694fb099649dc38944118be21c042ec860d00c207e4114824712be059c38986b90d2a10423c1c5f12fe224f23c0c03524a51dce1b28ba68ee3140c6ad476d80863bc22e4c5c92ef511263df84488ecf1234b1a95048ecb190c4d0475daefe18523abc7b90f6635823a3cf3d1ed625147ab47139b9a14f479345958f261652370c8b103b1160e2c18cb8880b520420246d195f611bc50146aba3861d148df468f97ee190a340c045058919fe718907c8cd70fe48c9462f85665e62313c18303ce21541bb462587361fe22f3d00f0bce0fe479545e79ff2179c1f0825f03de40322fcd6af19dd179e1fa83f707c2404c80b900d0bde208c3808fdf176a3c5a2e7c0031add14164de8505015d172e2359656806f00f401b80431e3d17261fc8e428a0b53f425f801d145e1c3c28245c7874e5d4468880c312d51676b1a824f128d165e1d382ba8b070d945bc457d851e554414b4571a4161d1c906456f8be2175c355436386c60d945b1456db0a236ba0b0c24d02c115aeaac8a4c847f05641058071047d03fe92880e701fd08fe231823e8ac71ee427f8b8c8a4b009c9ac45238a4612742538faa8a473cd42488f328a432c4c17d8d208a3b015402b8a6a8a0309d4a7044d3927a0b2a266c955303a5c9c33544c3a4a64e1a260c39d06260ca225dc25113a512b61fe83fb1f69128ea368055020a29aa24acfe7096242ba247c909057d0e3e05b838e8917011c4e5894b00b6040a21fd6c307fa10fa240c0c3009511ee49f85cf165615045984479826a0caa220d069224208847fc437986f2269a21fc3e31e5d105e3438f46881f355483843f392da142a1f2c70d11fe214c3a1871287a30becbc143b1a5263a2a1b8c34b05190da620d8c4086833c5c79e4035858e00d44ac4337851e0a5c02c8e98800b001419b4309800a5b4a182c00529d90a0e002944483cf00140f34281800a1f52101c0050f21076600288dc83a7001446c41ad8ece1d742bc413380863452097ca211299049e0d9946c820b015ca3640af982a2cf41d8904c805317644cf85c2800b074c3ab8005035a17bc38081d8800b22041ff8837111a080c0148045110200140ec88071066016c05788910b92204c44e8127101612fc5bd8ef3025e04cc4d1807c815f00a4001946d17c2041405789be84d32c5479342038eae074e1fe888d03a60fec44041d3805201140049401035b201c002c00507c61d5a0d1c9650bb2629410185c2800b076400285d903450016002830483470f944404005834621e444281d9000a202c01483e511021c340d695090eb2224439c88290506103c134887e834707641b483e503a500161f18757000a12740d183d1113e21dc18441a383b2068c44841ad805207643868009132d0016002886910ea22741f3836907ca371c0d640058ada15bc140847b08f200142ce83ca835b06b4184c3e506d200a40ec830511021c34ad88009132e373a182c3e711190a0644f887706d20f9c1f281ad111a0f9444f887706d207640e9c87b2b6222020d6cd8f1c5a1fd478141a786b61472093c49d1b8d00a60ec80291122049c0d1c32110cd))) (q (ReplayFast.packedGroup 6 0x27ea0dbc005036e07deb43839d1b9106de0248047000a00ee1eb81b707b23b8ca2c816525125aac317803b045506de00280470092004ca9a831d25125d841e2403b8c9e0b12002c011008e012413786d5000a21240088047036e09bc01d832900921b540028017002637641a381f7070e0bac8c543878022005c0098dd9008e1b041918abf14a107de29d82a707b21b741db838709ae07dc360870d052e376a1c3c0071dea563c5a48bc10a9e2c5a0fbc2a709ae12fc0fb838c868f0044023826f00921b540028347070e3dfc1fc9198870f005c0238049002206dc13786d5000a004c6ec8347070e00ec15383570d820c8c2f78abf2fcd0ede00b80110f8a0f7c11283d306ad0e1e2718ced1c72462c1f28006868f004400b80131bb206dc024804704de1b54002803b065217441a388292bce293c71c94812c5e32ec4f483f907c23e3a1a3c6a5054e1bac1ec8225068e001c25f8387210e126c1c6c06b14fe0a3414b860b14f10e1e2068f7507f246421a3d58f094a2c5a01dc011008e0ca4024826f0daa001401782bb1dc60c8c424918b2bce1744942881b0fbe00ea194c25f054100ee1948f2300763d42194c5d107ce3f2cb1290f285d712ac035825f1e2e579a002c011002e004c6ec94ad009204e417583b7000a0bec53891a1068e0d6c5f7832919b90d1e5a58329178900161db94ad15120d1c5528ab3153e468455b854f000a19bc3a74347a95a0d6c55e91a115fa0ca62a7874f1472399a175d7c105f62a2a0dbc1b714060bec57d41b78092011c008801305d60a5cc4185d710a637bc2ec8743051a097c07d81b71d7e001c926843924ae369c74a8f172c0d06de00982eb052e620c37785d710a637bc14682bf05be0b1426981b708720b140df81ff01b614aa0dbc4c5087206fc2c481b703fd0bae30a88fd1b210b9e0fc83ae85a317745a342ab85f634d2150ccfd2b6d09be1e28297051a17c412e42458dbe182c4a942178e26089203dd5a91266285201bc07b006d039eb9e801f16c9036ea4082bf1bde0aac202407b811201ec10b80db01ce51b206dc01f1c9e036a10bc07b0112002438a8323146501ee13780df00120224017824500b6181c25b807b2ce21c4451a92510f8a141c75c84bf098e085c18e86a32512196412e8f270a4a35cc97842179e7606d410b407b81be1c2c35d86c3064601ec4b485f70c560d5c6698eb904360b9c4be424581be002412286bb0d860c8c03d83ec84df0224017801f00fa020493e8f63171e016c7a781b32902198433295d30b865c14a9a4245ace236e2120d23d1d62580a114d81b05460baa0f8c4dd0a1a001a0d2c3a70651068626b8d5a82cf1b0414441498f66108c7f241478f5a24043a841198e7a153408bc2411cf5045622a8b6502520e1a01fc2d32b3900060b38ffd000244fc01f816f222900fe838803f228e08a42ec81f102ce3ff4020800113de44fc88a81170fda05242498147022a046c89e910d063e448c0d281a122823f0c2f180450932575c4f3411790323d2c12f893713c900fe0008e6508e6059c7fe9071007e000489f911502de174c3798c9d227a1a9419582ff095227b49388813103620640068119022e209c3f788e7109a051c35886b306ce021c10393f30b461a14198885f10c6186c42381e721d60d1c16882a08453000426c41678002059c26c41f1800239920b3c0011cca00247328e4f13cd00061378229000209140f897ed00bf53fc2d995f929fa017c535400183e208a47fe8167222a000424684bf2fa909160b381f1048a451c1a6c29704f31c3412dc5d9310509168a084ab0489059e114816704b609be0f897d484b712fca7e801d25be16ac34e86132dfe190a114d13d0452451c24d824583e209bc4ec422983e25fbc3c597d483e308a47fe81f102cd08a6114800902cd08a6023807d0006016c8388047003a054c37a851d2282097c78b913309560a4c8a34167a0e21754021827902ce5fb400186591cfe0164899946d0bf6169482495f901da037c89e843b04523f0cabb962521d6009c8a28f1724da126c89b850f228e18cc1ab4229871a26fa0b3c27902cd08862f795f882cf059c7fe41f183e2000c89e849d04be27620f8d1150012007c09c81f10bb21c0438685b10bd617b4a8483e50c2a1bd40d6914130e60fcc7d78f9483e311cc8388221228d059ebf7816720e2450c1fd913f1e2e127489e95192265059e31e913280030004861910d023604e412f8f5f02d60a5c83885f10baa49c44f784b10e02451a000c239051a443411c825f051e41c4199811b02723d2c409881b103e044c3f7856516820c1c897913d0b42208c122913f13de05bc000415f9f4220f46ef415d84ea09ec7ad413f827e5ecc2368a46827f11bc2358af706b62ac2096d6912b863642090cd4309fe00aa003d1931b3244643358f77000e469c8c9800304be4224004801f07c2460c2f786f92bae016cc52898b02421aec8d48bfb1d26587424385e7008e137a003c66b1eee1c6425c91930cee19ac7bb8009003e1c6486690892eaa001c1f885ef0df2575c87b918f0c1a106c20e94591c664bc450c848b0981028e3ae98a48123028c1788ba6802b02442ec801d0be216b4011801504521c0430687030e264394084c80d0c69024600e85ad0bce024484887f92bce50f4a7e84b51772) (q (ReplayFast.packedGroup 6 0x145c08d8335060d0f4624383372b1a03647b18095107e5a445ad8da128da1e94163825f09ae56745248499113656fc409882710760f440268a0319b219543dd946a87a30364ace958d090e3d8c04a889b04be51b43d28b5b2b7e206c4388337057e007c324828f04960aec0fe8a5a866f563406c89aa85bb2aa41ad8af283fb0c7c7b39590825b1a041978db10649041e1e88d6a820748ac63f82ef1605036606096e12b765634001807700f2097c0768da103fa009c24c82dd05a6086cabb93c52562036408184310aaa15842c48949025a5ec41478107066e097495b839d032504b610d828f29c604b44e08929073a28ca096c50b2a4e11fc23c84d4820703b4ac6800304be07f4013849905ba0b4cabb80d9278a56ec03b8427268638fc3c9849304e239fc4a4812d020604d46c4832a85bb563400191331b4252046dc935d0f2e1e741658a332ce207d419b41fd88660afc05080db2b1a000c73f8433087201e46d08cbb014207f416e847c89332d6c44d8a492c4a2962249c47d090e563403c8da12aee39fc06c8bf90a15121e001958c88ff1e543cd87a10dd2149419b447d8a1e368223dc9091bdd116622c846d08de2ef222ccab308d62ac205dc72d0e6202ea211d54d1fad107e464847e882f28fc51e44118bde6292206c5ed3149067632b87d280c70674031439f873e304418596db049e48b4399845887e7078496c43c79d0e00141804123a8ae0f1c091865e87e319443bb43dfac4e4de21e1c75b0acd0ede8af84b12009065e1ce830b255621040b08049032e2c7c4ae438f91fa001a1c6c6ab238904b64fe812c87171bc48534179873a05e21c3c649071d08fe274823e81eb00447ce4095802203d203ac36100e9004e0098094821316dc084431b8f7a1d5a0e7c9e5039d03ae49980ea801f1914007416988da05a2116c22d06350d8e0118a868527193432341b19ce611f2093c7c507bd01ee03d8127008e2e3a03dd46d00b2196403d870d1a1a1d646c4407b808e51b402c80030cb2175c504851d24fa04140d882b70c52007c193829313061a7c35083130562516403d8a6486a3034468142938bae000c02a8629192e0ac453d83851342163428741b1808e06c45c742018d1e354432141b1a8da1bd402c81b1052619620d8c05900b6006c00f80470362143c283820107161d9c19341b1829e006c00f821912ae06c42cb41ab88f611bc3a441778ce2423a005ce4b114a1b9c371800a81e31efc97c88d710ca050c2a582090af6505c39180f1119e23343fb880102ee076c0d543478dca31ac56c8d43065311bc00042eb893e1f3214ac46f00e247ec0f0829485cf2b145af429b8d761b0c4af418f865e005c79d4181a7e60e6ca1286ce82f3063c1858912812b008c04a89c28217437c882956323e900be00384a70bcd0086ace8000802f005c02480b9063a0b1200bc047005e012405c82bf0026005c3168bff1bdd005e023802f052e0a342f8825f009202e415f8021048e0b7c00b8d0d00920014023801102f23994287810b0da200020bccf5902f25f4a00bc047005e0a3402480b9057e0084153829704be005c30589831452005c4bb8005131e17c40238049002600446ec829b0c861a742a882e7044a0602173c567083e105a14dd4d71f6617048d7856707863d1a010c047005e0a5c14685f1009202e416282bf000a004c008825d06fe4a2401086431f650086023802f052e012405c8013004100be02480b9058a0c74023802f050a09ac00898af2512060600894fb000a011cbea402f809202e415f8299058a0e4c0028047005e005c009801102723764a75839d063a0c8c0c08f592fa6602c0bcd12102f20ff424d94fb000e12fc88b4181821a52b414d82e70302319c5698b590dd601c43a342e796c62b6c1b180711e7a3d5c3458f6a85372ce455c807106b63c8479e8f571ed61e8c502418184a6153c5688b5506b61ecc0388e1f1e7a3d5c7b58181053503ee58a8f108173004400b80130172175c0028047009203ec14698830be219244c5897706ae0b9c3ce882505d60aec18e86a329fa5f52175c2b5144a26d2173c0b9008e175cc418017051a17c432483571316001417382b5064e1a7c3218e6485cf02e4023828d0bae620c0248011000a0aec18e82e70e1e5f542f885d729f6251c79342e79f665fdc77189ba81f700140238b248173001402397ec80773cf41ff9078800b011c024810d000900864298dee800b011c024800501f600ec010407fa95a01ac17381fa8043012402380110026005c00280fb00fe376409c802107260c7419183a9295a02e422e97952eca3c4c3d9832905de0bec5f282eb18fd0ca6b46977305d7153c7338a39122d02e6a569289078a01ac0fd810901725fc415f829905ce09d460b42e7836e094c5ea82fb1571094e2a78e66836f2b4417d8c42817302e4283850b02231f144db41098b4e16c41298350804303ec162953508ba00842d386e704a6199c17385fc80435fc408482f900410426bab898681f70e7436a86a918220b141e281bd021101fe00280170026011c02481b701f60b1415d82eb0c520a8cbb386a9078a01fc084c297076a1e3207dc1b7000a011c18e810909c6185408f80fb1e21042618e92890022011c14682970222047c285810885d754d422e82c50c9e138c173c93705ce) (ReplayFast.packedGroup 6 0x190400784d70ef60e4c4a0435186c20bd4173434596320d8417a8d3d05ce19440529652865b247407c958306a1059e067832c81ab059c0918ba706c203520b3cba702ce34ec1b280d482cf19440b340d581aa002c67540d58dea302406a86f51f22443a06acba700d6097c1ca819f0e72063c3608d3b06ca420432880d522f5075e0eb81dd1632033c05880d11a0650ec675945904724cb414c83d7181219a40e68331072a29c45348345255e5d0c69e8d3b052626921ebc1df0dea34f43d98397068a0ef21d6c85f108e218c1cd8b1904220cf41d68cc707a2079c0ac8d291f4e5a1c3749795066a33aa1e8c0cf01a202c46348d02875b217c423967b295d0cf60c1818519d634bc1ce899514e61bec663413b875a5e5458c821114d204ec69e87b30782217c3fb8ba7067a0b9c28c8d28875b2c6405880cf2f2a084453481df066e302409d8d3d07364fcc538885b0dbe0ed4675872103060a0a09dc13b13c50e0e2368d34866f1dcc69d433584221c842f2828310b5077e53881df174e0bbe534836106ca048c69d9661107e5acc153898283bf29a40ef86f51a7a0e9cbca8ba706c2048c1778ceb072e37f2177ca71174e0eb41b28d3a85cf275c69a42d58ece26f2129c6771d89094606f97210a263a120e6c24b28b1068e1648dea834315246d9418d8e4e1c944c18a34805300a43848d0c82f319440bc818d0c1236220c6d8a50d76068a0bcc01f00125be20a3c6f92ec1048e129825116be315419a8bd5024605e461b818d068e1ab427b86cd1c0a07341af8c6518c20cdc38f8146831b2d7c0bc8c3702ae048c19a8bd504a21b9456b820b18aa584c957886311a6063463281a104a22d7c37287b305ce4eea0bcc12304a2315416a8c652c161524aed877518aa094416a8c650a92582c091833517aa2d7c37286df29120f140bc812d1886142431b97510187030c05a89d285ab048c19a8bd504a609443728ad716be082c3d982ef18861c8419b83830eea1b7c1e886a50d761b0c3a8890f1236213c4329877078a00d49b1828303120b521e8c7c50dca1c443f182e70ac23e221c1c2510e42094c3d986e515ae2d7c1058c55255e217447c87510a2a1a941a386df0f8a1c443f182e71edd0cde1288c550a860b5639f8c6082470cd45ea825304a21b941cb8c43024605e41858c29078a3be414c8efd0dca2b5c067825304a22d7c62a8c65031a232c95282d51821048e19b960b02450cde128839718860bbe19a8efd17a9048e5af8c3702ae584c128839718861ecc19a8bd504a61b9456b9477313e1fcc1e282ef108a22ac11393e705465e4c0918ec703f23b8c3cd84d518b9073612886e515ae2d7c1058c551a160d7cafd8139039a319219ac2510736094c5af8c5502860c640cf82510dca0cd462183370302061463089952c26443a19bc3c5000a5ec4113433584a22d7c62a970b068e1ecc0cf8e871266153c0a1818309ca0604b09800513a5094e12886e515ae2d7c1058c5507260e9c1ce8bd518861ecc0a1854f2e16060c390825324aa13941a3818105321ffcb0983c5265a1b7c62680d10505094663683a918da1bd45ea8b5f18aa1b9456b825118ca582c98780f11886002cb09425198da09443608a5484a331b45af86e518aa1bd45ea8775068e13dc3dc8143066a2d7c3728ad718aa31b437a8bd50eea0d1c27b80f118ca0f1412886511ce208f42a28c60866b0b9c5c641a58d4a0692132d6270bc909460cf86e515ae196c5a2421b9cf6233447c8801119622dc2a6839b0f66083474b871f139252c49bc814102cb48fc6f640df87be4fca049c04f18ce097c0b2809304a211bc06f8fa72f2a000206fc50b17662a4a049c21b0126142c06f423f9ec649f400f807d12d6264c02d8c5e81bf42cc03c807701be1e54257841d12b905966338069009e0f5c19b80b1047e094403c821b278a01dc0b2850b0fd6149c2aa82f1066a2ea46958d051a7e302c0ac84b31a6105963748165175a15d44ae423f866e02c432b804f071208fc1328446866f319c0278b971712094411fc2fb066a2ea4695823f1a090cd61b28ba11cfa2e4a128cb1b06ca2aaa117c5ab0b660ea43288a4083fb1b64351412d8022006c128897281b75a440968331022656cca408487066e036400f8da12b1a07f406d828f0c9e01ec02c971b1db60e0c21385b31ec61b4409f967f0e162db2096c1132b660cdc06d80d9022652046d0958d226601ec70e92ab080a08ba089c487066e03646d0958d02265a44147805928da07f401f822f2b9204b415a865114960cbc19281d115964aac1c285990da108be19b848701b25634899828f00b251b43d285972eca041c06c81432f2907f619b848716b60364ac69133051e0164a368e0910361f7c04487a507a207f452492cb2f2a050cbb241fd866e0364ac691332d22242450382b50766292a096ccc1007d044e19b8da101b2563419a805928da02245ad848704be08bc40d887102262424125801f00fa04b415a81fd1982296c28743d1866e296219ac28f090d0c1e2cc86c682270b1c243833701b2007cac691331ec60254a3682bf051e0aecb4886490c9e092c2e18683107e0f4408987c5145a5a844cf41138f4a2d6c280881b10e2204c089882701b21b4457d804d1406292432a80d1074e0e7441d8bf1295a160c0fe81831862))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee43c5817901da007c38685d90e02214c3a196c907ca17c422680f3290210e42178013084a257c0f981ed0b2a14d2079c70d0f1a3ee4079844d0e1a214c0bc89ff299a5482079c0b71f7205e4076801f07ca10e2077c5d90e1a542434a83a91f721e2c0bc80ed003e03cc07c8439016e0af431980ef0a1d03e6076801f07c903ce7dc817901da007c1f2842e81df08f43e18b6d084903b60048278815702ac7b940d5926e09aa055c3f507c2001c3c58f7080eb001c02f8f7080e71b7c12b406d80da01cc05582472e9a3b8c1538a290b5601d2055c07300da0ea46e68289058a0af442981f72a3d01ce039806d05160ea421e8289058a0af4429951f04c2143a039c06d048e5d34039874300eb0ea47034073934a01b649b86f51b5a0ea41978327025224cc9c3801712c500ce94f9284806317242588a9c8033006437a806c803301b40cf801919d2003c3de8b1704220aac00f8d391c161c842f2886310ba1f9c44a88f9174a00cc0ee81db0312061c69680750aba035435282870ea218dc2a98073118e4e8c08087e1006202aa06ad48d01aa5a2c9e7840b1cee340206ac72d146a3bdc4c184d7139e314a03ac0a508de23da019c06d018e00646748d391c162c5c15585e510b6213ca6782ff10be1fdc036800f01aa04e407683a7174a48cc08f803300ea3f22076cce90e42179442d884f06ee0a6442e88f90f7a14ec0e293fd29c9035658b82ab0bca216c42794cf05fe217447c8721001e365c29d81a5258101ce10f882080db2c5c1558019187e33a4603800f053e216c42780731a724f8414c80d510c6200ca6887210fce060c1088a6301de03b435282870c72540c0d4811b08de1ef49d193a501fa032c066829d00da20b2077c1830272554c0d440ed853e0e9442d40d5962e08440078637004211bc996819d016101d61088cc50066055c14080ef02e501ce007801919d22c5c1558c07053e216c4278863100630fc3608183075219445848a370a761c6c985848506e9006600787bd162e0aac237801900e602c406783b5198a069c5d24073962e0aaca1d80208033003c3de8b170422314c486807301623404a2c823900ea2e92007cba700de0064007812280df01bc19b80f31812006458c8a69174e29c41e886df05de0ed4bce813b19d618241ca8183066a34f43e083a90d8208bc0c6878e815b182c610406f815a34ec534806f0f820ea4360818d07e101be0798ba700de34a46048019163234f41c8962a815b2e9c0378d2901e6302400c87b9015a217c4318847120613ac06a85ff075a34f2037c019163203cc6048ba701da34ec3dc80ad10be216c3fb8903109e03e439c83ad023201bc09c8616823317fc69d86a511ea1764a5b896d198d01be0798c09065e0cac1ce806e81f303b469d80ad10be211c4318d3d01ab2e9c00c8b1901e63024102833d07520354663815703ae079a076c0ed1a7a19444d240ed974e006458c80710e7203b469a85030f8a03cc604962b10ba23e43d986dd14d2089428c836f0d4a260c3e68d2f017615e433086631a060e24bce880e81db34f40798c0901da1002056c7b900322c640798c09040a2cfcb1583bd2f2a02b469e40f3974e1bd469e87b300322c6407c8071001e048c0798d35125613ec22188cf01621fdc1118cc71f4e077c283800681e700640078123163201c437a8d3d0f6629a408c81411a5213a40ac80f3073e33ac1cb81df277503ce0ac84e900322c6403886f51a7a1ecc1088cc714e235a4c4f93bb079e5e541cb80f31a0505063b881198032003c09186f51a7a03e458c8d3b2cde09b41b29795074e001c2858fa7198e19747cc839705fe089c67540f980322c641c1801916323c5408c979d01f1046637a8d3d00322c641c495831a5e1c7c5d38f151a760d943f5850b2cde4b3c3cb8071001e048c10c821101d2520466995f9133207fc675817f072e5d0c225885b02ae213c66383770532521a07ccd3b174e0d9400c8b19042234ec6d1885f0fee2e9cb378071077609b47509477198e34a40aa86e91eb20d543fa984681e750ec67540ed803211b458c40bd842611b449583f314b9006600c97d91a79006600c84d7174e59bc27d89d11a69006607980191a5e030438f87b3174e08340768a33017a0e4c60492af030a151c431885d06d6587c401885911f205040d7816526f103ce00c8d2f01822e9c076836114e20d940918d3b03be1b7c6049595043634d49ae8127143a036200ccba7041a03e460480f32fb234f400c8a7106ca265469d8ceb16ae046469a4117822e1cf200cc0f918125f6469e839b01e62e9c10680191b1a58ac5ab85552b064d0c42f886310b634ec6818795108e035c19e8e2902ae331c4ca8ceb0e420a0a079c4d701e6155429340f9832215745bf40f39a6a13ec5d340ad8cb61d8a037c2ff29a233aa007cb1906c20bd4173836100de302400780ad068a1f94430962a80df2c64037836104be3c540408fd30c2a3dea056c36116320bd410883450f660e6cb15886310ba216447c890b1a06560c69780df0a8e1c7c0798250801f0d8458c82f50422003c3f2886127e60ee459f83c11a7a0e4c1ca8d3b0f5633ac360872b07e1003e58c835100de0d8417a819f042229a40b380f9016203240f080d11a06520492b8669079a02b4694832d0836334c3e1855f0b1e) (ReplayFast.packedGroup 6 0x1e62143c01f050d01de03b845881bb01dc06e4251803e094201fc077007d047e03b811e8333007c0cc45a1803e297a081c0770205046e03b811a847f01dc11f44a380ee128a00cc077003100a600f802887db007c1f6439f803e0e7a05dc01f0175166e03b8a46835701dc0d5427d80ee09f2100c01f040101ee03b807a8b2b01dc54242dd80ee0b720cbc01f032d03c603b80f0804301dc0104245803e09122c6c077171d06de03b81b680ff01dc03f4115803e04521b4c01f06d1162e00f8fc084df01dc1374573803e15ca2c3c0770da104fe03b813e8b0301dc565457d803e1a3a2bcc01f1049048603b81208a4301dc290457580ee15f2245c01f091515c600f85c6820b01dc082455d80ee2c122acc0770b35154e00f8a5a8aa301dca5643af80ee0eba2a2c01f1bb114e603b8a768a6b007c4a8410780ee041a0fdc07703f514b603b89808a5701dc3af452980ee26aa293c0770e45119603b84648a4b01dc3d3413180ee04c2075c07701d5148e00f8f048527007c149451d80ee3d8a28bc0771e25019e00f80668a2b007c7a744df803e137a289c01f1325143603b87dc8a0301dc77f44f780ee2b0a17cc07705f113ae03b8ea488cf01dc23344e980ee2a52272c0771d65138e03b8d52837f01dc0df44e180ee2a2226ec01f1415135600f8a2289a301dc4444357803e0d5a266c01f0b5d131e03b8d42805701dc01544c5803e262a261c01f130512de00f8550896b007c4bb44b3803e25d21e2c077078912be03b8e1c895301dcbca449d80ee2bea24cc07715c9125e03b9764892b01dcb984493803e4392243c01f12d5121603b977088ff01dc912447d80ee49f223cc0772b1d113603b959c889701dc5884447803e255a10ec0770439110e03b8aaa887f01dc559442580ee2b7a20ac077125d01f603b807c805b007c016440580ee2ae2200c07716050fce03b8aa687e3007c2e143e580ee2b9a1efc07715750f6e03b8adc87af01dc57743d180ee2ba21e4c07715fd0efe03b8b12877b01dc58643b980ee2b821d8c077161d0eb603b8b0a875701dc55443a580ee2ada1c8c077165d0e3603b8b20871301dc569438380ee2c721bbc07716590dd603b8ad486d701dc550435980ee2bda1a8c077162d0d1603b8aa2867f01dc576433d80ee2ac219bc07715590cd603b8aa4865b01dc55a431780ee2cda183c07715910bce03b8a9e85df01dc56342e780ee2cca169c07716690b4603b8aea859701dc56042af80ee2cc214fc077164d0a7603b8aae803f01dc00f403380663a2a13cc6ad0fad079e6178c47179e313c3fe8c48801300242c341bb8df250f414741a580b60646004946c82bb0234715819f0c3a21a4436924b2522105492e85112a71010e0218745095609e209bc1371e8101ce03985f1034901ce0398b82826f3dbcbf38f83026e3e340098a52826f0574bf38f17094a12ac24d84b114563e1c7c48f8500be0c62028c219032215641d38050818310bc4ed843880ef0024b9240279b76552c84f400980121964001825f00ee079c01384d9226616941fb907922961f448af4077818228cc0048659000601dc9de96e12b760a7406d8323073a0c7c2d2943d0bf609a409b8483062206ea143c287051d0a7601383da85130fdc83c42878bf60d5a141c287058a4704bf39093050630ac06d85870632380c71891cd093a109c8e39519097e18fc7794287afce01142c08283804e44a2140c1291f8d09e61d892b884c3400c5488ffe8103079c04041ef83de036a0d3cd1f093612c481d4195a2020f8c87e4167834e0e32093c207072a0efa08fd45900410436a1e85fb100e3c9c2fc84d081bb2bf41ad8ab681b30c3c12e407980260caa01fc00f08d60062013c027271603740f380c1021a55dc16986690a4a53ac3d44027818228cc06c81e701820654086807712f2009c01f812701b5009e01380d901825b840ca810d12f2036c03c833f083a106c1478e57023e373203cd82b0865009e0608195021a01dc03c95bb12f2009c32c81671cfe4db418b8a1681b303040ca810d00f225e473f826104f219640b380d9083a0c5c6e6427984c203041d5426181820654165833f02cf0304086897902cd095e7078d7484a30a8c1ce8193012a1d2a117d3e707920abc072818728c9088e1648ea8843f4c8c2f3421b85921252104d635091a3c42102c35907ce07820f3d72508e6079cb9241f7981a42820f3c0090182036c519800300ee196473f81e7209217ec9b7935d03ee0afc6d8826883ef03040139797087210649f141e79cfe030451980db209250f42fd936f26ba079c18e82692512009c484825d0bba10e41688ed7127a162c2b341e781b650f425a889b03ce1afc78b8869214e3f8c606889d05e640542d2909e83cf41240d18a830b4a143c3cb87c1092e29142b341e1a3aa126c8ef41df8f0e36520eecb7706b631e20ebd4591bdd06a63008603068d02f603880bc834f27c42b8419991f624cc0cc41a58e061aec29e876f0f0106769ff8578831b4adc1834187802e28820b9c28d02db14a4aeb416781b6412432c4165841a055cbb4872e82b34ddc7f241178412045a0a0c3fd000d04eea91848d064d046e000815f2ec904661d382c281df004c07740f9887e3afc0b5852281e7274400f85af01fd03be055800701db05b42f3401381de)) (q (ReplayFast.packedGroup 6 0x195c31b84950cfa23cc432833d06b6149a071c0bf1dc618a407182870e29038e77182a5056a05e40b680e1851a030e1248032817f02fc01184950186004c07081471dc605b47d382b517fe0802070c0bf004612540619481089a038414680e3048e0d62071c0c3017e1254a40844d01c20cf41ad962e81c301ec01340c3817e008c06180d3851e22f406d40c3817e008c24a966106b20cf41ad80c3089a036c6c5932d12fe0f5415a852a818702fc01184952cc20d6419e835b146a135c06186dd17920d4415796ef05de5e4c23383a722e5030e1c683d929025df41de40bf86a202fc009864901865f543f1807b09863ffc350832a8187141c38780130ca2193c3248021138a17bc11084bf07aa130c7ff8687002e10b4213819924ae06d40e280e308a624c4a9a40bf804202fcbf680db07a601ec32c951906a222f47ff40bfafda036c0dd80028177167c1ba40b39a22061a040cbfd177e0fc203fc0230c29019eaf888cf1206211c27e87b706be055c1a180b30b6a4c5a030c7ad04f1014e390884f03a60b349f04023878a01fc00180530046018404095b700cd020635d86c3063e120c788810904560db2033c0610dbe014c35d86c3006a04b42d880670b32008c5eb899d00d600ac7ec800327d6105c17c84e507de030c2788f2480c3019c02986bb0d8600d42cc80231fb201fc352923d010215a4133892705da08a43d587c50532039403083a70a8a519203fc06700a601fc382870b0b3202fc33183568103351c38b8af1054e12d203fc023000600ac03584f5245d019e02980230f3a019c3cf807f0a620d5a03fc06728b2008c133879d05d207cc96181ed152e0f3401582e503f2273409180031b2214bc274856d2afa1eeca3488e480e7020409140678f3a019c151839d03263b7c06282ba80cf01cc029802300ce1b0c34992c30f3a1cdc0c68cdb054e494c07080e5159e274c06282be80e7014c011873106ae17ec06d406780466172030c2f903f6048c0db857724720202029c07300461c54b388053064e0cbc002812904823ac476f896305460184a8289a70f8a3b4a029c0230b7a048c039802b1fb207ecb388a3507260e741d381b7010215440c1806724a60a6402993e080cf048c07280e90ed61f14c02839900cd01ce01580231fb207ec38a9671146a15a413382e505d208a40918299019207e407281b704861c840198393074e02042a8862704ae055c6198503186900ce1938187065d008e0118033000a04a418e80731dbe5fcc15e4073804600cc18e8321054a0a8c0c380f507d6381a019c023006601cc15382a305660cbc009853d06ae01ac3b38003005617bc07c4073804601cc2ec87090d760c7c01a8927057a15bc35a407380063b8c2e48c172c3a2a72033c2fb06e900ce019832f075207ec1c985bb0daa008c17f8551005601cc2f897f1057e0a6403382f705ea1004390837306c236fa033c12300ce0202039c0330b76000c19783a903f60e4c36a802304d6048c040806705320afcbf982e480cf06dc0c1872100560bfc1b9805390aa200c367806a80671b5401185d900261aec360831f006a0b1415d89370006072417c84170055008e011832b064a176435d8073124e3c4415982b5000600ac2d680ef02460bec27440238176001402980230bb21aec19180730362249c1138f11018e0a64001807e804702ec029832705664cb41d38003000a034c011801d024a04ac4e9803300d662bc15082e502461e8432987970f3a17ac5fd89e11462241403381e708c258bc1028e1481a700140a940bb8d82034a029c6d50176014a03fc139003a0a8403f40bb8272175cbf98937075e000c172826b09660a6403f405380060afc14c97510daa04e4029826b00fd014e15f82a52ea2001425d805281030bec2024053926662ba019c2e324a609543d0812e804f000c006801304be0a2c0bc92f5004e014c3758033210a3f8c85090a520be41fc0b784a706664ae41b3884b10d500ce040800d004e004c02987090c121c0c0bc80332bae154c266862b12c203fc21781c701760f0a019c25f1e96204c41385d50102003401380130002014c384828b1e22182438192f502f2176435285530d7628043158927032a10cc217810b038e00cc30f80450a7619bc33a839d070e12bc083810309260c2436b84988103009c19240538bb23434b6485ed1b1206b41924027801a097c013831f0002004c68685ef07022e1478b83b3005d009e34b81790986280418f82bc801b00343f1825f051600040138f171e96069c409881b1046207c43880810412104c02985e91e1e08cc1984413a3be12c48154209ac6a082428543319fea49ec88342338c36069a040d0e109623fba013c00d0fc60a2c12f8a7525ea429c7f1905f0ba249ec434887310de207c3f888e7010242542b28e3b06623ec430d909f004e0d7c3444081a4f621a444e88230df22d3c84f400d834638c453a90a7214212942e886f309ae4bd4a5283cb10e62074119808102de0032040ce311fc500362e892f5079621a49258c89001a38c434185a30702575c21d84132136106c26180808467135c30a81e504be000411983812bae516423f438ba1460e2c84245b38f0a2d422d8c01712c6008c09745af8caa1184be245ad84be09ac15f853d0c1d116616f895e85570aac1a8401f803e) (q (ReplayFast.packedGroup 6 0x498405c82b9006e0174146807b06565abc7ff80bba1c636f202ec0190042013405c82b5265a0ae432786490992017405d824d13a610742d040bb9e4e5f5205cc1790c92130c369870f065e0c9c00b807b061e0c5434d828d017e144c18880651e1a115a057c1e107ce3852037ce31182d00660268507015e01bc02687070e1e26b426194e7017202eca40844d0032005c5ca859702a50066383870f135a130c0bc85ff09ae0cac34d86a10ca6069c00c40bb8172013403787070e1e26b4261865102f2135c24a85170c6e1b4c081873d01de041a05cc04d00de1c1c38789ad098605e42eb82b5017225b419786d300f60c4414640b98e1e05e42eb859d040102be037804d0e0e1c3c4d684c30ca2135c05780b9028e12fcad080bb0cd205b4824828c817718dc24a85170be6041c671873d020502e603780af0f3a194c02682210e0e1c3c4d684c302f2051c25f81fd017202ec15b80d902da2ffa06cd8350be6114c06c8431036a0cba06cc21d307607fa05dc2bb1dc60314063842d09525ec44de40b98a4a17fc328804d09ae18dc1c982b51dc6125428b8497095206842df8313292902be037804d0e0e1c3c4d684c30d3603ec0bc80af017201bc1e681730ca2013403785ff09ae12543df80bb0afe233c43e840900d20a3205dc4950a2e152425440b980de18242eb804d0c8612dc2be865109ae18dc22680b928b2125428b810308d611b414f853f0a1102e602687070e1e26b4261869b01f605e4057c269056a0802037c649051e01bcb3885f506ad01be06d828f009a1694a1e85fb00ca22f4c5a84c5188a036414780650f123b8c0c389f6803318dc03797c30031017605c8df0809b013405780bb00ba0a3402e80e3209210f2071c0e500ba038c02680af017605e45fd80e90236057c92b9481084e141404840e9802e10f4a1e806501d1039602e804d015e02ec0bc8bfb0bae113421e8649096a0394a1e8065021a0ad4197801701d3137c0958d4c81cb017402680af051a02ea02ec0e3015e175c25c80e500ba03a4226846d28b21252074c0af0bae013405d81790c9215cc3d5847d097201a40718bfb004e04e400b848b1412107c24c84af092a125c0ad8a5c81cb02bc02680bb0bae12e4071817904be001c0729199094a19e2072c44d00ee516427d849481c702bc02680bb02f2097c2eb80010c92399425c847d13ce051cb1a848b027e1102070d307068102ee2eb8023126e000c000826b0a1902be02680af004600042de850c815f02bcb30804d0e2a02ec6d040af809a0a3c38a80db20923734074829a809b193c070804d051e08e405786372952001c66c84cf140612743dd86911062016423e81910ad6092c0718f27056a295c19280330d7a55ea071d4811229013607180e10e861034208804d2dc6389c0fc895e809b1494c5285f10bfe02bc31b800700ba33642678a030fb6590c2b5865528b20132071c0e1015e008432784d90bfe1d0cc52840d08220fb40e681f91786389c0f8805d19b2280c3ed856a81c302bc30a800301c223f41c7911d080e3d62070c0af02420e3a05fc6692e3502be32780bf015e036a05fc0af0b9e0a3cb30824f1dd2132c32485f881770a3c1278ee90d2a1312057c5d7314a1854206841110a617c4aca8e3d01c607e404f80273105027e04f844c80bb175c2ff80bb0c6e02fc02e832d05ce185420685bf093a195c3a9833e80bb175c072805d126e000c13584e880bb039407080ff02f22fec30485ff015e0a3412e805d08b603e2057c0e501c203fc304817917f60a4c2ff80bb0a3a11f407c845b03e607b422380ae81ff18240bc8dcd051a11f402d84c50322130426e845109c103860bc8bfb0f1203fc771816d056a038207fc0e50bfe520407cc44d017618dc292859b05ba195423c964281cb03e40bc80e517f6122207cc5d70046271449b83eb0042090c0fc83ec81cb1b7c2eb86092b2a03e407d80e507b903e60bc8bfb0c12091436f95950176038c0578021089a125c013883c815f2fec22a845b084e10ac20c81cb015e134427b84a9007e14b2071c1910879007e333801e817f02ec1b2843f0dd618540bc98a50be25c8c429840d0bae18dc24e964d051a25b4a2095950cae064472d80b0817702ec05f839101c6001c27f833c81c702fc1c88365067902ee05f839101fe02ec07180f9092a59842ca40ff81f202ec1bb80bf07221804327865104be1a44846807b0bce3c5cb0e8c252a1246c207cc0bf314a038c00985d70e8610442f880f906ee1254a2c8927089a0adc0e740f9817e10342eb80e301760e4424a87530b29038e26b80bb06ee02fc1c886010f6a18dc010864f01c61d0cc52840d082207342f883ed07a207e432b83550cfa0d6447586cd1206165437f40e38ca2193c05d825f06ee02fc1c886010d2241e403d8f17076e5424c3240bb817e185405d40bf817e038c011864f13ce615c26c40e3817e038c07c9481089a044c0bc8bfb087a009c4bd819081f3038c05f8da1017e038c2ff81790c122fec14982af06ee1ebc1e886570c6e1254010867d08b623a447980c9254a219416c93f305320bbc077c0c70b2d038e05f80e301f603bc38a828f0d2e17ec26240ef81f61b7caca85d70c1253ec072d2770c925aba071c0e3017e0d646e6828f02f218245fd8293055e0ddc3d785ff07a2) (ReplayFast.packedGroup 6 0x3240638125023a117c1d5858511964a9408c829905464cc41a24125a7ce125a08ec0c702360cf42a4852500320e5c1f9843f120e50ec14e83450cae01dc23c85cb0d4e3a44970899111960cb430192a506d60e7c08c833505320ce416b40c9818e07b40648525067a0e5c1f98393087e1ebca498a43031605441a284970a26195c22f85852666468c4658741254a074c16d82390672304419a411b872e046a08ac43f0f5e045417989c70312046e77e83f2822b0e6c0c289c681ef0e4c07a40e58c0a01ca060c65101fe4e0c0f6858f0abe03943e18b2907521af43628779282a14d40608cd30a1503aebc08d4b0655039632883a90479038e5c38cde81bb0fdc61240938126003a068c0db00260e02067c16f004e14a2055d197015502e62c595c8815f11946ae40a7a9a2495417f9776808700fc37a8001017211b42378d5e807f1bd401f8f1500860c5c1948d608087029c37a8f15063600fc021820d06ca0f0442f8903015e13fc05085610dfa01a435280e3070604e480140af814e14dc02140a7814e1bd478a831b007e010c10683650782216c427885f0fee218c10c82d309fe3a841dd861701ca51dc6a78cdd02721584ac180a502aa1ba40e88a1b1ab20e4c67d971706a5029e37a8f150636010c01f80bb014e09b416940a7817608341b283c109fe316a021c03f0dea2f1419483a4807f029c37a851703f6010c05783a701a2033c12386df007e15c2067c0cf06b6037417d8cdc81a30e9c28186f5125a005c0a784b30276147c14d866901763b3a067cbc505f60e92057c6f5014e145c0fd892d019e005c0a7851f0f4202bc1d385911c0e16ac3a180090d21033e00985748087010c00740a78dea145c0fd80cf1ab6029a067c219002e053c28f87972671029e06786f50a02034417d83a5014e0e0a068c6f50a022f1400780a786ca029a067c3a706320ecc2f340c3874e50b2050d7ed0142399205cc2d308d60aba050c00107f2004c0128f6b1e5212c408e40738352048a031c063005901be2e69295257101b61c180cf01a202c49968d0680bf01cc17b82f5060d010e17d8382804b004c012804300be103a021c025000a01fc02184390866123c15f80a1051a0b1415f8def05be046a021c013004a01fc12f80c3056601b4021800514260a3414082688087305c2e480431e360fe41f08f9680873d5447080431f023e8a036c025002630e403f825f000a030c18e82b3051a09a460b8231102e20e42e4806d085214ec0e084d72ffa2e540df806f024a3b4c2aa808d01d609f430580f6811b097c163883f0efa157405c8115026e19dc0464137973630046518cbe822b118423182fc817302e429040c38186070c00280131e75030e03f80c7002600943bd80c30a2e059c08a8ec11366065c36984c30b0d030e01280c3051902e605c846305a504563bd81670b020fe409b40c38026344406140f781ce04ac08a4025802605a40b985c9182e174c2eb80a30e1e1c1c4d680230c120fc4341828d04be001400c82250dd618dc78a802504623cec47d8e8712662a041e38819102e0ae4037879d096e09bc473883911aa0b1c3598a650a76023417e80f71c2902362378461011905cebea81698bae0064c2b8147014612fc454405f800205a402f84a300be10e40b7c51d172905a61fc83e11ed6069489a4049818e01240b488fb0d0e38c20b4c01300125fb20a9c05f02d2054c7b5416980265fb202fc169000238c424d97d52fda0fe402f8f6082d338c425581531ec9057e0b4916102a63da4097815f002600220b4c1531ed204bc001825f20f6128c78b84ab22b1057e8aa81531ed204bc0b4916102be1244250914d22b21a5409580472b3623ea0afd11f02d2458483d81531ed2057c2ec816f04c612e4864416f9e2e41ea0b4d11f02d2432425281e320f505a60a98f6907f6000c145915c82a70fe4000412f825e3da40a99155080600020a9d11f025e3da46bb915d0026601c83d827b1e2d04be8038003025e455412f815320f5057e1fd915c82a7129c78b412f825e21cc40e900720f6054c009916108e627b20a9d07b200e01048ae8473046904be803927b22c2004c8ae83f7000104b6009832e805317bc429802882430334080411d9c623cf208dc1c5037e2b32053c139005d0236165839b040e0eb43d981d50e3e51d448c885911de02349ef8185272a00e405283b105e20ee405387d9104e20ec6f386d50791044e2d996c481570a5c142812280eb044c79f8f7301563dfc718961d094a3e4c6c583e100ea179a089cf3f01563dfc7bc84ab1c6102ae0558f7b07ee3dca086c6090db61c5a085c4f5089d042636087c12c1103fe1d480f58dea1b040c74081873a020206ac5a901a9006e00d80f4812b007404a40f98046131a078c39b023903be00c87a881d313c407840e584160b02071c3650ac501c6038816881b3011c2c640d58b720da2057c01704a101be057806e81a707a429940bf891a5fea05dc0b905a6118c69040b988de11841df404d8552357201fc28d051e01ec0bc832e80330064287804c80330064011864f00060004286803781aa0a1200cc04d00320084324864f006e0a3c2c5829700f6000405c8427007e034c80140b9a4ae18fcc35845512da373202ed261017500de00c864909861a0c0bc86090c9e008412f86eb009a)))) (q (q (ReplayFast.packedGroup 6 0x26e0818c7f084a4fcc42f88630fee1f9c2378b67012b0454058408780ce32ba03dc0f5001501ae2a580b0801701ac5ba86f517ce01ec2b5800b19024c3c058407b80d611fc03d833b0a3501ae37a806b010e2cec035807b0676021c5b984972f5e17841ca955900162d9a043c4fd06ca178437a8be501d202c203dc46d00d501ce0358067195a145c23888e316ed01ae19f806707ae13e437a83df05a21ed42bd801900aa53ac052806b084a065c1ed86cd06ba02c4300810880d70e540c1809b0161019e033833f006a0d9427e966b02360f7a033c33b00d632ac03380550bc224842b58397190201c61858841255605842a2406b80e601ac5b9836500e101ae039806b016101ce039857b2dc6125c2368365102a57841be88cf07260e5c64c87f7108e240c08181652d0e31d2039c07b119e240c300807280f713e4c48407389f2019c3d887390af609f402a80190dee1b243668571095d019e0338be717ca11c417d88e3167501ae23882130f6213bc35688110a92146c49081df312a232c37687410cda074a033c06708da1892033c21308da015423f854d0af600641078103073a0b140cb84af00ce125a02ac3c501ed012600380090bcd011e50082bc807f2d345e38087172100ee1638e32805b4fcc431885910060e6c2a7871f029240dc24f8420804b05c4076400980d60024012829680470ac49ff971f0c86214a004c009005a006401f803b0046000c27180aa807f01fc004402d801201fc00195b700120f14001807f018200ec011801b09664f9c1d384e5005900ee17a82fb0245008613480650bf603ec22c825c801300840048153004200ea01ec8730fc200f40ae402180f601cc012819100aa147402381a5020a00fc0108013000210e428a97a503720124abc81ab20ed01ee251802480e701ec012403f804a004c0c88933007e06cc1a7406b81b201ec678405fac0a3c5c4ad83fd115900b6141827f00e5006e035805f01f207ecb85802a802b0c741c9839d05660ae406280b7002a0c34016801b012a01b416a9003049a0f12036c0a5018212a433f812f1b0e04943a28383175601b40b5831b27090496b0e9076812b0c34016801b14da12a4724401585660c74a8289bd009e3924254806b002a02542424015895201ac04a828d052e0054016411b8af6046a08ec019087104560a180d2821313bc97d877e81ef000c05040f18006039601180a081af032c3e740d3841605ec08540c99242003a061c6eb01c9029e2568a9a811f0dec4cd40858c96267a03bc419089900d6047807701820e9421f80c30aa2021401a829d05e60614221839b022a4bfc31b88bf116e20144328857121e06bc9f99491014a125c3528b99014e0fca047c0770886023c01a829d08ea11dc454833680ef01dc0648497067a006404780c30aa2021417980ff29060e9410783f281930cf4047808501860bcc03b862526a603dc1d2408f865a00d414e80c305e6023c1d280c100320cf4221877f09de233c46588af109e0ea406480d307e60cdc0ba800b0669034e060833d01860bcc1d4877f11ae2194465884f003200d414e843f01920fccb43865b066a220c1a240c9872a4e4414c82bc811f0cb421f87bd0186154401a829d05e60e6c04780f127e60e8424b802b066a31a47d3883f07560cdc151865507e611840a7408f81860bcc1cd8035053a1c7c1968551010a1ab46e281491086047419b4085806a0a7406182f30a82151c19e80c1074900d601a8077006a10fcac18461075500d621f80c9074a1ebc01a83450cae144406182f3082a034c19e8551092e0e6c9f9939b010a218c42d863b0c722254952884f2b060eac06b9331281a0a6404787350bbe0fcc38e83050d1a2c1a069c03501920e9406182f3092e1892064c0c305e60304098833d00321ca421f8035068a195c084832d092e3a4201ac035074a030419e80190e52030c179855b02120cb427c83a918c6110c28783f30a960e548e44035887e032419e95830756195409280c305e6034c09b839b24e617fc301836b0a3200d209bc0c9067a560c1d580c305e610fc19685af11e621949f940d3887e032419e95830756195409287af01a60cb409b83370276053e36587210406076444988b109cd04de19680c305e6110c279802b0ec23e9c19a40d381920cf4ac185550f8a008c01a85030b26058c0f581ed12be27d42d3860b20920a4201ac0c9067a1f1421f9583075619542aa81250f5e0b1c19b83d9079e04dc01a85ff2cc20cd436b80d303b21c8409dcc6307e5034e0ad86d7079e22c444a93ad097a111426b84750816034c2c94035887e032419e95830756195409287af006a19ea09bc43f0caa144406182f311e223a444a884f088a102c746936727c20fca01ac0c305e600d42a78442806b032419e958307560f3c3e2855523da182430584b708860f3c21f86550f5e136c8f280130eca47bc01a873b2d660cd49d686d70dc1049621f846126d60eaa064c57b00ee030c27582f318c60e641f940c38dea0e941d380c70886032408d8561285a030c14e87710a86449c8bb811d892e0474015411b803233c2061c11b07e6032419b80c71e2a0cb4356812501860a72092c54302b2244208ecfa70939046e1d1822f1dfa125c064833d0a9201dc9a940c9887e1ebc1cb83f30236006419e85250a92) (q (ReplayFast.packedGroup 6 0x121c00586c90092125c08384990206014c49281830e421ffc03081af0a7601b2024c2611e2d00bea2c8237047d00b6009802d005e1764015847300060a2c01380492c6a1be402680d51c7a07e404f4049804e004c016802f0056133a017c473005e3c5a016c02b01821e32015c4730006182401587c5005a1c0c009835702f2009c30c862b01e6575c4f382531b0900b62398003005608940dd832b0f8a182c013802d0ae636dc06a855c805b11cc001832b005608942468f150aa2009c0dd82ff065e1f14060847d0a3a1824375828b09ae1c1c01682b5073a131415c86830d3e1a6c0448e09102e20e401c804928b2125c25481070a2e359408140498182135417181f304e214ec2aa8427011900e6130805c805b00ac3e28473000611f428e860b0c120a2c01c802d0f3e022c021c04514221d52016c32f073a0cac0878045141200b4b3f403988e6000c195802b044a12340dd847d0a3a0a2ca2c80d509860c3c1898303046e0afc0738429137a38c2015c473000611f428e828b003200e41978027089a5164678839d043a00ac01182bf008a1214289805b2fae2612015c44d00322fec015841b00ee08dc0318514807311cc001851d0c121c0c009870906ae18ac013802b803211342198a1f099a031426f401b84ce000e00180e500720d1c015805500061854061804300360282021c3a7045e1394141401b8072006a015c347005614dc09140398dea00ac091803901fe0d1c27e8043080a624446b8865264d010e01c80ff008600ac07f834709fa048c2f0838913724c3c1e2865b036d010e0158365068d00e6060802b17a603fc629814316ba030407f8b61009100ae001802b014100b6b4789a68017002c01a8067092e0ca2005c02d00ce002c01c80c107ae14dc6574039805a01aa005c02d0016019c021806700e60bec10680b1013602c40338073007214dc0168be700a2328201cc06700e60bec01687bd00f62f9c01c80bd18ed00e6016806705f601540418c9b010e01c401c408784ca1712041c06705f65a1c944803905fe0e5c3e585e480f7019c29b8073841a00b419f836501625c2c35683df00a20f9438f854310860e5c77e842480d7019c0058043808614dc1e84043994e002e0058072805b00b408d802d0af6006402187fb00f601ac5f48549016101ae016806b00f700b42bd80190086015403d808307ca066c1ce8bbf058a50ac2618538810700b410a806708d6616446b88650086015445c83b501062f641ad8b3a8107010c02a83b500ce00b42bd80190ff662ec0ee407b805a0854033846b30b2233447c8801119622dc021857b003201543fd83b50162020c1eb83df00f60bacb904083805a02c427680670f7a0bec0418bd9313e2cea041c06705f600b405888d10fca233c3fb846b317604545bb407b87ae3a5c1ef4043805a01ec021402d80ce031c237802d00ce031c17d80870f7a015404189f316e2025401c80b1017a0ed46394095833e019c17d85e50162218c3f3885f0fee0bec10884f501a602ac14a40839e2a00b60168be316e2031c0338087059e218c3f3885f0fee11bc17d8094805b032c0168067018e0bec04387bd00aa135c05880cd313e2f641da8082819b019c06382fb0422021c04dc2cf0286060442f81db0fee042a016c067018e0bec108808701622cec016839b1272026c5b740cb80aa032c056c7c5021a02b404081e90299032e03380c705f6020c04340c7810e0f4478a8035041a0f7c1cd805500ce1ef40588143135e0d6c1ed83b500721c840c196cd2d2a060417f86a5078e0caa05ec4f5313d021e07f808700ce0f5c28b8ca904224d7c237885f10c62ddc3fb87e71e2a02545f4408780ce1ef402a839301ea0f5c28b8ca916ee3c545f4839500720ed463c80bd313d019e0338cad0182329403dc3a900f5019e033808717ca2dcc16882110162031c65583650d5a3bf401c8721072e210c2a18051193d031e03380871e2a2f92033cca50e72010c0338055018e0ed463a40c796e61ecc168815706b62752043cb73010e31d41ad962b10be1fdc16893cd017b13d40584087810e0e6c0cf8b730f660b4410880550162153cb85814319560ed41e380390e42060cb6587d705fe08ea043c2d1010e2f9405e80c1195a4fcc431880310be1fdc1cd8211018232b41688b730162050c36781db021502f6168808717ca32940588b7309e24c341c9839b00f632b2043c0550dea021c29d856101623294039804316e613c49ea835b073e31d2043c6f5195a1ecc0438ca500860e8c5b9985f027202f2043c6f5195a031c1088efd1e2a1fac01c8b731956135c1cb85e506ca217c48180b1022618dc21a8e330231020e000846f000200e423083b92b060f9404183df0ac2031c3f580091b2d020e3908c031a12037a021c7bf0072020c28b808700862fa2043ccad024e218c469855716ed020e01c811b010e0b444fc8082810f00e406598bb010e13ec59d40cb842a00e41ef846b0731021e238839705f65eba039c073010d026eac18b688107020c5f2403996ce109463f80390a6e320201cc0ff1906040c5b3842518fe026c63e803931762f6a01cc09b18fe31f421289df007102ae0b5813d028a040407e812101ad00e60cf87bb08e202f42248eb70072032c06687cf027a02c204dc0c10f8a320c04d92cf17b5) (ReplayFast.packedGroup 6 0x2a075c2c7020503a614d800a81cf1e240054099858e0262072c0050295038e163810681c30b1c35b40df800a1da206ec0051f6103661638a8e81af3b8c00540d5858e145a069ca8d0015033600297fa819700141c040c7800a579a061c00513610306b30800a817f0b1c1bf40bd800a343a05dc79f001502d616382368167516400540b1858e54d2055c2c7095102a61638496814f0b1c24a409f858e11fa04ed6b30015026e0029592812f0014b024095800a02a2046c005182d021e172800a810b00148414083800a4232040c249001501fe16f800a80f70a9c0054079800a42b203bc005210901ce002907480e30014843406b800a423a034c0051fb9019e002907680c700148344061800a41f202fc00520c901560028fbe80a7001482c403f800a424201ac00520d900c60028fe8805700148374025800a02fc195401d800a003c0278176802300144d8832b05fe00fa002c00500c2014c0014005803a00ac14b828d0be200440028327057a2864686400580560a340088005056609a401a8296800b001400ec01d00aa017a002c02b051a018c00e80550022019c193832b00d210e40e2801106560014012825f005600c2034c02504be00ac0704063803a00d601a80558022002403c402580aa009400e805f80d600641b7802b051a17c426240558022009400e817900120caa01ac02b08790096012803500560044193828d003a17c412d82bd131e28042bc4025802200ac01a802505660a34134843c804b00d4012832304be00ac1468017057e0154170851f02560fe402f4055804a00d415f829900560a341ce80111c6610dc02a8b232fed015629d83a9073a0e9c09c8517020e040c1038e66806b0024012c02b00220cac1468055004a00ac053806702f90096008832b00560a3402a8063004a00d400e85f104b6019c1ab97f70c320bec4a14025804a05ac0034067802250f4944802b0e26096a031c05507f20ff481e4055805600441a6832a80633c5c47d895a802300c4008805504be00ac142803700a609ac2f897f11a220af4031853d2699018e015803300ca5fda02ac00300c60044018802b051a092c02a86970bb205e46ab83f080ab018c018832f025200c401b801100560a3412480170166147c00f806a806f0024096401d80560a5a008c011003a00ac0018285112e5fc4678401d80220074004802b052e33c400c8d5b00d50076015829700620cbc0bc85d9051a17c40088481003a019c04e82bc803b0d2c1a484870a4602d41564011806200ac00883c5006e000c197826b0012580cbfb4011805601a414b828d0be21a5c2ec83f102f200c402a825d06c6004400e8ec104590156015806906420a3434b805480d300c4197802b052e0a342f8806912660972036c09d01020c0a034c031065e00ac1468297061e0dc41268069016601ae01580a280d30024015829700623bdc5fd84c329ae006404b818680cf0974040801d30d90156127830b006200ac2628df100d202dcba382c280630c7418f8030806f00ac0018285112e1aba018c031006e00ac159805504be3334029826b0e9a3c7202ac02b1e2e088c16483f9202900c601b82b90061014e0158052806300ac018825f050a01fc050403180c6018403f80670056015478b81a70b4a00c202ac02b014200dc159876d07c20fe403580551ea63e6c33b861e80d700ac0508037016e37c40348f27095252042ae40698696121a033c02b051a000a02acee71f59014e13b827500e900de02a8053005600da029c05300aa00640158003052e0a3405185f106de1312029c02b00aa014c01bc25f050a175c01b405380aa00640158e3100a60fe41ff81a72f0212342aa850301460962029c0191c6200ac0298fad2fd2028a031c02b052e000a030c02b01410156718802b087210cc3e48ce1034d014e0158f171f5a04d421184bf1da25874533402b80a600ac0c880090fd624ca029c02b032200646788932805f54d4b30986c805b014c195402b805a0304015847300aa00bc19783250d2e36d429482c4805f11cc015802d00aa01840008f1703de00bc06d828f209206ecac184830a3a03ac7e88a0305f61272030c39d08e600ac01680550006147432c852900c2192415a864f01b650f44b68f2680c30afc21c84331c661554b3080eb1c62161c06e40558a32000c0dd80da80a759c43e28111134d00b601585290059014624a847f0a2e041c08184f90a9a045a016c019058a0e74ba894eb057e00ac23980030a3a11f432c89b5005a1f1c026808500a2091c22c86ef295238c4071858319b22fc42a4811680a3006415f847d08f5013615f89b50bba0cac1bc869b04560d2c0ce402d80320afc162839d08fa00ac32c89b508e6000ca758d73005a1c54042845908f500b601580191ae60afc162839d08fa19644da805908e6000ca75802d010a07d422c86b6805b0064239975129d600b419540499ffe0172016c019087210cc01680770acd00be19580db034e3b9c0d1402d887210cc78b87c9034d00ae2398003005a0cbc015828b0a3a1d0c017863700320304b9182b50b7659fc23482e52c6a012423f84970a2e041c08187ad1d5e12a2017c02708e6000c016802b0e86214c23e851d065e0e4c14585ff00d216ecb3f846907521544b1a802f089a02ec225808b0f5a02940228a110086))) (q (ReplayFast.packedGroup 5 0x34004800700ea0f8c0c8805b01090036007800d000e0fd403b400d802e003c031803700260e7407b8019018e051c28180ab00190066009803f0ba20cac07b85e700821bac14583cb10de239c344876700e1005e007806300360a5c041802f00b20e740619691032200b4a1e84bf0032037c07d806a801f008c0108037004a007c0828033001e0a3400b843c806700940108023006e007c08280e70c12006409f82bd007228641468081006500960108023006e182c304802506de0fc4021803d006e1824305836f07e2010c23e80ad00aa121405840438f8a1b7c1f4804729ad00960108023006e009409f8039007b0a3470b843c8073006406782c4804b006402482c480470084011800d001e0a3407e808d002f085c0a3400f8f8a0084305860904be1bac28e828b0176130c1ab85730d0602741128009004a002c00784e101120bec01c400d874e0874006828d01fa005c793808c802f0a341d382b300fe00f400b8acc807b01ec14686090096034c2a9400d8c1203b414580b3017611341ab80cb00120032011c021007a008c14680431c2e0232021c0230086051c046404389060892011c60b0c12097c28e847d0516008c02a8191090a010c0bc84c5044a01141b74043857e37d40218a010655015628e825f00ae016c4fa80cb008b1bac00480132cfe009434180ab02660172011c39d0c121b7c7888049063e0c3ca6b84c500460afa01ec3a7073a03fc1c9821d007a0a3402280a50566012479380d92faa10f40bf80a701aa038c26b893a808b006402282be809302dc0628300807b00641ce802108fa0a2c01e813f01ba0acc022c03b086500f600c839d0602011424780b480430084017c01b052e147423e80590a5214ac0c88559058a1b0c35d8325005e006452b83850f8a259a010c3930036097c375839d052e11f402c8529032201f4044802d003235cc15f80b9004201fc081810501d21a0c26e87150092033426b82ab01921382010c019057e02e46b98297074e0e7407f80b5017e16e401e8da10e2a0c7c010403d80320afc01d84d70b3200f421b80a701aa03ac071853b022d00f600c815f00d20154015806124f600f408e402d852e006c02c81910a3a146401681bb01a1030e04183fb000d01d60a080748123030c07c8090800716f400140fb8ce6003a070c0fb000101b6081830d01c1006e147801a80870b1c036400b8086002a011c2c7004501461638050800b001499040d1800a0342047c2c7011d0416244800a820711640054101800a0e2a07ec45d001503ee0028288803f007c00540f9800a086a07bc005043d03d600281f681e7047c00540ed82da) (q (ReplayFast.packedGroup 4 0x3bc0574005801e00345088001000a0a3404685a501ae03340554005865e0ea41ce85bb0656001c0f2800b00a2001400a400b8a3a002a002c00700a202ac2aa97810199000619782b918722844034813300c20004002805f09620f2c434924b014210a40158e2f07c210ecaeb8034801f003412f8007065e0e7400780a300960a3415f85f1002606fc21c400f865e0ea41ce85bb000e214c0f28027001e005c31b9723056a021c04f80eb01aa038c3d680a91d5e02aa00bc2bf08fa075c660844c801f009c00381e5065e0e74429806900a6018c030927b10d2207c0078411006a283c2c3400f857e10cc23e803b03ae022c079400580c2057c8018067000a003a008c0070122018c03080730de60042009c32b000e0034429874301a6023c1a48098801b0a5c00680f507ea0fdc03c400d801a0a3c06881bb002e14a40094017800e06f42ed8a272af60ad41344013851e038406885a5000e0b1404a8483003a280c06f400d801a03e407080070186039404f80c1009d003e13985a300dd0036070832f065614a4006800f056a02f401884b101b602ac06b400f865e003415a80e107ee001c04d8101013e035a006c32f07520a3c02c800708fa00343e385890871003615f828f01c2001c26985dd065e0e74195804d0d3601b2003c0f1001e) (ReplayFast.packedGroup 2 0x1000e185400140018002001400480ca800b001403280010012064404b4005800206941464001800e0034000972f00520342000c00d000a03e419785bb073a0ea40088001015603b40654001804e0cbc1d485bb000e018c03080010126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36670 : (runProg 6 (evenMask 217) (s36670,get4 s36670 0) p36670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h34 h36 h76 h82 h86 h88 h90 h92 h98 h100 h102 h104 h106 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36670 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R Z7090 u88 88),(R u1 Z3 1)⟩,⟨Z758,Z4364,(R Z7822 u104 104),Z758⟩,⟨(R u36 Z1835 36),(R Z5169 u120 120),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2664 36),(R Z6199 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3660,(R (R Z7227 u82 82) u92 92),(R (R Z192 u76 76) u100 100)⟩,⟨Z987,Z4694,Z987,Z987⟩,⟨(R Z2109 u33 33),Z5452,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2884,Z6438,Z2884,Z2884⟩⟩,⟨⟨Z378,Z3859,(R Z7469 u104 104),Z378⟩,⟨Z1247,Z4845,Z1247,Z1247⟩,⟨Z2265,(R Z5819 u106 106),Z2265,Z2265⟩,⟨Z3097,Z6675,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4110 u76 76) u120 120),(R Z7654 u92 92),(R u15 Z619 15)⟩,⟨Z1483,(R Z4987 u76 76),Z1483,Z1483⟩,⟨Z2476,Z5994,Z2476,Z2476⟩,⟨(R u63 Z3233 63),Z6830,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,Z7122,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4464,Z7850,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1906 102),Z5209,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2719 49),Z6250,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,(R (R Z7273 u82 82) u104 104),(R u65 Z239 65)⟩,⟨Z1049,(R Z4734 u76 76),Z1049,Z1049⟩,⟨(R u34 Z2147 34),Z5501,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u113 Z2958 113),(R Z6486 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3882,(R (R Z7511 u88 88) u92 92),(R u1 Z424 1)⟩,⟨(R u90 Z1324 90),Z4890,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2319,(R Z5836 u120 120),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z6717 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,Z4166,(R Z7677 u92 92),Z688⟩,⟨(R u90 Z1533 90),(R (R Z5036 u76 76) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),Z6031,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R Z6864 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3559,(R Z7155 u104 104),(R u34 (R u1 Z44 1) 34)⟩,⟨Z939,(R Z4622 u106 106),Z939,Z939⟩,⟨Z1989,Z5254,Z1989,Z1989⟩,⟨(R (R Z2778 u22 22) u38 38),Z6330,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3743,(R Z7309 u88 88),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4760,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2218,Z5630,Z2218,Z2218⟩,⟨(R u90 Z3004 90),Z6584,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z470,Z4000,(R (R Z7548 u88 88) u104 104),Z470⟩,⟨Z1361,(R Z4913 u76 76),Z1361,Z1361⟩,⟨Z2352,Z5853,Z2352,Z2352⟩,⟨Z3186,(R Z6753 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z714,Z4208,(R Z7715 u104 104),Z714⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5053 u76 76),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2538 113),Z6090,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),(R (R Z6947 u88 88) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R Z7183 u82 82),(R u65 Z128 65)⟩,⟨Z971,(R Z4656 u106 106),Z971,Z971⟩,⟨(R u36 Z2036 36),(R Z5304 u120 120),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2846 127),(R (R Z6375 u88 88) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3810,(R Z7382 u104 104),(R u79 Z340 79)⟩,⟨Z1168,Z4805,Z1168,Z1168⟩,⟨(R u36 Z2247 36),(R Z5680 u106 106),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3056 127),(R Z6636 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4046,(R Z7566 u88 88),(R u79 Z555 79)⟩,⟨(R u32 Z1411 32),(R Z4935 u76 76),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u102 Z2389 102),(R Z5872 u120 120),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3213,(R Z6800 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z735 15),Z4322,Z7782,(R u15 Z735 15)⟩,⟨(R u36 (R u34 Z1819 34) 36),Z5097,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u49 Z2598 49),Z6146,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7042 u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R Z7094 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),Z4424,(R Z7826 u104 104),(R u15 Z762 15)⟩,⟨(R u36 Z1843 36),(R (R Z5175 u106 106) u120 120),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2682,(R Z6210 u82 82),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z199 1),Z3668,(R (R Z7233 u82 82) u92 92),(R u1 Z199 1)⟩,⟨Z995,Z4704,Z995,Z995⟩,⟨(R Z2130 u106 106),(R Z5485 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2920 49),(R Z6450 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3864,Z7485,(R Z400 u88 88)⟩,⟨(R Z1260 u26 26),Z4877,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5823,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3108,Z6683,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),Z4122,(R Z7658 u92 92),(R u15 Z634 15)⟩,⟨Z1494,(R Z4994 u76 76),Z1494,Z1494⟩,⟨Z2492,(R Z6003 u104 104),Z2492,Z2492⟩,⟨(R u63 Z3239 63),Z6835,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,Z7126,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4484,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1959 102),(R Z5219 u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2733 113),Z6270,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3710,(R Z7279 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1057 86),(R Z4743 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2152,Z5505,Z2152,Z2152⟩,⟨Z2971,Z6510,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R Z7519 u88 88),(R u65 Z440 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z4896,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2329,(R (R Z5840 u106 106) u120 120),Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R Z6734 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,Z4174,(R Z7681 u92 92),Z692⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5040 u76 76) u106 106),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2526 113),(R Z6046 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R Z6868 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z7160,(R u65 Z66 65)⟩,⟨Z949,Z4630,Z949,Z949⟩,⟨Z2001,Z5287,Z2001,Z2001⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6339,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z300,Z3756,(R Z7318 u88 88),Z300⟩,⟨Z1130,(R Z4765 u120 120),Z1130,Z1130⟩,⟨Z2229,(R Z5636 u106 106),Z2229,Z2229⟩,⟨Z3018,Z6592,Z3018,Z3018⟩⟩,⟨⟨(R Z483 u26 26),Z4020,(R Z7553 u88 88),(R Z483 u26 26)⟩,⟨Z1381,(R Z4917 u76 76),Z1381,Z1381⟩,⟨Z2360,(R Z5857 u120 120),Z2360,Z2360⟩,⟨Z3196,(R Z6761 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z718,Z4232,Z7723,Z718⟩,⟨(R u36 (R u34 Z1726 34) 36),Z5058,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R u49 Z2545 49),(R Z6102 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R Z6971 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R (R (R Z7203 u82 82) u88 88) u92 92),Z141⟩,⟨Z975,(R (R Z4662 u106 106) u120 120),Z975,Z975⟩,⟨Z2040,Z5309,Z2040,Z2040⟩,⟨(R u127 Z2852 127),(R Z6383 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3826,(R Z7400 u88 88),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z4809,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2251 36),(R Z5689 u106 106),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3063 127),(R Z6647 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z569,(R Z4056 u76 76),(R Z7615 u104 104),Z569⟩,⟨Z1447,(R Z4958 u76 76),Z1447,Z1447⟩,⟨Z2401,(R Z5907 u92 92),Z2401,Z2401⟩,⟨Z3217,(R Z6804 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),(R Z4342 u106 106),Z7789,(R u79 Z742 79)⟩,⟨(R u36 Z1823 36),Z5101,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2610 49),Z6158,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z7050 u82 82),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R Z7112 u92 92),(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4444 u106 106),(R Z7832 u104 104),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1893 u33 33) u38 38),Z5179,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6218 u82 82),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R (R Z7237 u82 82) u92 92),(R u65 Z221 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4712 u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u34 Z2138 34),(R (R Z5491 u106 106) u120 120),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u113 Z2940 113),(R Z6471 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3874,(R (R Z7503 u88 88) u92 92),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),Z4881,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨(R Z3119 u92 92),Z6691,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z648 79),Z4138,(R (R Z7667 u92 92) u104 104),(R u79 Z648 79)⟩,⟨Z1499,(R Z5000 u76 76),Z1499,Z1499⟩,⟨(R Z2502 u104 104),Z6012,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6849 u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,Z7142,(R u1 Z36 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4492,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z5240 u106 106),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u113 Z2744 113),Z6282,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3722,(R Z7289 u82 82),(R u86 Z276 86)⟩,⟨Z1075,(R Z4747 u76 76),Z1075,Z1075⟩,⟨(R u34 Z2156 34),(R Z5591 u106 106),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z2988 u26 26),Z6523,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3976 u76 76),(R Z7534 u88 88),(R u65 Z449 65)⟩,⟨Z1341,Z4900,Z1341,Z1341⟩,⟨Z2342,(R Z5845 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z6741 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z702,Z4184,(R Z7686 u92 92),Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5044 u76 76) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z6067,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),Z6876,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,Z7167,(R u1 Z102 1)⟩,⟨Z960,(R Z4638 u120 120),Z960,Z960⟩,⟨Z2019,(R Z5292 u106 106),Z2019,Z2019⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6350 u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3761,(R Z7341 u92 92),(R u15 Z309 15)⟩,⟨Z1141,Z4772,Z1141,Z1141⟩,⟨Z2238,Z5642,Z2238,Z2238⟩,⟨(R u63 Z3031 63),Z6610,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4028,(R Z7557 u88 88),(R u90 Z502 90)⟩,⟨(R Z1389 u92 92),(R Z4922 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2369 u38 38),(R Z5863 u120 120),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3200,(R Z6781 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z722,(R Z4242 u120 120),Z7770,Z722⟩,⟨(R Z1791 u33 33),(R Z5066 u106 106),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6110,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3322,(R Z7002 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3639,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u36 Z159 36)⟩,⟨Z979,Z4676,Z979,Z979⟩,⟨Z2050,(R Z5436 u106 106),Z2050,Z2050⟩,⟨Z2871,(R Z6399 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z365,Z3831,Z7419,Z365⟩,⟨(R u32 Z1191 32),Z4826,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2255,Z5694,Z2255,Z2255⟩,⟨Z3086,Z6655,Z3086,Z3086⟩⟩,⟨⟨Z585,(R Z4076 u76 76),(R Z7634 u92 92),Z585⟩,⟨(R Z1468 u31 31),(R Z4962 u76 76),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5943,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,(R Z6820 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z747 79),Z4352,Z7795,(R u79 Z747 79)⟩,⟨(R u36 Z1827 36),Z5125,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2624 113),Z6167,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,Z7062,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,(R Z7117 u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z4454,Z7841,(R u79 Z788 79)⟩,⟨(R u102 Z1899 102),Z5186,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2700,(R Z6230 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3690,(R Z7262 u82 82),(R u65 Z232 65)⟩,⟨Z1023,(R Z4726 u120 120),Z1023,Z1023⟩,⟨Z2143,(R Z5496 u120 120),Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R Z6478 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3878,(R (R Z7507 u88 88) u92 92),(R u1 Z411 1)⟩,⟨Z1280,(R (R Z4886 u106 106) u120 120),Z1280,Z1280⟩,⟨Z2312,(R Z5832 u120 120),Z2312,Z2312⟩,⟨(R Z3123 u92 92),Z6706,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z659 79),Z4158,(R (R Z7672 u92 92) u104 104),(R u79 Z659 79)⟩,⟨Z1510,(R Z5032 u76 76),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z6020,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z6853,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,Z7151,(R u1 Z40 1)⟩,⟨Z917,Z4500,Z917,Z917⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5245,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨Z2755,Z6298,Z2755,Z2755⟩⟩,⟨⟨(R u86 Z285 86),Z3735,(R Z7295 u92 92),(R u86 Z285 86)⟩,⟨(R u86 Z1122 86),Z4751,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2212,Z5596,Z2212,Z2212⟩,⟨Z2992,(R Z6575 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z459,Z3984,(R Z7541 u88 88),Z459⟩,⟨Z1350,(R Z4904 u76 76),Z1350,Z1350⟩,⟨Z2347,(R Z5849 u106 106),Z2347,Z2347⟩,⟨Z3177,Z6747,Z3177,Z3177⟩⟩,⟨⟨Z708,Z4196,Z7702,Z708⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5049 u76 76),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2534 113),Z6079,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6884 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7174 u82 82) u88 88),(R u65 Z117 65)⟩,⟨Z966,Z4648,Z966,Z966⟩,⟨(R Z2027 u104 104),(R Z5297 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2820 63),(R Z6366 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3765,Z7351,(R u79 Z328 79)⟩,⟨(R Z1153 u31 31),Z4782,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2243,Z5648,Z2243,Z2243⟩,⟨(R u127 Z3045 127),Z6627,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4036,(R Z7562 u88 88),(R u15 Z519 15)⟩,⟨(R u32 Z1399 32),(R (R Z4930 u76 76) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2378,(R Z5867 u120 120),Z2378,Z2378⟩,⟨Z3208,(R (R Z6794 u88 88) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z730 15),Z4252,(R Z7778 u104 104),(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),Z5089,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2569 113),Z6126,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z7023,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z179,Z3645,(R (R Z7212 u82 82) u88 88),Z179⟩,⟨Z983,(R Z4684 u120 120),Z983,Z983⟩,⟨(R Z2104 u33 33),Z5442,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2878,Z6426,Z2878,Z2878⟩⟩,⟨⟨Z374,Z3847,(R Z7430 u92 92),Z374⟩,⟨Z1201,(R Z4835 u120 120),Z1201,Z1201⟩,⟨(R u36 Z2259 36),Z5704,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3093,Z6667,Z3093,Z3093⟩⟩,⟨⟨Z589,(R Z4100 u76 76),(R Z7640 u92 92),Z589⟩,⟨Z1478,(R Z4979 u76 76),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5966,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3227,(R Z6825 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z751 79),(R Z4357 u120 120),Z7803,(R u79 Z751 79)⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z5135 u120 120),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R u113 Z2635 113),(R Z6182 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3436,(R (R Z7083 u88 88) u92 92),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R Z7091 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z4366,(R Z7823 u104 104),(R u15 Z759 15)⟩,⟨(R u36 Z1836 36),Z5170,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2666 36),(R Z6202 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3661,(R (R Z7229 u82 82) u92 92),(R (R Z193 u76 76) u100 100)⟩,⟨Z988,Z4696,Z988,Z988⟩,⟨Z2121,Z5453,Z2121,Z2121⟩,⟨Z2912,Z6439,Z2912,Z2912⟩⟩,⟨⟨Z379,Z3860,(R Z7471 u104 104),Z379⟩,⟨(R Z1256 u26 26),(R Z4846 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2274,(R (R Z5820 u106 106) u120 120),Z2274,Z2274⟩,⟨Z3099,Z6679,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4112 u76 76) u120 120),(R Z7655 u92 92),(R u15 Z621 15)⟩,⟨Z1490,(R (R Z4988 u76 76) u120 120),Z1490,Z1490⟩,⟨Z2477,Z5995,Z2477,Z2477⟩,⟨(R u63 Z3235 63),(R Z6832 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z7123,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4466,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5215 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2727 113),Z6258,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,Z3703,(R (R Z7275 u82 82) u104 104),Z244⟩,⟨(R u86 Z1051 86),(R Z4736 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2149,Z5502,Z2149,Z2149⟩,⟨Z2961,(R Z6490 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),Z3883,(R (R Z7515 u88 88) u104 104),(R u1 Z426 1)⟩,⟨(R u90 Z1333 90),(R Z4891 u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2326,Z5837,Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R Z6719 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z4168,(R Z7678 u92 92),Z689⟩,⟨(R u86 Z1534 86),(R (R Z5037 u76 76) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2518 49),(R Z6034 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z6865 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3561,(R Z7157 u104 104),(R u34 (R u1 Z45 1) 34)⟩,⟨Z940,(R Z4624 u106 106),Z940,Z940⟩,⟨Z1993,(R Z5255 u120 120),Z1993,Z1993⟩,⟨(R (R Z2779 u22 22) u38 38),Z6331,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z290 86),Z3745,(R (R Z7313 u88 88) u104 104),(R u86 Z290 86)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4761 u106 106),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2219,(R Z5633 u106 106),Z2219,Z2219⟩,⟨(R u90 Z3006 90),Z6587,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z472,Z4002,(R (R Z7549 u88 88) u104 104),Z472⟩,⟨(R Z1364 u31 31),(R (R Z4914 u76 76) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2354,(R Z5854 u120 120),Z2354,Z2354⟩,⟨Z3188,(R Z6755 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z715,Z4224,(R Z7716 u104 104),Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5054 u76 76) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6091,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R Z7185 u82 82),(R u65 Z129 65)⟩,⟨Z972,(R Z4657 u106 106),Z972,Z972⟩,⟨(R u36 Z2037 36),Z5305,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2847 127),(R Z6378 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3813,Z7387,(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R Z4806 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2248,Z5681,Z2248,Z2248⟩,⟨(R u127 Z3057 127),(R Z6639 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4048,(R Z7581 u104 104),(R u79 Z556 79)⟩,⟨(R u32 Z1412 32),(R Z4936 u76 76),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2390,Z5879,Z2390,Z2390⟩,⟨Z3214,(R Z6801 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z737 15),Z4324,Z7786,(R u15 Z737 15)⟩,⟨(R u36 (R u34 Z1820 34) 36),Z5098,(R u36 (R u34 Z1820 34) 36),(R u36 (R u34 Z1820 34) 36)⟩,⟨(R u49 Z2607 49),Z6147,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3392,(R (R Z7046 u82 82) u104 104),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R Z7107 u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4438,(R Z7828 u104 104),(R u15 Z763 15)⟩,⟨Z1871,(R Z5176 u106 106),Z1871,Z1871⟩,⟨Z2688,(R Z6211 u82 82),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z200 1),Z3670,(R (R Z7234 u82 82) u92 92),(R u1 Z200 1)⟩,⟨Z1006,Z4706,Z1006,Z1006⟩,⟨(R Z2131 u106 106),(R Z5488 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6459 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3866,(R Z7490 u88 88),(R Z401 u104 104)⟩,⟨(R u90 Z1262 90),Z4878,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5824,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3109,Z6686,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z645 79),Z4124,(R Z7659 u92 92),(R u79 Z645 79)⟩,⟨Z1495,(R (R Z4995 u76 76) u106 106),Z1495,Z1495⟩,⟨Z2493,(R Z6004 u104 104),Z2493,Z2493⟩,⟨(R u63 Z3241 63),Z6836,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R Z7138 u104 104),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4486 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1960 102),Z5220,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2738 113),Z6274,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3716,(R Z7282 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),(R (R Z4744 u76 76) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u34 Z2153 34),(R Z5506 u120 120),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2976,Z6511,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z441 65),(R Z3946 u106 106),(R Z7520 u88 88),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z4897,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2330,(R Z5841 u106 106),Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R Z6736 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4176,(R Z7683 u92 92),Z693⟩,⟨(R u86 Z1546 86),(R (R Z5041 u76 76) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2527 113),Z6050,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,Z6869,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3582,Z7162,(R (R Z87 u82 82) u98 98)⟩,⟨Z950,Z4632,Z950,Z950⟩,⟨Z2002,Z5288,Z2002,Z2002⟩,⟨(R u102 Z2796 102),Z6342,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3758,(R (R Z7336 u92 92) u104 104),(R u15 Z302 15)⟩,⟨Z1132,Z4767,Z1132,Z1132⟩,⟨Z2230,(R Z5637 u106 106),Z2230,Z2230⟩,⟨(R u63 Z3024 63),Z6595,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4022 u106 106),(R Z7554 u88 88),(R Z484 u26 26)⟩,⟨Z1382,(R (R Z4918 u76 76) u120 120),Z1382,Z1382⟩,⟨Z2361,Z5858,Z2361,Z2361⟩,⟨Z3197,(R Z6765 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z719,Z4234,Z7724,Z719⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5060,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u49 Z2546 49),(R Z6103 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z6973 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3633,(R (R Z7204 u82 82) u88 88),(R u36 Z150 36)⟩,⟨Z976,(R (R Z4664 u106 106) u120 120),Z976,Z976⟩,⟨(R u36 Z2047 36),(R Z5310 u120 120),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2855 u120 120),(R Z6386 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z349,Z3828,(R (R Z7404 u88 88) u104 104),Z349⟩,⟨Z1181,(R Z4810 u120 120),Z1181,Z1181⟩,⟨Z2252,(R (R Z5690 u106 106) u120 120),Z2252,Z2252⟩,⟨Z3071,(R Z6650 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z579,(R Z4062 u76 76),(R Z7617 u104 104),Z579⟩,⟨Z1452,(R (R Z4959 u76 76) u106 106),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5931,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3219,(R Z6805 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z743 79),(R Z4344 u106 106),Z7790,(R u79 Z743 79)⟩,⟨(R u36 Z1824 36),(R Z5120 u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2621 113),Z6159,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,(R Z7052 u82 82),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z7113 u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4448,Z7834,(R u15 Z767 15)⟩,⟨(R (R Z1894 u33 33) u38 38),Z5183,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2697 u100 100),(R Z6222 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R Z7245 u82 82),(R u65 Z225 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4718,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2140,(R Z5492 u106 106),Z2140,Z2140⟩,⟨(R u113 Z2943 113),(R Z6474 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3875,(R (R Z7504 u88 88) u92 92),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1268 90),Z4882,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2300,Z5828,Z2300,Z2300⟩,⟨(R Z3120 u92 92),Z6698,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z656 79),Z4140,(R (R Z7668 u92 92) u104 104),(R u79 Z656 79)⟩,⟨Z1500,(R (R Z5029 u76 76) u106 106),Z1500,Z1500⟩,⟨Z2503,Z6014,Z2503,Z2503⟩,⟨(R u127 Z3248 127),Z6850,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3539,Z7144,(R u1 Z37 1)⟩,⟨(R Z887 u22 22),Z4494,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5241,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u113 Z2745 113),Z6290,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3726,(R Z7290 u82 82),(R u102 Z277 102)⟩,⟨(R u86 Z1110 86),(R (R Z4748 u76 76) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2159,Z5592,Z2159,Z2159⟩,⟨(R Z2989 u26 26),Z6530,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z3978,(R Z7536 u88 88),(R u65 Z450 65)⟩,⟨Z1343,(R Z4901 u120 120),Z1343,Z1343⟩,⟨Z2343,(R Z5846 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z6742,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z703,Z4186,(R Z7687 u92 92),Z703⟩,⟨(R u32 Z1617 32),(R Z5045 u76 76),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2531 113),Z6070,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6877,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,Z7169,(R u1 Z104 1)⟩,⟨Z961,(R Z4640 u120 120),Z961,Z961⟩,⟨Z2022,(R Z5294 u106 106),Z2022,Z2022⟩,⟨Z2806,(R (R Z6354 u88 88) u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z315 15),Z3762,Z7345,(R u15 Z315 15)⟩,⟨Z1142,(R Z4777 u106 106),Z1142,Z1142⟩,⟨Z2240,Z5643,Z2240,Z2240⟩,⟨(R u63 Z3035 63),Z6611,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4030,(R Z7558 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1390 u92 92),(R Z4924 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2370 u38 38),Z5864,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3201,Z6784,Z3201,Z3201⟩⟩,⟨⟨Z723,(R Z4244 u120 120),Z7775,Z723⟩,⟨Z1808,Z5069,Z1808,Z1808⟩,⟨(R u49 Z2550 49),(R Z6114 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z7004,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3641,(R (R Z7209 u82 82) u88 88),(R u36 Z160 36)⟩,⟨Z980,Z4678,Z980,Z980⟩,⟨(R Z2054 u38 38),Z5439,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2872,(R Z6402 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z366,Z3832,(R Z7425 u92 92),Z366⟩,⟨Z1192,Z4830,Z1192,Z1192⟩,⟨(R u36 Z2256 36),(R Z5699 u120 120),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3087,Z6658,Z3087,Z3087⟩⟩,⟨⟨Z586,(R Z4092 u76 76),(R (R Z7636 u92 92) u104 104),Z586⟩,⟨(R Z1469 u31 31),(R (R Z4963 u76 76) u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5951,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3223,(R (R Z6822 u92 92) u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z748 79),Z4353,(R Z7798 u104 104),(R u79 Z748 79)⟩,⟨(R u36 Z1828 36),Z5126,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2632 113),(R Z6170 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,Z7067,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,Z7119,(R u65 Z24 65)⟩,⟨(R u79 Z793 79),Z4456,Z7845,(R u79 Z793 79)⟩,⟨(R u102 Z1900 102),(R Z5187 u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2705 49),(R Z6231 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3694,(R (R Z7265 u82 82) u104 104),(R u65 Z233 65)⟩,⟨Z1037,(R Z4728 u120 120),Z1037,Z1037⟩,⟨(R u34 Z2144 34),Z5497,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2953 113),(R Z6479 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R (R Z7508 u88 88) u92 92),(R u1 Z414 1)⟩,⟨Z1287,(R Z4887 u106 106),Z1287,Z1287⟩,⟨Z2313,Z5833,Z2313,Z2313⟩,⟨Z3124,Z6707,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4160,(R Z7673 u92 92),(R u79 Z660 79)⟩,⟨(R u32 Z1516 32),(R (R Z5033 u76 76) u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2510 49),Z6023,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z6854,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R Z7152 u104 104),(R u1 Z41 1)⟩,⟨Z922,(R Z4502 u120 120),Z922,Z922⟩,⟨Z1977,Z5246,Z1977,Z1977⟩,⟨Z2764,(R Z6302 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z286 102),Z3738,Z7296,(R u102 Z286 102)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4753,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2214,Z5626,Z2214,Z2214⟩,⟨(R u90 Z2995 90),(R Z6576 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z460,Z3990,(R Z7545 u88 88),Z460⟩,⟨Z1355,(R Z4906 u76 76),Z1355,Z1355⟩,⟨Z2348,(R (R Z5850 u106 106) u120 120),Z2348,Z2348⟩,⟨Z3182,(R Z6748 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z709,Z4202,Z7707,Z709⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5050 u76 76),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2535 113),Z6082,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z6890,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7176 u82 82) u92 92),(R u65 Z118 65)⟩,⟨Z967,(R Z4650 u106 106),Z967,Z967⟩,⟨(R Z2028 u104 104),Z5299,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2823 63),(R Z6367 u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R Z7378 u104 104),(R u79 Z331 79)⟩,⟨(R Z1154 u31 31),Z4783,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u36 Z2244 36),(R Z5650 u120 120),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3049 127),(R Z6631 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4038 u120 120),(R Z7563 u88 88),(R u15 Z531 15)⟩,⟨(R u32 Z1400 32),(R Z4931 u76 76),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u102 Z2382 102),Z5868,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3209,(R Z6795 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z731 15),Z4318,(R Z7779 u104 104),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),Z5090,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2572 113),Z6135,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,Z7033,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3652,(R (R Z7213 u82 82) u88 88),(R Z188 u76 76)⟩,⟨Z984,Z4688,Z984,Z984⟩,⟨(R Z2105 u33 33),(R Z5447 u106 106),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2880,Z6430,Z2880,Z2880⟩⟩,⟨⟨Z375,Z3848,(R Z7437 u104 104),Z375⟩,⟨(R u32 Z1202 32),Z4836,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u36 Z2260 36),(R Z5706 u120 120),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3094,Z6670,Z3094,Z3094⟩⟩,⟨⟨Z590,(R Z4104 u76 76),(R Z7641 u92 92),Z590⟩,⟨Z1479,(R Z4983 u76 76),Z1479,Z1479⟩,⟨Z2454,(R Z5974 u88 88),Z2454,Z2454⟩,⟨Z3228,(R Z6826 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z752 79),(R Z4358 u120 120),Z7811,(R u79 Z752 79)⟩,⟨(R u36 (R u34 Z1832 34) 36),Z5166,(R u36 (R u34 Z1832 34) 36),(R u36 (R u34 Z1832 34) 36)⟩,⟨(R u113 Z2636 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7084 u88 88),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R Z7092 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4368,(R Z7824 u104 104),(R u15 Z760 15)⟩,⟨(R u36 Z1837 36),(R Z5173 u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2667 36),(R Z6203 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z194,Z3665,(R (R (R Z7231 u82 82) u92 92) u104 104),Z194⟩,⟨Z989,(R Z4698 u120 120),Z989,Z989⟩,⟨Z2122,(R Z5481 u106 106),Z2122,Z2122⟩,⟨(R u49 Z2914 49),Z6442,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z380,Z3861,(R Z7472 u104 104),Z380⟩,⟨(R Z1257 u26 26),Z4848,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5821 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3100,Z6680,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z622 15),(R Z4116 u76 76),(R Z7656 u92 92),(R u15 Z622 15)⟩,⟨Z1491,(R Z4989 u76 76),Z1491,Z1491⟩,⟨Z2478,Z5996,Z2478,Z2478⟩,⟨(R u63 Z3237 63),Z6833,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3510,Z7124,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4468,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z5216,Z1923,Z1923⟩,⟨(R u113 Z2731 113),(R Z6266 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,Z3704,(R (R Z7276 u82 82) u104 104),Z247⟩,⟨(R u86 Z1052 86),(R Z4738 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u34 Z2150 34),(R Z5503 u120 120),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2965,(R Z6491 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R Z7517 u88 88),(R u65 Z434 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z4894,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2327,(R Z5838 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3151 127),Z6726,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,Z4170,(R Z7679 u92 92),Z690⟩,⟨(R u86 Z1535 86),(R (R Z5038 u76 76) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6035 u82 82),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3260 127),(R Z6866 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7158,(R u65 Z62 65)⟩,⟨Z941,Z4626,Z941,Z941⟩,⟨Z1998,Z5257,Z1998,Z1998⟩,⟨(R u102 Z2787 102),Z6334,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3746,(R Z7315 u88 88),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4763,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2223,(R Z5634 u106 106),Z2223,Z2223⟩,⟨(R u90 Z3009 90),Z6590,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z474,Z4004,(R (R Z7550 u88 88) u104 104),Z474⟩,⟨(R Z1366 u31 31),(R Z4915 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2355,Z5855,Z2355,Z2355⟩,⟨Z3194,(R (R Z6757 u82 82) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z716,(R Z4228 u106 106),(R Z7717 u104 104),Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5055 u76 76) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6098,Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R Z6954 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R (R Z7188 u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z973,(R Z4658 u106 106),Z973,Z973⟩,⟨Z2038,(R Z5307 u120 120),Z2038,Z2038⟩,⟨(R u127 Z2849 127),(R Z6379 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3817,Z7389,(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z4807,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2249,Z5683,Z2249,Z2249⟩,⟨(R u127 Z3061 127),(R Z6642 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4052 u76 76),(R Z7598 u104 104),(R u79 Z557 79)⟩,⟨(R u32 Z1413 32),(R Z4953 u76 76),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u102 Z2394 102),Z5883,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3215,(R Z6802 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z739 15),Z4338,Z7787,(R u15 Z739 15)⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z5099 u120 120),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u49 Z2608 49),Z6150,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R Z7047 u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3464,(R Z7109 u92 92),(R u1 Z12 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4440,(R Z7829 u104 104),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1885,(R Z5177 u106 106),Z1885,Z1885⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6214 u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,(R (R Z7235 u82 82) u92 92),(R u1 Z201 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4708,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R Z2133 u106 106),(R Z5489 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2927 49),(R (R Z6467 u92 92) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3868,(R (R Z7494 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1264 90),Z4879,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5825 u120 120),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3111,Z6687,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z646 79),Z4130,(R (R Z7660 u92 92) u104 104),(R u79 Z646 79)⟩,⟨Z1496,(R Z4997 u76 76),Z1496,Z1496⟩,⟨Z2499,Z6007,Z2499,Z2499⟩,⟨(R u63 Z3242 63),Z6838,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,Z7139,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4488 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1970 102),Z5221,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2739 113),Z6275,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3718,(R Z7284 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1059 86),(R Z4745 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u34 Z2154 34),(R Z5507 u120 120),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2977,Z6514,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),Z3958,(R Z7521 u88 88),(R u65 Z446 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4898 u120 120),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2331,(R Z5843 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3162 127),Z6737,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,(R Z4178 u120 120),(R Z7684 u92 92),Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5042 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6054 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),Z6873,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z7163,Z88⟩,⟨Z951,Z4634,Z951,Z951⟩,⟨Z2015,(R Z5289 u120 120),Z2015,Z2015⟩,⟨(R u86 Z2797 86),Z6346,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z305 15),Z3759,(R Z7338 u92 92),(R u15 Z305 15)⟩,⟨Z1133,Z4769,Z1133,Z1133⟩,⟨Z2236,Z5639,Z2236,Z2236⟩,⟨(R u63 Z3025 63),Z6599,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4024 u106 106),(R Z7555 u88 88),(R Z485 u26 26)⟩,⟨Z1387,(R Z4919 u76 76),Z1387,Z1387⟩,⟨Z2364,Z5859,Z2364,Z2364⟩,⟨Z3198,(R Z6767 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z720,Z4236,Z7727,Z720⟩,⟨Z1765,Z5061,Z1765,Z1765⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6106,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3320,(R (R Z6975 u92 92) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3635,(R (R Z7206 u82 82) u88 88),(R u36 Z154 36)⟩,⟨Z977,(R Z4668 u106 106),Z977,Z977⟩,⟨(R u36 Z2048 36),(R Z5311 u120 120),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2860,(R Z6390 u88 88),Z2860,Z2860⟩⟩,⟨⟨Z353,Z3829,(R Z7406 u88 88),Z353⟩,⟨(R u32 Z1187 32),Z4811,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u36 Z2253 36),(R Z5692 u106 106),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3080,(R Z6651 u104 104),Z3080,Z3080⟩⟩,⟨⟨Z580,(R Z4064 u76 76),Z7620,Z580⟩,⟨Z1464,(R Z4960 u76 76),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5935,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,Z6817,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z744 79),Z4348,Z7791,(R u79 Z744 79)⟩,⟨(R u36 Z1825 36),Z5121,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2622 113),Z6162,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,Z7057,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7114 u92 92),(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4450,Z7836,(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z5184 u120 120),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6226 u82 82),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R (R Z7258 u82 82) u104 104),(R u65 Z226 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4720,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u34 Z2141 34),(R Z5493 u106 106),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2946 113),(R Z6475 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z3876,(R (R (R Z7505 u88 88) u92 92) u104 104),Z406⟩,⟨(R u90 Z1271 90),(R Z4884 u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2303,Z5830,Z2303,Z2303⟩,⟨(R Z3121 u92 92),Z6699,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z657 79),Z4142,(R (R Z7670 u92 92) u104 104),(R u79 Z657 79)⟩,⟨(R u32 Z1503 32),(R Z5030 u76 76),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2504 u104 104),Z6015,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3249 127),Z6851,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,Z7146,(R u1 Z38 1)⟩,⟨(R Z888 u26 26),Z4496,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5243,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2750,Z6291,Z2750,Z2750⟩⟩,⟨⟨(R u86 Z281 86),Z3729,(R Z7291 u82 82),(R u86 Z281 86)⟩,⟨(R u86 Z1111 86),(R Z4749 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2189,Z5593,Z2189,Z2189⟩,⟨(R Z2990 u26 26),Z6571,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z3980,(R Z7538 u88 88),(R u65 Z452 65)⟩,⟨Z1344,(R Z4902 u120 120),Z1344,Z1344⟩,⟨Z2344,(R (R Z5847 u106 106) u120 120),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6743,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z704,Z4188,(R Z7698 u104 104),Z704⟩,⟨(R u32 Z1623 32),(R Z5047 u76 76),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2532 113),(R Z6075 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z6881,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7171,(R u65 Z115 65)⟩,⟨Z964,Z4642,Z964,Z964⟩,⟨(R Z2024 u104 104),(R (R Z5295 u106 106) u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6358 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3763,(R Z7346 u104 104),(R u15 Z318 15)⟩,⟨(R Z1150 u31 31),Z4780,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2241,Z5645,Z2241,Z2241⟩,⟨(R u63 Z3036 63),Z6618,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4032,(R Z7559 u88 88),Z512⟩,⟨(R Z1392 u92 92),(R Z4925 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2376 102),Z5865,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3202,(R Z6786 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z727 15),Z4248,(R Z7776 u104 104),(R u15 Z727 15)⟩,⟨Z1809,(R Z5070 u120 120),Z1809,Z1809⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6118,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3325,(R Z7017 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3642,(R (R Z7210 u82 82) u88 88),(R u36 Z161 36)⟩,⟨Z981,Z4680,Z981,Z981⟩,⟨Z2083,(R Z5440 u120 120),Z2083,Z2083⟩,⟨Z2874,Z6406,Z2874,Z2874⟩⟩,⟨⟨Z369,Z3842,(R (R Z7427 u92 92) u104 104),Z369⟩,⟨(R u32 Z1199 32),(R Z4831 u106 106),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u36 Z2257 36),Z5700,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3091,Z6659,Z3091,Z3091⟩⟩,⟨⟨Z587,(R (R Z4096 u76 76) u106 106),(R Z7638 u92 92),Z587⟩,⟨(R Z1470 u31 31),(R Z4964 u76 76),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5962 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,(R Z6823 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z749 79),Z4354,(R Z7801 u104 104),(R u79 Z749 79)⟩,⟨(R u36 (R u34 Z1829 34) 36),(R Z5131 u106 106),(R u36 (R u34 Z1829 34) 36),(R u36 (R u34 Z1829 34) 36)⟩,⟨(R u113 Z2633 113),(R Z6174 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3433,(R Z7075 u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,Z7120,(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4458 u120 120),Z7846,(R (R Z810 u76 76) u96 96)⟩,⟨(R u102 Z1901 102),Z5189,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2706 49),(R Z6238 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,(R Z7267 u82 82),(R u65 Z237 65)⟩,⟨(R Z1046 u22 22),Z4732,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u34 Z2145 34),Z5499,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2955 113),(R Z6482 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R (R Z7509 u88 88) u92 92),(R u1 Z415 1)⟩,⟨(R u90 Z1320 90),(R Z4888 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2316,Z5834,Z2316,Z2316⟩,⟨(R u63 Z3125 63),Z6711,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,(R Z4162 u106 106),(R Z7674 u92 92),Z669⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5034 u76 76),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2511 49),Z6027,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),Z6855,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3555,(R Z7153 u104 104),(R u34 (R u1 Z42 1) 34)⟩,⟨Z935,Z4510,Z935,Z935⟩,⟨Z1978,(R Z5251 u106 106),Z1978,Z1978⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6323 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z287 86),Z3739,Z7303,(R u86 Z287 86)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4755,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2215,Z5628,Z2215,Z2215⟩,⟨(R u90 Z2998 90),Z6579,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z463,Z3992,(R (R Z7546 u88 88) u104 104),Z463⟩,⟨Z1356,(R Z4908 u76 76),Z1356,Z1356⟩,⟨Z2349,(R (R Z5851 u106 106) u120 120),Z2349,Z2349⟩,⟨Z3184,(R (R Z6750 u82 82) u88 88),Z3184,Z3184⟩⟩,⟨⟨Z710,Z4204,(R Z7713 u104 104),Z710⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5051 u76 76) u120 120),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2536 113),Z6083,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6900,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R Z7177 u82 82),(R u65 Z126 65)⟩,⟨Z969,(R Z4652 u106 106),Z969,Z969⟩,⟨Z2029,(R Z5300 u120 120),Z2029,Z2029⟩,⟨(R u63 Z2824 63),(R Z6370 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R Z7380 u104 104),(R u79 Z334 79)⟩,⟨(R Z1155 u31 31),Z4800,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2245,(R Z5651 u120 120),Z2245,Z2245⟩,⟨(R u127 Z3050 127),(R Z6634 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4040 u120 120),(R Z7564 u88 88),(R u79 Z550 79)⟩,⟨(R u32 Z1401 32),(R Z4933 u76 76),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u102 Z2383 102),(R Z5869 u120 120),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3210,(R Z6797 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z732 15),Z4320,(R Z7780 u104 104),(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),Z5094,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6142 u104 104),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3376,(R (R Z7039 u82 82) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3654,(R (R Z7214 u82 82) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z985,Z4690,Z985,Z985⟩,⟨(R Z2107 u33 33),Z5450,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2881,Z6431,Z2881,Z2881⟩⟩,⟨⟨Z376,Z3854,(R Z7454 u104 104),Z376⟩,⟨(R Z1205 u22 22),Z4837,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2261,(R Z5817 u106 106),Z2261,Z2261⟩,⟨Z3095,Z6671,Z3095,Z3095⟩⟩,⟨⟨Z591,(R Z4106 u76 76),(R Z7642 u92 92),Z591⟩,⟨Z1480,(R (R Z4984 u76 76) u106 106),Z1480,Z1480⟩,⟨Z2465,(R Z5982 u92 92),Z2465,Z2465⟩,⟨Z3229,(R Z6827 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z754 79),(R Z4360 u120 120),(R Z7818 u104 104),(R u79 Z754 79)⟩,⟨(R u36 (R u34 Z1833 34) 36),Z5167,(R u36 (R u34 Z1833 34) 36),(R u36 (R u34 Z1833 34) 36)⟩,⟨Z2645,(R Z6190 u82 82),Z2645,Z2645⟩,⟨Z3439,(R (R Z7088 u88 88) u104 104),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3460,(R Z7093 u88 88),(R u1 Z6 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4422,(R Z7825 u104 104),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u36 Z1838 36),(R Z5174 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2669,(R (R Z6207 u82 82) u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z195 1),Z3666,(R (R Z7232 u82 82) u92 92),(R u1 Z195 1)⟩,⟨Z990,(R Z4700 u120 120),Z990,Z990⟩,⟨Z2125,Z5484,Z2125,Z2125⟩,⟨(R u49 Z2917 49),Z6447,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z390,Z3863,(R Z7473 u104 104),Z390⟩,⟨(R Z1259 u26 26),(R Z4876 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5822 u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3105,Z6682,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z632 15),(R Z4120 u76 76),(R Z7657 u92 92),(R u15 Z632 15)⟩,⟨Z1493,(R Z4990 u76 76),Z1493,Z1493⟩,⟨Z2479,(R Z6002 u104 104),Z2479,Z2479⟩,⟨(R u63 Z3238 63),Z6834,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z7125,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4482,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1958 102),Z5218,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2732 113),(R Z6267 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3706,(R (R Z7277 u82 82) u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1053 86),(R Z4739 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u34 Z2151 34),Z5504,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2966,(R Z6507 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R Z7518 u88 88),(R u65 Z437 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z4895 u120 120),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2328,(R Z5839 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R Z6731 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,Z4172,(R Z7680 u92 92),Z691⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2525 113),Z6042,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R Z6867 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,Z7159,(R u65 Z63 65)⟩,⟨Z948,Z4628,Z948,Z948⟩,⟨Z1999,Z5286,Z1999,Z1999⟩,⟨(R u86 Z2788 86),Z6338,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3749,(R Z7317 u88 88),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1129,Z4764,Z1129,Z1129⟩,⟨Z2224,(R (R Z5635 u106 106) u120 120),Z2224,Z2224⟩,⟨(R Z3012 u106 106),Z6591,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z482 u26 26),Z4018,(R (R Z7551 u88 88) u104 104),(R Z482 u26 26)⟩,⟨(R Z1367 u31 31),(R Z4916 u76 76),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2358,Z5856,Z2358,Z2358⟩,⟨Z3195,(R Z6759 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z717,Z4230,Z7720,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5056 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6099,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6956 u88 88),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R (R Z7195 u82 82) u104 104),Z139⟩,⟨Z974,(R Z4660 u106 106),Z974,Z974⟩,⟨Z2039,Z5308,Z2039,Z2039⟩,⟨(R u127 Z2850 127),(R Z6382 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3823,(R (R Z7399 u88 88) u92 92),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),Z4808,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2250 36),(R Z5688 u106 106),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3062 127),(R Z6643 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4054 u76 76),Z7604,(R Z562 u76 76)⟩,⟨(R Z1418 u26 26),(R Z4954 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2397 u106 106),Z5903,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3216,(R Z6803 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4340,Z7788,(R (R u15 Z741 15) u31 31)⟩,⟨(R u36 (R u34 Z1822 34) 36),Z5100,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R u49 Z2609 49),Z6151,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,(R Z7048 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3465,(R (R Z7111 u92 92) u104 104),(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z765 15),(R Z4442 u106 106),(R Z7831 u104 104),(R u15 Z765 15)⟩,⟨(R (R Z1892 u33 33) u38 38),Z5178,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2695 u120 120),(R Z6215 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3682,(R (R Z7236 u82 82) u92 92),(R u1 Z213 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4710 u120 120),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R Z2134 u106 106),(R Z5490 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6470 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3873,(R (R Z7501 u88 88) u92 92),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),(R Z4880 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5826,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3114,Z6690,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z647 79),Z4132,(R Z7662 u92 92),(R u79 Z647 79)⟩,⟨Z1497,(R (R Z4999 u76 76) u120 120),Z1497,Z1497⟩,⟨(R Z2501 u104 104),Z6011,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3244 63),Z6848,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z7140,Z35⟩,⟨(R (R Z885 u22 22) u26 26),Z4490,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5239,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u113 Z2743 113),Z6278,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z3719,(R Z7286 u82 82),Z275⟩,⟨Z1063,(R Z4746 u76 76),Z1063,Z1063⟩,⟨Z2155,Z5508,Z2155,Z2155⟩,⟨(R Z2987 u26 26),Z6519,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3973 u76 76),(R (R Z7532 u88 88) u104 104),(R u65 Z447 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z4899,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2338,(R (R Z5844 u106 106) u120 120),Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z6739,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R Z4180 u120 120),(R Z7685 u92 92),Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5043 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),Z6066,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z6875,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z7166,(R u1 Z100 1)⟩,⟨Z952,Z4636,Z952,Z952⟩,⟨Z2016,Z5291,Z2016,Z2016⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6347,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3760,(R Z7340 u92 92),(R u15 Z308 15)⟩,⟨Z1136,Z4771,Z1136,Z1136⟩,⟨Z2237,(R Z5640 u120 120),Z2237,Z2237⟩,⟨(R u63 Z3030 63),(R Z6603 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4026,(R Z7556 u88 88),(R u90 Z491 90)⟩,⟨(R Z1388 u92 92),(R Z4920 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2367,(R Z5861 u120 120),Z2367,Z2367⟩,⟨Z3199,Z6776,Z3199,Z3199⟩⟩,⟨⟨Z721,Z4238,(R Z7769 u104 104),Z721⟩,⟨(R u36 Z1770 36),Z5065,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2548 49),Z6107,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3321,(R Z6977 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z158,Z3637,(R (R Z7207 u82 82) u88 88),Z158⟩,⟨Z978,(R Z4672 u106 106),Z978,Z978⟩,⟨(R u36 Z2049 36),Z5435,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2863,(R Z6398 u88 88),Z2863,Z2863⟩⟩,⟨⟨Z354,Z3830,(R Z7408 u88 88),Z354⟩,⟨(R u32 Z1190 32),Z4812,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2254,Z5693,Z2254,Z2254⟩,⟨Z3085,Z6654,Z3085,Z3085⟩⟩,⟨⟨Z581,(R Z4072 u76 76),Z7631,Z581⟩,⟨Z1465,(R Z4961 u76 76),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5939,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3221,(R Z6818 u92 92),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z745 79),Z4350,Z7793,(R u79 Z745 79)⟩,⟨(R u36 Z1826 36),(R Z5124 u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2623 113),Z6166,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,(R Z7061 u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R Z7115 u92 92),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4452,Z7839,(R u79 Z786 79)⟩,⟨(R Z1897 u33 33),Z5185,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6227 u82 82),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R Z7260 u82 82),(R u65 Z227 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4724 u120 120),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2142,Z5494,Z2142,Z2142⟩,⟨(R u113 Z2947 113),(R Z6476 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R (R Z7506 u88 88) u92 92),(R u1 Z408 1)⟩,⟨Z1277,(R Z4885 u106 106),Z1277,Z1277⟩,⟨Z2304,Z5831,Z2304,Z2304⟩,⟨(R Z3122 u92 92),Z6703,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z658 79),Z4144,(R (R Z7671 u92 92) u104 104),(R u79 Z658 79)⟩,⟨(R u32 Z1504 32),(R Z5031 u76 76),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2505 u104 104),Z6019,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3250 127),Z6852,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3542,Z7147,(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z889 u22 22) u26 26),Z4498,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5244 u120 120),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2753,(R Z6294 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3733,(R Z7292 u82 82),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u86 Z1112 86),(R Z4750 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2211,(R Z5595 u120 120),Z2211,Z2211⟩,⟨(R Z2991 u26 26),(R Z6574 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z455,Z3982,(R (R Z7539 u88 88) u104 104),Z455⟩,⟨Z1345,Z4903,Z1345,Z1345⟩,⟨Z2345,(R Z5848 u106 106),Z2345,Z2345⟩,⟨Z3175,Z6745,Z3175,Z3175⟩⟩,⟨⟨Z707,Z4194,Z7699,Z707⟩,⟨(R u32 Z1624 32),(R (R Z5048 u76 76) u120 120),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2533 113),Z6078,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),Z6882,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7172,(R u65 Z116 65)⟩,⟨Z965,Z4646,Z965,Z965⟩,⟨(R Z2025 u104 104),(R Z5296 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6359 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3764,Z7349,(R u15 Z320 15)⟩,⟨(R Z1151 u31 31),(R Z4781 u120 120),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2242,(R Z5647 u120 120),Z2242,Z2242⟩,⟨(R u63 Z3037 63),Z6619,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4034,(R Z7560 u88 88),(R u15 Z518 15)⟩,⟨Z1393,(R Z4929 u76 76),Z1393,Z1393⟩,⟨Z2377,(R Z5866 u120 120),Z2377,Z2377⟩,⟨Z3203,(R Z6793 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z728 15),Z4250,(R Z7777 u104 104),(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),Z5072,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2568 113),(R Z6122 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,(R Z7019 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z173,Z3644,(R (R Z7211 u82 82) u88 88),Z173⟩,⟨Z982,(R Z4682 u120 120),Z982,Z982⟩,⟨Z2084,Z5441,Z2084,Z2084⟩,⟨Z2875,(R Z6423 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z372,Z3845,(R Z7429 u92 92),Z372⟩,⟨(R u32 Z1200 32),Z4834,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2258,(R Z5702 u120 120),Z2258,Z2258⟩,⟨Z3092,Z6663,Z3092,Z3092⟩⟩,⟨⟨Z588,(R Z4098 u76 76),(R Z7639 u92 92),Z588⟩,⟨(R Z1471 u31 31),(R Z4965 u76 76),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5963 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3225,(R Z6824 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z750 79),Z4356,(R Z7802 u104 104),(R u79 Z750 79)⟩,⟨(R u36 (R u34 Z1830 34) 36),Z5134,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u113 Z2634 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,Z7081,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R Z7121 u104 104),(R u65 Z26 65)⟩,⟨Z811,(R Z4460 u120 120),Z7847,Z811⟩,⟨(R u102 Z1905 102),(R Z5191 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2707 49),(R Z6246 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,(R (R Z7272 u82 82) u104 104),(R u65 Z238 65)⟩,⟨(R Z1048 u22 22),(R Z4733 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2146,(R Z5500 u120 120),Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R Z6483 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3881,(R (R Z7510 u88 88) u92 92),(R u1 Z420 1)⟩,⟨(R u90 Z1321 90),Z4889,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2318,(R Z5835 u120 120),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z6714 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,(R Z4164 u106 106),(R Z7675 u92 92),Z671⟩,⟨(R u90 Z1532 90),(R Z5035 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2514 49),Z6030,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R Z6863 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,(R Z7154 u104 104),(R u1 Z43 1)⟩,⟨Z938,Z4512,Z938,Z938⟩,⟨Z1980,Z5253,Z1980,Z1980⟩,⟨(R (R Z2777 u22 22) u38 38),Z6326,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3741,(R (R Z7308 u88 88) u92 92),(R u102 Z288 102)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4756,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2217,(R Z5629 u120 120),Z2217,Z2217⟩,⟨Z3002,Z6583,Z3002,Z3002⟩⟩,⟨⟨Z466,Z3998,(R (R Z7547 u88 88) u104 104),Z466⟩,⟨Z1357,(R Z4909 u76 76),Z1357,Z1357⟩,⟨Z2351,(R Z5852 u106 106),Z2351,Z2351⟩,⟨Z3185,(R (R Z6752 u82 82) u92 92),Z3185,Z3185⟩⟩,⟨⟨Z713,Z4206,(R Z7714 u104 104),Z713⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5052 u76 76),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2537 113),Z6086,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z6903 u82 82) u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R (R Z7181 u82 82) u104 104),(R u65 Z127 65)⟩,⟨Z970,(R Z4654 u106 106),Z970,Z970⟩,⟨(R u36 Z2035 36),Z5303,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2826 63),(R (R Z6374 u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3794,(R Z7381 u104 104),(R u79 Z335 79)⟩,⟨Z1167,Z4801,Z1167,Z1167⟩,⟨Z2246,Z5652,Z2246,Z2246⟩,⟨(R u127 Z3051 127),(R Z6635 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4044,(R Z7565 u88 88),(R u79 Z551 79)⟩,⟨Z1404,(R (R Z4934 u76 76) u120 120),Z1404,Z1404⟩,⟨(R u102 Z2388 102),(R Z5870 u120 120),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3211,(R (R Z6799 u88 88) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z734 15),Z4321,(R Z7781 u104 104),(R u15 Z734 15)⟩,⟨Z1817,(R Z5095 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2597 49),(R Z6143 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R (R Z7041 u82 82) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3656,(R (R Z7220 u82 82) u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨Z986,Z4692,Z986,Z986⟩,⟨(R Z2108 u33 33),(R Z5451 u120 120),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2883,Z6434,Z2883,Z2883⟩⟩,⟨⟨Z377,Z3858,Z7463,Z377⟩,⟨Z1235,Z4841,Z1235,Z1235⟩,⟨(R u36 Z2262 36),(R Z5818 u106 106),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3096,Z6674,Z3096,Z3096⟩⟩,⟨⟨Z618,(R Z4108 u76 76),(R (R Z7653 u92 92) u104 104),Z618⟩,⟨Z1482,(R Z4986 u76 76),Z1482,Z1482⟩,⟨Z2475,Z5986,Z2475,Z2475⟩,⟨(R u63 Z3232 63),(R Z6828 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4362,(R Z7819 u104 104),(R u79 Z757 79)⟩,⟨(R u36 (R u34 Z1834 34) 36),Z5168,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨Z2647,(R Z6198 u82 82),Z2647,Z2647⟩,⟨Z3451,(R Z7089 u88 88),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36670 ok36670)
