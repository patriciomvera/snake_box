import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s35359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 909808493555646484) (lf 57349)) (node (lf 15100813469) (lf 981891934036115520) (lf 15100813469) (lf 15100813469)) (node (lf 59929625469003) (lf 981883686490947630) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429734148749317144652) (lf 891817739512496148) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731907717) (lf 3342701) (lf 972885277557686308) (lf 9731907717)) (node (lf 16040452239) (lf 810733704497561616) (lf 16040452239) (lf 16040452239)) (node (lf 51133264076869) (lf 1117004869854494796) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712114419) (lf 107764958167108) (lf 16712114419) (lf 16712114419))) (node (node (lf 1224996691971784712) (lf 878297595318222876) (lf 118758665027626) (lf 1224996691971784712)) (node (lf 11584834533905444192282) (lf 1116978477548273692) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136354476007624) (lf 8043681241621995257920) (lf 136354476007624) (lf 136354476007624)) (node (lf 1056887) (lf 76974940848136) (lf 1056887) (lf 1056887))) (node (node (lf 3959644179) (lf 981891932828155950) (lf 1062960569982451786) (lf 3959644179)) (node (lf 98531217821732469624815622) (lf 109963242962988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 8855446074954330406990) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 972852293282758664) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335431) (lf 3457359) (lf 7969876226739257507860) (lf 1335431)) (node (lf 1315106069256880132) (lf 1080973874818842696) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062962225558880396) (lf 7527172397661583638574) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 108864469516324) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3187075) (lf 15838576676) (lf 13624270987)) (node (lf 1466419) (lf 810743600102359056) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 1117024661063794800) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880279) (lf 1004418179181199434) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 981874339434151964) (lf 118759201898546) (lf 10403094675)) (node (lf 12953493661) (lf 819740899725983772) (lf 12953493661) (lf 12953493661)) (node (lf 53332555817037) (lf 963875879145603136) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023663) (lf 765686706262540296) (lf 2023663) (lf 2023663))) (node (node (lf 51129505521677) (lf 119858848358490) (lf 134156257230956) (lf 51129505521677)) (node (lf 48933166964805) (lf 864793387331960876) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 9150593986731289870426) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 882782497342259212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 9932963860) (lf 2483200005)) (node (lf 32438747504683) (lf 963883583041880142) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 1008906384169500726) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171752) (lf 891817740988891178) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 112710479093899) (lf 878297594512916496) (lf 8707628905994274553894) (lf 112710479093899)) (node (lf 8929061901273753084066) (lf 7379562399781945344016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061472918) (lf 918834385179476022) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943320) (lf 1826908) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 98966516703378) (lf 107214866432044) (lf 129755526299716) (lf 98966516703378)) (node (lf 1581217) (lf 900805693018800156) (lf 1581217) (lf 1581217)) (node (lf 778327) (lf 8855355999663247949896) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 97865662087176) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 963877534855512118) (lf 270351) (lf 270351)) (node (lf 118760746303684) (lf 1008916274136809516) (lf 118760746303684) (lf 118760746303684)) (node (lf 15503777959) (lf 9127583752) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 7969759128750899150860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 972868784883023908) (lf 10134560903)) (node (lf 59926403964965) (lf 981902379597906006) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605361344659) (lf 981890283963367488) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 945860937054306354) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 107212048072720) (lf 8707836071577133973542) (lf 3154239495)) (node (lf 100617327796375) (lf 1008885487811330064) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 8855301948771138011194) (lf 5973385289) (lf 5973385289)) (node (lf 2056411) (lf 118760074346584) (lf 2056411) (lf 2056411))) (node (node (lf 963870385950048390) (lf 98967724777518) (lf 13288308806) (lf 963870385950048390)) (node (lf 97926681115943859833552900) (lf 1080949679992766492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 981896874993287244) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 7748542312855034740744) (lf 3383707) (lf 3383707))) (node (node (lf 1564823) (lf 1008908582051905594) (lf 1564823) (lf 1564823)) (node (lf 129206509478091) (lf 123151745450028) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255266891) (lf 909832137485139980) (lf 8255266891) (lf 8255266891)) (node (lf 3350935) (lf 9395994636) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3424585) (lf 81370840072212) (lf 548869)) (node (lf 1008911880453062800) (lf 1080971125838446656) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 51132458639373) (lf 7084369475098456277038) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429720636300764741676) (lf 9932890132) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1138699) (lf 3457393) (lf 1098986069003108388) (lf 1138699)) (node (lf 8781505959233624260750) (lf 8264843985735028801552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1080977172347093070) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114357) (lf 1099000917779185732) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956873) (lf 837759151358033948) (lf 134151828045866) (lf 9731956873)) (node (lf 12550824091) (lf 837768497206870044) (lf 12550824091) (lf 12550824091)) (node (lf 51133398212635) (lf 7600977398250670227520) (lf 51133398212635) (lf 51133398212635)) (node (lf 974959) (lf 8707493781512778776584) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 1116988376039227438) (lf 14093713490) (lf 10537361555)) (node (lf 113812943986823) (lf 117659824472108) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990819) (lf 1080981565829988436) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 1098953083654569992) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3227987) (lf 9002893894868871446548) (lf 1597579)) (node (lf 10847144907794593103878) (lf 112155823800355) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43435743043599) (lf 7896134300734210031662) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 778276) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 118753430536228) (lf 7453250302387237781643)) (node (lf 11289920813158002606098) (lf 864790094165835792) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415315) (lf 8264979114614571089974) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577650871) (lf 1062972121162809418) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 134152364916786) (lf 14161207443)) (node (lf 105565599989916) (lf 7527109337371195686940) (lf 105565599989916) (lf 105565599989916)) (node (lf 51133398229021) (lf 1116998268757901376) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958079) (lf 972852292208590856) (lf 1958079) (lf 1958079))) (node (node (lf 10478164982626875818004) (lf 131953476264048) (lf 1098993765584699474) (lf 10478164982626875818004)) (node (lf 48933166964745) (lf 927847081589604396) (lf 48933166964745) (lf 48933166964745)) (node (lf 134156258156740) (lf 860268901815189512) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326245) (lf 972854491231846412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 945837291782946836) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 1008919579315667022) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 63228026216531) (lf 900822192135667770) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194349) (lf 14966669354) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479093893) (lf 878301992559493136) (lf 9002893904764476096550) (lf 112710479093893)) (node (lf 12148170901) (lf 8855301925681393827856) (lf 12148170901) (lf 12148170901)) (node (lf 48934106603593) (lf 8265069186607118663734) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754200477940) (lf 1826920) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1237015) (lf 109964249595948) (lf 8707809066472044118084) (lf 1237015)) (node (lf 581699) (lf 7600977378459460927516) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 981894675970031688) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 107761266884616) (lf 17248952513) (lf 17248952513))) (node (node (lf 778255) (lf 1116992774085738550) (lf 778255) (lf 778255)) (node (lf 118760746303624) (lf 112155823800364) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642341) (lf 105012488011784) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506479) (lf 97865930522636) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 11408850980) (lf 13355835527)) (node (lf 1351139264859291660) (lf 1117010366271782998) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1089990970752647314) (lf 918844287226576968) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 1062954527366152242) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 981891930814890000) (lf 97867943788586) (lf 13892722831)) (node (lf 855784546461073558) (lf 8855446040869469945872) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967257) (lf 9150503897146556252218) (lf 8120967257) (lf 8120967257)) (node (lf 16846250203) (lf 129757338239068) (lf 16846250203) (lf 16846250203))) (node (node (lf 270357) (lf 878304193596047406) (lf 7969939304621831503942) (lf 270357)) (node (lf 125907840311429) (lf 9150566931048665137180) (lf 125907840311429) (lf 125907840311429)) (node (lf 942183) (lf 8265105227498765598796) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 8707773004689676255240) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1116994973108994106) (lf 1318945) (lf 1318945)) (node (lf 129206375243915) (lf 1080981565829988396) (lf 129206375243915) (lf 129206375243915)) (node (lf 15906726091) (lf 945860934504169484) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 945832894541742092) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 7969741118750436147220) (lf 77978150488493595035746308)) (node (lf 352291) (lf 927851485340483656) (lf 352291) (lf 352291)) (node (lf 130305886871749) (lf 9150404811357684154414) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 105013293318164) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885902347) (lf 3178869) (lf 1062958370958917668) (lf 2885902347)) (node (lf 12953444497) (lf 819734300642869264) (lf 12953444497) (lf 12953444497)) (node (lf 64327672045589) (lf 123157382692948) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 14966898758) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 900809546141335580) (lf 1098971775352143914) (lf 10805715081)) (node (lf 138001260109995) (lf 927840489754443804) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 8265060184905422045248) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 7453151213295266594824) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 102266662314042) (lf 14496366680) (lf 12550627475)) (node (lf 118211393151111) (lf 136351522422828) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852597349) (lf 1117012562409111636) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3359063) (lf 891794096254402580) (lf 1089541)) (node (lf 15503581351) (lf 981896882039767116) (lf 15503581351) (lf 15503581351)) (node (lf 131405532717255) (lf 1116988373153251374) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 14966030372) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217707533) (lf 3539327) (lf 129749620588580) (lf 42334217707533)) (node (lf 133602945179827) (lf 98965710864400) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415255) (lf 864791189650931766) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147509) (lf 14093639762) (lf 8121147509) (lf 8121147509))) (node (node (lf 7748434236364146507923) (lf 107214061027372) (lf 108864805060676) (lf 7748434236364146507923)) (node (lf 516151) (lf 7600923335263932383260) (lf 516151) (lf 516151)) (node (lf 51132995575837) (lf 8855419045659984740416) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034753) (lf 91268592222216) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361549) (lf 864791194952532022) (lf 1062968266563846232) (lf 10537361549)) (node (lf 57729259970569) (lf 1008911876090232876) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 860280996443275272) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 1098955282677268492) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3342685) (lf 972858890352525332) (lf 13221666949)) (node (lf 102816082649227) (lf 117660831105108) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 1008908583192756282) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255348851) (lf 1062972119015325738) (lf 8255348851) (lf 8255348851))) (node (node (lf 918820095555379338) (lf 878307490117713936) (lf 115459861659686) (lf 918820095555379338)) (node (lf 134152566751380) (lf 900799095949033488) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510288983) (lf 1116992771199762486) (lf 6510288983) (lf 6510288983)) (node (lf 140754200461528) (lf 15839518828) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 712727) (lf 117658683621420) (lf 8707836088069808390212) (lf 712727)) (node (lf 1630403) (lf 8265060165114212745244) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517664) (lf 8265105225299742343240) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3219847) (lf 8707745983091911983112) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 900827140340645946) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 1080976068271767596) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282160193960349040712) (lf 860268902083624972) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309875) (lf 882782498953134092) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 93465468026916) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 1080983770423492698) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327403610195) (lf 1008916279774150728) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 13154902084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 1080971122617221136) (lf 7969876238833885413418) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 819740897712635932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 1080966172667183162) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056437) (lf 5460866824533992112136) (lf 2056437) (lf 2056437))) (node (node (lf 270345) (lf 900827139535339566) (lf 1062958370959196230) (lf 270345)) (node (lf 1026930679425286276) (lf 98967723819052) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925349) (lf 8855446073854818779212) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 9127657480) (lf 3244301) (lf 3244301))) (node (node (lf 6509830173) (lf 918839888039215168) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 1117015860944044076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 1062954524816015372) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 9002983962463372509196) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 7969759133148945661972) (lf 1335429)) (node (lf 1466531) (lf 963880284506996808) (lf 1466531) (lf 1466531)) (node (lf 129756131049668) (lf 864786791604420654) (lf 129756131049668) (lf 129756131049668)) (node (lf 1957999) (lf 1098983322371915796) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 3342709) (lf 14093533220) (lf 10403029131)) (node (lf 1974465) (lf 927820693310373904) (lf 1974465) (lf 1974465)) (node (lf 65426915254343) (lf 1008926175378800730) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130803) (lf 1098987173548294214) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 927848736091652124) (lf 108863597101106) (lf 5570207763)) (node (lf 1581243) (lf 1080962877085319196) (lf 1581243) (lf 1581243)) (node (lf 1126021967331868826) (lf 8043708263219759530048) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056439) (lf 666607517815701512) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 112162266964044) (lf 15838576732) (lf 14698373275)) (node (lf 8486430125394151096454) (lf 100061195714604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 8265123247394833252438) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 666609717644263436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 909808495569223700) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1080976073842098252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 900819993112412214) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 12819152934) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 81000834017446539126980612) (lf 734172510832263184) (lf 1099008059235991588) (lf 81000834017446539126980612)) (node (lf 133603213631667) (lf 1116991673299042320) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 900819986669961270) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 14967046232) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182981046450943836164) (lf 13087703084) (lf 115461874925636) (lf 10182981046450943836164)) (node (lf 1564855) (lf 8855301932278463594524) (lf 1564855) (lf 1564855)) (node (lf 12839352759550854397980) (lf 7600977402648716738632) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105593) (lf 93467615510536) (lf 2105593) (lf 2105593))) (node (node (lf 10537312397) (lf 927848737836482614) (lf 10537312397) (lf 10537312397)) (node (lf 119310502125765) (lf 927851479636181036) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 891817738707189768) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 6567806579146423091212) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 1098959680724238356) (lf 4764803079)) (node (lf 1053937981793255562) (lf 123158389325908) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222074355730) (lf 918839889180065856) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332435) (lf 891817741525762098) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973579) (lf 918841536031588368) (lf 129753513033766) (lf 1140973579)) (node (lf 3691307031) (lf 9150503874056812068880) (lf 3691307031) (lf 3691307031)) (node (lf 53332287332425) (lf 7379562422871689527354) (lf 53332287332425) (lf 53332287332425)) (node (lf 8255266875) (lf 1004421478253002834) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429642899) (lf 123158389325868) (lf 1098986069003403332) (lf 14429642899)) (node (lf 46734412161093) (lf 8265069172313467502620) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668568) (lf 9150666034429723279432) (lf 140752589668568) (lf 140752589668568)) (node (lf 3318163) (lf 7969885227341442498568) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 107214866645050) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 1080977167783411756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 860285394758287372) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 8707754992490189996044) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899086345) (lf 3178861) (lf 891820483057057828) (lf 4899086345)) (node (lf 11745452175) (lf 1117015863829921888) (lf 11745452175) (lf 11745452175)) (node (lf 51132995624981) (lf 963882482523619404) (lf 51132995624981) (lf 51132995624981)) (node (lf 1675405039932162132) (lf 1004418178778546244) (lf 1675405039932162132) (lf 1675405039932162132))) (node (node (lf 18143082815497) (lf 89620667007004) (lf 891806191687614506) (lf 18143082815497)) (node (lf 991297) (lf 85767544471580) (lf 991297) (lf 991297)) (node (lf 123159866687688) (lf 7527172407557188288576) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105581) (lf 6567671468958578475016) (lf 2105581) (lf 2105581))) (node (node (lf 1946378259) (lf 95668451049518) (lf 13556842570) (lf 1946378259)) (node (lf 47834057990151) (lf 927837185984806956) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 1008919572671791182) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 945830694713180168) (lf 3408145) (lf 3408145))) (node (node (lf 4362346513) (lf 105564055699520) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 900818893198131246) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 860280997248581652) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 1062926485121990668) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 9932406804) (lf 90117)) (node (lf 12953329809) (lf 1008911880586788928) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688525) (lf 1008905284255219758) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749317144620) (lf 909832138022010900) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13490004101) (lf 3285391) (lf 107758314094628) (lf 13490004101)) (node (lf 96218744414351) (lf 7379400270195359711248) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672078421) (lf 113261777944654) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641320629) (lf 1062957277017636932) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224996691971768328) (lf 98966986522652) (lf 11409260586) (lf 1224996691971768328)) (node (lf 11585104751532957909018) (lf 810743600907665436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 8265042170506912530496) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 7969624018563054534664) (lf 1056879) (lf 1056879))) (node (node (lf 6107127827) (lf 1008901984982138926) (lf 1098989367538286666) (lf 6107127827)) (node (lf 98531217821735768159698950) (lf 112162266251308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 9150666037728258162766) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 8707836055084459556872) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3490127) (lf 882786896999645204) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1117002671837872200) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129756131000460) (lf 900815588623450158) (lf 129756131000460) (lf 129756131000460)) (node (lf 16175194347) (lf 111063492804644) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3219847) (lf 16375513124) (lf 11476885643)) (node (lf 32439284424723) (lf 7379481334988652527632) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215151126) (lf 7084387493895012302902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 122609103241290) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 11946131506) (lf 12013707411)) (node (lf 1581237) (lf 8264961085922410414108) (lf 1581237) (lf 1581237)) (node (lf 53332555816989) (lf 981890277923520576) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 882780298319003656) (lf 2023647) (lf 2023647))) (node (node (lf 51129237020685) (lf 119859855130714) (lf 972892974407680082) (lf 51129237020685)) (node (lf 57729259987013) (lf 1080966172666970156) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 9150666047623862812768) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 891789696731217932) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 129752305074196) (lf 4630683653)) (node (lf 58827026571307) (lf 981897979403911246) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728595) (lf 1080963978207559734) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723052) (lf 909832139498405930) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720901) (lf 98966986424336) (lf 97867675353126) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 7527136352371890192400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 7896125297933001785398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554777) (lf 852031) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 98966046916740) (lf 105564055535660) (lf 134153572876356) (lf 98966046916740)) (node (lf 2105537) (lf 8265042150715703230492) (lf 2105537) (lf 2105537)) (node (lf 778319) (lf 9150503904843137646664) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 801715507442368520) (lf 17249018081) (lf 17249018081))) (node (node (lf 778273) (lf 981891933365026870) (lf 778273) (lf 778273)) (node (lf 972888033719779464) (lf 1080973869248479276) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108016365720617126) (lf 14966390792) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359023) (lf 765688908641288204) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 801734195516096548) (lf 11208302727)) (node (lf 59926403964941) (lf 1008923975214694486) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970954113218) (lf 1008911881727639616) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 105015306584114) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 963859940119330832) (lf 9002983976757023670310) (lf 5301985295)) (node (lf 135801968418983) (lf 1080943082922999824) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901717) (lf 9150449853951027707962) (lf 8120901717) (lf 8120901717)) (node (lf 2056379) (lf 1099000919121363032) (lf 2056379) (lf 2056379))) (node (node (lf 1543675913) (lf 107214464729134) (lf 13288407110) (lf 1543675913)) (node (lf 125907840344261) (lf 1116978477548601372) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 1008918473160163404) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 7969903241739952013320) (lf 3178761) (lf 3178761))) (node (node (lf 1826967) (lf 1008913531397734458) (lf 1826967) (lf 1826967)) (node (lf 113813212455051) (lf 131948912214060) (lf 113813212455051) (lf 113813212455051)) (node (lf 7181262891) (lf 12818939916) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 9396092940) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 90119) (lf 3490121) (lf 1062930883167944724) (lf 90119)) (node (lf 1335331) (lf 1116998271643877440) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 7600878309163263246382) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148748914294828) (lf 14966489108) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 2885787659) (lf 3482023) (lf 13288128548) (lf 2885787659)) (node (lf 1581231) (lf 9150287701274697891856) (lf 1581231) (lf 1581231)) (node (lf 64327403610133) (lf 1117005969366122574) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641205941) (lf 909835989198389318) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88520417976457) (lf 878304192388087836) (lf 972870984175124522) (lf 88520417976457)) (node (lf 16845856947) (lf 864790094971142172) (lf 16845856947) (lf 16845856947)) (node (lf 104576584825608357357961242) (lf 918839882737614912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 909407) (lf 666607514057605128) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 1116999921649516590) (lf 129756465823826) (lf 10537361547)) (node (lf 127008023060679) (lf 119858847760428) (lf 127008023060679) (lf 127008023060679)) (node (lf 8929278100447367282850) (lf 1117010363385823316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 9003074032256896827400) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335443) (lf 3277139) (lf 108861583835156) (lf 1335443)) (node (lf 10847144912192639614982) (lf 112163272949836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339946054) (lf 8043708253324154880046) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943823) (lf 1826852) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 3408255) (lf 118754235842596) (lf 1155085)) (node (lf 11289920815357025861650) (lf 900818891184865296) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441748119) (lf 7379562420672666271798) (lf 119311441748119) (lf 119311441748119)) (node (lf 9150697582724241866934) (lf 1098989372571549770) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 1116982328255512604) (lf 972875383026942002) (lf 12013756563)) (node (lf 1564735) (lf 837755298235498524) (lf 1564735) (lf 1564735)) (node (lf 53332555767885) (lf 8265105220901695832128) (lf 53332555767885) (lf 53332555767885)) (node (lf 9445859000902036996286) (lf 74773770305544) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164982626875817996) (lf 131954483036272) (lf 1062964968028962898) (lf 10478164982626875817996)) (node (lf 57729259986953) (lf 105558753935404) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 666607518017028104) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 76971988254732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 8707809040083765051412) (lf 13221568645)) (node (lf 90068884532267570048622626) (lf 1080977171206242382) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 50033618214931) (lf 927843789899939898) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952557) (lf 105014769713194) (lf 17248952557) (lf 17248952557))) (node (node (lf 702640716170477700) (lf 837759150552727568) (lf 108862791794726) (lf 702640716170477700)) (node (lf 16443154611) (lf 9150449830861283524624) (lf 16443154611) (lf 16443154611)) (node (lf 5973401685) (lf 9150512902146787754038) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410315284696) (lf 15838576703) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 188435) (lf 112161125400620) (lf 9002956971651933814852) (lf 188435)) (node (lf 614467) (lf 918820091528314908) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 1008916274136907848) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 7748515291257270468616) (lf 17248821441) (lf 17248821441))) (node (node (lf 86441664369572614215221262) (lf 864793393975787578) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118760746287240) (lf 963882476215304236) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129454227529) (lf 105012488110088) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522863) (lf 7969795157547918180364) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 945849385739436068) (lf 11208417415)) (node (lf 1351139264859242508) (lf 1117010368419266646) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8929206034056095482002) (lf 927851486481334344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 1098983324385181746) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 8707664936990316838954) (lf 11745222795)) (node (lf 1107989974220161190) (lf 9150593946049359642640) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901705) (lf 8265069188806141919290) (lf 8120901705) (lf 8120901705)) (node (lf 16846250171) (lf 129755190755432) (lf 16846250171) (lf 16846250171))) (node (node (lf 172041) (lf 864786796906020910) (lf 972886377337913414) (lf 172041)) (node (lf 1026932878649893058) (lf 8855446047466539712540) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942187) (lf 9150548943038434689100) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 115457848393736) (lf 3326217) (lf 3326217))) (node (node (lf 270365) (lf 1116999922454822970) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 1117010363385823276) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 972882532268441612) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 972854491500707852) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 9002758786880050085908) (lf 1106053)) (node (lf 417827) (lf 927851487487967304) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 7600896323561772761134) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 81370236551188) (lf 16175177933) (lf 16175177933))) (node (node (lf 5033385995) (lf 3195253) (lf 13556596772) (lf 5033385995)) (node (lf 16174817455) (lf 864770297587662864) (lf 16174817455) (lf 16174817455)) (node (lf 64327135043605) (lf 131953475846228) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 108864469696582) (lf 8121147479) (lf 8121147479))) (node (node (lf 720655664502898824) (lf 900827138327379996) (lf 1062942977796407338) (lf 720655664502898824)) (node (lf 9224227823600260169882) (lf 98966516170780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855771) (lf 8855355995265201438784) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 81372987424776) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 107214867431482) (lf 129756868477016) (lf 14698111123)) (node (lf 127007486173319) (lf 864791188308672556) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047258181) (lf 1080987063388209236) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 81373255860236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3408215) (lf 891794097059708948) (lf 872488965)) (node (lf 12282290311) (lf 1008918477656555596) (lf 12282290311) (lf 12282290311)) (node (lf 113813078204559) (lf 9150593962542034059310) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 12818645028) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957888517) (lf 89619861889040) (lf 134148203970596) (lf 24740957888517)) (node (lf 102816485367955) (lf 981883684477681680) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 8265006136212335362102) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147497) (lf 14966997074) (lf 8121147497) (lf 8121147497))) (node (node (lf 1220629) (lf 12079956003) (lf 7969885260326791331908) (lf 1220629)) (node (lf 516143) (lf 864776895999770652) (lf 516143) (lf 516143)) (node (lf 12839366271999406669900) (lf 8855446067257749012544) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 8657969249) (lf 6567806576947399835656) (lf 8657969249) (lf 8657969249))) (node (node (lf 88521223348365) (lf 878307492667850806) (lf 1098997064119681112) (lf 88521223348365)) (node (lf 57730333745161) (lf 1080969471201902636) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 860285394489851912) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 6272640659568023879692) (lf 3326247) (lf 3326247)))) (node (node (node (lf 882786900221427845) (lf 3318163) (lf 8707836061681529323540) (lf 882786900221427845)) (node (lf 129204361715851) (lf 119857706909780) (lf 129204361715851) (lf 129204361715851)) (node (lf 102157552558725185994768402) (lf 1080966177230815290) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 1098983323848310826) (lf 7852679251) (lf 7852679251))) (node (node (lf 918820095354028164) (lf 900809545336029200) (lf 118758396592166) (lf 918820095354028164)) (node (lf 1499191) (lf 8043681215233716191248) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 8265123229802647207990) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056315) (lf 16376127604) (lf 2056315) (lf 2056315))) (node (node (lf 3691175955) (lf 119857706909740) (lf 9002983993249698086980) (lf 3691175955)) (node (lf 1663171) (lf 8855355975473992138780) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537184) (lf 9150548940839411433544) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3227907) (lf 9002893888271801679880) (lf 3227907) (lf 3227907))) (node (node (lf 1564833) (lf 918836589504331834) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 1117004865827602476) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196222757368004680) (lf 105012755988492) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326259) (lf 8707745985290935238668) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122313) (lf 3260777) (lf 1062942977795899428) (lf 1122313)) (node (lf 11142328850567594852366) (lf 1117012567442522202) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369429) (lf 1080973873812209736) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 13154115652) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 1116982327450206224) (lf 882798992432857130) (lf 13892968591)) (node (lf 532535) (lf 864776894657429532) (lf 532535) (lf 532535)) (node (lf 136903762043081) (lf 9150566947541339553850) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056429) (lf 630578717038575624) (lf 2056429) (lf 2056429))) (node (node (lf 729097) (lf 918829992434565166) (lf 115462277578826) (lf 729097)) (node (lf 1026932878448541828) (lf 864786790262095916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990885) (lf 9150593979034708475980) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 129751499767816) (lf 3293453) (lf 3293453))) (node (node (lf 270353) (lf 918841539252813888) (lf 270353) (lf 270353)) (node (lf 8634004080183119200394) (lf 1117024657037197356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 1062972117002059788) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 76972794019852) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 8707628896098669903892) (lf 1597573)) (node (lf 1315075282931302404) (lf 981894683016511560) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 112713499443340) (lf 8265006131814288850990) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211051) (lf 105015306240036) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476770955) (lf 3252619) (lf 14496235556) (lf 11476770955)) (node (lf 1974417) (lf 79170474704912) (lf 1974417) (lf 1974417)) (node (lf 48934106488855) (lf 1117012566435889242) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 13557555274) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 89620667334684) (lf 7969885250431186681906) (lf 5570256915)) (node (lf 12550840477) (lf 1116991674104348700) (lf 12550840477) (lf 12550840477)) (node (lf 1126021967331803290) (lf 8265069192104676802624) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056431) (lf 666607518621007880) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 113262785364046) (lf 16375513180) (lf 8043618171440365453450)) (node (lf 8486466154191170060422) (lf 1008906378532012076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 9150566962934502342742) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 8707529812508821061644) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 115458653700116) (lf 1409392645)) (node (lf 1368201) (lf 1117004870861127756) (lf 1368201) (lf 1368201)) (node (lf 999912930287337614) (lf 918834391621926966) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926084186217) (lf 11140849702) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 81000834017453136196747268) (lf 89619861700624) (lf 6567806593440074252326) (lf 81000834017453136196747268)) (node (lf 133602945163411) (lf 7084369458605781860368) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 8265042165009354391606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131097) (lf 753727) (lf 8121131097) (lf 8121131097))) (node (node (lf 99516339626131) (lf 100066497314860) (lf 118760409858116) (lf 99516339626131)) (node (lf 1564847) (lf 9150449837458353291292) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 918844280784126024) (lf 1826911) (lf 1826911)) (node (lf 2105585) (lf 7969759126551875895304) (lf 2105585) (lf 2105585))) (node (node (lf 720662262378037388) (lf 100066497560630) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 110514274869385) (lf 109956800512044) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 909832137216704520) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 7231889365801174908940) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 1062930883168501780) (lf 4764852231)) (node (lf 1053944578863022218) (lf 131952334995540) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361377491) (lf 927847088434823232) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 909832140035276850) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 134151559610406) (lf 3154255887)) (node (lf 30239992635415) (lf 8043708236831480463376) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 7527136375461634375738) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255135803) (lf 122609640112210) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 131952334995500) (lf 111063962566726) (lf 12282159239)) (node (lf 97926681115943860034904130) (lf 963856087936303132) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709958062240) (lf 927853679062138956) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326211) (lf 891787499184635912) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 963877535123947578) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 1117005965339246636) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255283307) (lf 882810539720867852) (lf 8255283307) (lf 8255283307)) (node (lf 3440955) (lf 111060070252556) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 909834881834975268) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 1117015865977405536) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158341) (lf 981896881033134156) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 972885284470063172) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035172900632860393480) (lf 85766403620892) (lf 8707755008982864412714) (lf 10035172900632860393480)) (node (lf 171531867521078) (lf 963856087935975452) (lf 171531867521078) (lf 171531867521078)) (node (lf 136354476007638) (lf 7600959383852160712768) (lf 136354476007638) (lf 136354476007638)) (node (lf 2007277) (lf 7231754255613330292744) (lf 2007277) (lf 2007277))) (node (node (lf 1946378251) (lf 107214061338670) (lf 129755928952906) (lf 1946378251)) (node (lf 98531217821735768226848834) (lf 1116988373152940076) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 9150548944137946316878) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 8707809033486695284744) (lf 3440913) (lf 3440913))) (node (node (lf 6509830161) (lf 107215269298240) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 918833291707645998) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722712141) (lf 860285395295158292) (lf 62129722712141) (lf 62129722712141)) (node (lf 3342661) (lf 1098955282677825548) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 972858889278357524) (lf 155653)) (node (lf 15100813457) (lf 1008913531800387648) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710733) (lf 1080962878293278766) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016382146554406048989228) (lf 9932627988) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490069641) (lf 3375473) (lf 107759119400996) (lf 13490069641)) (node (lf 131403384971431) (lf 7526974222785304559632) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076821) (lf 981897980544761934) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662517) (lf 1062972120760156228) (lf 16443662517) (lf 16443662517))) (node (node (lf 79724190736521) (lf 107214464581660) (lf 11409358890) (lf 79724190736521)) (node (lf 11585104751532957843482) (lf 7379481341585722294300) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398278219) (lf 8855337980866691924032) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 630578720796672008) (lf 1056863) (lf 1056863))) (node (node (lf 3959644171) (lf 1008913530592428078) (lf 118761349382226) (lf 3959644171)) (node (lf 118211393167559) (lf 113261777895468) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925283) (lf 981902372551442516) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 1098953083654471688) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3539279) (lf 882786897804951572) (lf 1204363)) (node (lf 1368103) (lf 927853684363739212) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 9150485876150976970798) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 122609103093796) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 3416479) (lf 115454895603748) (lf 13624369291)) (node (lf 11289668611578869858322) (lf 819754097892048912) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 103367511432038939215052822) (lf 7379535399074901999670) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 111063493050442) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 1008895937198424092) (lf 11946229810) (lf 14161191059)) (node (lf 1581213) (lf 9150404801462079504412) (lf 1581213) (lf 1581213)) (node (lf 51133398294605) (lf 1008911876090396736) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023615) (lf 891787497707962376) (lf 2023615) (lf 2023615))) (node (node (lf 10477894764999764770828) (lf 123157383241824) (lf 8707836095766389784658) (lf 10477894764999764770828)) (node (lf 40136939708425) (lf 900825483422728236) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1564767) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 9395535884) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 134150351650836) (lf 4630814725)) (node (lf 58827831877675) (lf 981897981551394894) (lf 58827831877675) (lf 58827831877675)) (node (lf 50033618231379) (lf 1116992775226589238) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723048) (lf 12819185706) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 112709673787525) (lf 107214464483344) (lf 107763280150566) (lf 112709673787525)) (node (lf 8929061900174174208146) (lf 7600923328666862616592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777753) (lf 8265060179407863906358) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 1564776) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 810733704834072708) (lf 107215269134380) (lf 7969939303522319876164) (lf 810733704834072708)) (node (lf 1597507) (lf 8855337961075482624028) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 9150512912042392404040) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 8707664918298619166728) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 1008913531129298998) (lf 221199) (lf 221199)) (node (lf 110514207752328) (lf 1117002666804314156) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642343) (lf 945860934235734024) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 765688909446594572) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 882798990016725028) (lf 13355786375)) (node (lf 59926403915789) (lf 1008923977362178134) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380672499858) (lf 1080969475765698624) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 105015306682418) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 7231925411090868355114) (lf 9731956875)) (node (lf 135801968418967) (lf 8265123208911926280208) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526963769417) (lf 9150485882748046737466) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846315739) (lf 12818645084) (lf 16846315739) (lf 16846315739))) (node (node (lf 188437) (lf 878301994572759086) (lf 129755660517446) (lf 188437)) (node (lf 112713432342661) (lf 8855401011470265925660) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 1080976068271833164) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 909801897694150664) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 1080966176089964602) (lf 1564815) (lf 1564815)) (node (lf 129207314784459) (lf 136347495596076) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040960235) (lf 9396019212) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 129751768203276) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 7231871355800711905300) (lf 155655)) (node (lf 303139) (lf 1116999922857476160) (lf 303139) (lf 303139)) (node (lf 59929625468941) (lf 819750795330633774) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175177963) (lf 945860935041040404) (lf 16175177963) (lf 16175177963))) (node (node (lf 5033271307) (lf 3506545) (lf 972886377069330468) (lf 5033271307)) (node (lf 1433745) (lf 783705503087034384) (lf 1433745) (lf 1433745)) (node (lf 64327672045637) (lf 117659824472148) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547829) (lf 13289119814) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731940489) (lf 864780749122306076) (lf 8707836073776157229098) (lf 9731940489)) (node (lf 12550758555) (lf 900818891990171676) (lf 12550758555) (lf 12550758555)) (node (lf 104576584825608357357895706) (lf 7896125303430559924288) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 6272559592575707807752) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 100067639058486) (lf 134154512400466) (lf 12550643867)) (node (lf 118210990497927) (lf 123157382692908) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 1008926169741606996) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 666609713080860684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3293523) (lf 7748524305053594992660) (lf 1597587)) (node (lf 12282355879) (lf 963882483530252364) (lf 12282355879) (lf 12282355879)) (node (lf 12322920488879339945998) (lf 981880382318870574) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 115461539381284) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 3473791) (lf 1062968266563715108) (lf 24740957921293)) (node (lf 102816619602099) (lf 918833289694380048) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415303) (lf 7527136373262611120182) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 14093533247) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 8707836078174203740210) (lf 14161240211)) (node (lf 532543) (lf 7379562406379015110684) (lf 532543) (lf 532543)) (node (lf 53332555767837) (lf 8855401031261475225664) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034801) (lf 1062924286098178056) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 837769597188259894) (lf 118754235875416) (lf 86322065875085)) (node (lf 57730333745221) (lf 963875879145439276) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 105012487553032) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 76972793561100) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 9002956945263654748180) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1080977173353726030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63227757748243) (lf 102266661666874) (lf 63227757748243) (lf 63227757748243)) (node (lf 140753663541484) (lf 105014769811498) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7526974222789667537028) (lf 878304191582781456) (lf 7969885243834116915238) (lf 7526974222789667537028)) (node (lf 134702322573461) (lf 7527172381168909221904) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348809) (lf 963870381587464246) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905708437720) (lf 15839256684) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 188423) (lf 112163272884268) (lf 972885277826285636) (lf 188423)) (node (lf 680003) (lf 7896125283639350624284) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1080973869248577608) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7969876220142187741192) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 878307492936286266) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 981896874993221676) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1062954524547579912) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 107761535320076) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 972870983906312228) (lf 13355901063)) (node (lf 1433647) (lf 1008926174237950042) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 109963243061320) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 891820491177246788) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 1008913528579162128) (lf 7305793452179133595690) (lf 13892706443)) (node (lf 1107989974220161174) (lf 783712100156801052) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103972048137830297584173128) (lf 981886979388637242) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16846119099) (lf 134153237332072) (lf 16846119099) (lf 16846119099))) (node (node (lf 5972860937) (lf 878307492130979886) (lf 972886378143219782) (lf 5972860937)) (node (lf 918844288368394372) (lf 9150593952646429409308) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 106994141370981130044981282) (lf 8265123241897275113548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 118756383326216) (lf 3178765) (lf 3178765))) (node (node (lf 2214830097) (lf 900825489529700416) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 1080983764853276716) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 105012756447244) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 972854492306014220) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 7231889370199221420052) (lf 1138821)) (node (lf 1368227) (lf 109956800512035) (lf 1368227) (lf 1368227)) (node (lf 130305886871693) (lf 7379562416274619760686) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 105013293416468) (lf 15906676941) (lf 15906676941))) (node (node (lf 5033517067) (lf 3277173) (lf 111056849027108) (lf 5033517067)) (node (lf 16174669969) (lf 900799095143497744) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 136351522422868) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 122608834805830) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 918823944650850332) (lf 107764085456946) (lf 1204243)) (node (lf 12953542837) (lf 981883685282988060) (lf 12953542837) (lf 12953542837)) (node (lf 1126021967331868874) (lf 9150503900445091135552) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105567) (lf 7748299118475156291592) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 105565197197376) (lf 134154915053656) (lf 12550627467)) (node (lf 8486466157489772093634) (lf 900819985864507436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047258149) (lf 1117015860944044116) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 7969660049559096819724) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 8707754996888236507156) (lf 1409359877)) (node (lf 15503646887) (lf 1008918479804039244) (lf 15503646887) (lf 15503646887)) (node (lf 131405532717199) (lf 9150666020136072118318) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 134153237332004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42334217805837) (lf 95668450910254) (lf 129749620686884) (lf 42334217805837)) (node (lf 133603213615283) (lf 1008905282241953808) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211661586583) (lf 8855301946572114755638) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034805) (lf 14497079384) (lf 8658034805) (lf 8658034805))) (node (node (lf 5704491029) (lf 12080930860) (lf 111063828348996) (lf 5704491029)) (node (lf 1581247) (lf 8043645193033766928412) (lf 1581247) (lf 1581247)) (node (lf 105180088500219139439820828) (lf 9150593972437638709312) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8657969217) (lf 7231889363602151653384) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813397) (lf 900827140072210486) (lf 1099008059235991656) (lf 10805813397)) (node (lf 12101460469257547055112) (lf 1116998268757737516) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798631) (lf 801715506838388744) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 91268860657676) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3375457) (lf 9002983966861419020308) (lf 1105927)) (node (lf 837765199679471754) (lf 119859854393428) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438002440724053245970) (lf 1116994974249844794) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 882810542271004722) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095555379332) (lf 900827137522073616) (lf 11140825126) (lf 918820095555379332)) (node (lf 3691405351) (lf 9150485859658302554128) (lf 3691405351) (lf 3691405351)) (node (lf 5973401673) (lf 9150593966940080570422) (lf 5973401673) (lf 5973401673)) (node (lf 8255332443) (lf 16375513183) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838921751) (lf 119859854393388) (lf 1098986069003305028) (lf 5838921751)) (node (lf 1728707) (lf 9150503880653881835548) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695200) (lf 8855446071655795523656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 7453376393276635529224) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 927843788759089210) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 981897974504865836) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196226605860044872) (lf 860280996711710732) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277113) (lf 108861046964236) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1140924423) (lf 3309929) (lf 11945787428) (lf 1140924423)) (node (lf 11142328850567594819598) (lf 1080987066810892384) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995625029) (lf 1117002670831239240) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272316500) (lf 14966882372) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7600842263877932630150) (lf 1116999919636250640) (lf 8707746001783609655338) (lf 7600842263877932630150)) (node (lf 8120705079) (lf 900805692213264412) (lf 8120705079) (lf 8120705079)) (node (lf 136904298930377) (lf 9150593969139103825978) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248985325) (lf 6124949611188743929864) (lf 17248985325) (lf 17248985325))) (node (node (lf 10330573015638220111880) (lf 918841538044854318) (lf 118760812511306) (lf 10330573015638220111880)) (node (lf 1630279) (lf 900815587817930796) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 9150666036628746534988) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 134149546344456) (lf 3326221) (lf 3326221))) (node (node (lf 532513) (lf 927847087293972544) (lf 532513) (lf 532513)) (node (lf 8634058123378647646346) (lf 819754099905314862) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 1098983321835044876) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 1062926485121892364) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 107762072190996) (lf 1138823)) (node (lf 1315106069726666786) (lf 1008916280780783688) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1062962225558880396) (lf 8855301942174068244526) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211023) (lf 107764957872164) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3449251) (lf 753700) (lf 13624254603)) (node (lf 16174817425) (lf 1080943082922672144) (lf 16174817425) (lf 16174817425)) (node (lf 65426781003847) (lf 1080987067951743072) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 13556768842) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 107212853379100) (lf 111062620389426) (lf 5570453523)) (node (lf 1532085) (lf 7084369465202851627036) (lf 1532085) (lf 1532085)) (node (lf 9224371956382669815962) (lf 8855365002464456196160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 8707529810309797806088) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 13087703124) (lf 15838576744) (lf 1286173)) (node (lf 8486466157489704943750) (lf 1080963973643681836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 9150593984532266614870) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 765688905285795852) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 118757188632596) (lf 2483134469)) (node (lf 1360008) (lf 113260637093966) (lf 1360008) (lf 1360008)) (node (lf 1071978770998050958) (lf 100067638411318) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 860285396771553322) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720907) (lf 107212047745040) (lf 7231889380094826070054) (lf 86321394720907)) (node (lf 133603213598867) (lf 9150404794865009737744) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 8855337975369133785142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8658034793) (lf 1564764) (lf 8658034793) (lf 8658034793))) (node (node (lf 810733704834072708) (lf 107214597963820) (lf 13154091076) (lf 810733704834072708)) (node (lf 1581121) (lf 7527172387765978988572) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 7896125307828606435400) (lf 794719) (lf 794719)) (node (lf 2105569) (lf 765686710423339016) (lf 2105569) (lf 2105569))) (node (node (lf 270363) (lf 107214598209590) (lf 270363) (lf 270363)) (node (lf 119310502125705) (lf 963880277192015916) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 9127321608) (lf 16577781959) (lf 16577781959)) (node (lf 3375405) (lf 7305676342096147333132) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 765703198936973348) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 131954482479188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 105565196550208) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 12819251250) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 927848735286345744) (lf 7969939287029645459494) (lf 5301739535)) (node (lf 65424633258023) (lf 8265069165716397735952) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288981) (lf 864793388674187322) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 1098993770618060882) (lf 2056435) (lf 2056435))) (node (node (lf 14429642887) (lf 136350381572140) (lf 115462009143366) (lf 14429642887)) (node (lf 97926681079912863791333380) (lf 981870486714220572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668512) (lf 8265069198701746569292) (lf 140752589668512) (lf 140752589668512)) (node (lf 3350935) (lf 891787499989942280) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 981886984287633466) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 117653516222508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 1004410478438940684) (lf 7315742795) (lf 7315742795)) (node (lf 3473723) (lf 115458116829196) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9731907719) (lf 3244397) (lf 13153894436) (lf 9731907719)) (node (lf 11745419407) (lf 1117024662070427760) (lf 11745419407) (lf 11745419407)) (node (lf 46734814781461) (lf 1008918478797406284) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675403390463279188) (lf 107758515617860) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1224988445433233416) (lf 107212853051420) (lf 111062083518506) (lf 1224988445433233416)) (node (lf 1531963) (lf 1008892084880769052) (lf 1531963) (lf 1531963)) (node (lf 136354006221000) (lf 900825484228100160) (lf 136354006221000) (lf 136354006221000)) (node (lf 140754267570412) (lf 7305541231908302716936) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 3959660571) (lf 963877534318641198) (lf 134153975529546) (lf 3959660571)) (node (lf 98530627489893313900199942) (lf 100067638165548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 8265123242996786741326) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 9002956938666584981512) (lf 3457297) (lf 3457297))) (node (node (lf 6510092321) (lf 963877535526600768) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 927840490962403374) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712109) (lf 882810540257738772) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162439) (lf 765693303332306964) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 81370034765844) (lf 286725)) (node (lf 15101075617) (lf 1080969474624847936) (lf 15101075617) (lf 15101075617)) (node (lf 59929625468997) (lf 1116991675312308270) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429734148749316948012) (lf 12819005460) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 900799099506311300) (lf 3441009) (lf 1062957271447273508) (lf 900799099506311300)) (node (lf 131403384971407) (lf 702640712344371216) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 1008919578309034062) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712114405) (lf 1098986074036666436) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956877) (lf 878301993364799516) (lf 129753781469226) (lf 9731956877)) (node (lf 12550824107) (lf 7527055294175667142684) (lf 12550824107) (lf 12550824107)) (node (lf 67626206978123) (lf 9150485886046581620800) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 630578721601978376) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 1080971124630487086) (lf 14093615186) (lf 6107389979)) (node (lf 127007486189767) (lf 12080283692) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990851) (lf 1008923970718318676) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 1062924286098735112) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3162451) (lf 8707745989688981749780) (lf 1335435)) (node (lf 10847144912193109418018) (lf 927853686511222860) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 61028197556295) (lf 8265060175009817395246) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 1564708) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 3359103) (lf 1098993765584617508) (lf 13624500363)) (node (lf 11289920815357227327522) (lf 837768496401563664) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441748167) (lf 837769591886659638) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 1062960575552520266) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 1080953531236483100) (lf 129754318340146) (lf 12013723795)) (node (lf 1482909) (lf 7379535384781250838556) (lf 1482909) (lf 1482909)) (node (lf 51133398294557) (lf 1080969471202066496) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 9127100424) (lf 1958111) (lf 1958111))) (node (node (lf 85837127537679366701088780) (lf 123158390014048) (lf 9002984000946279481426) (lf 85837127537679366701088780)) (node (lf 57730333745223) (lf 918839882200645676) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 860264503768612872) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 945832893064970252) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 7969939277134040809492) (lf 9463472261)) (node (lf 58827831894059) (lf 1008919577168183374) (lf 58827831894059) (lf 58827831894059)) (node (lf 47834460741651) (lf 864793395116638266) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657395039200706664) (lf 11409285162) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 112710479126669) (lf 819744752043212816) (lf 7969876236634862157862) (lf 112710479126669)) (node (lf 8929061901273685835922) (lf 8265006115321614434320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348821) (lf 9150503894947532996662) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315284696) (lf 852063) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 98966516703364) (lf 109962102112300) (lf 945863680062013508) (lf 98966516703364)) (node (lf 565315) (lf 9150485866255372320796) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 963880277192114248) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 7305793433487435923464) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 1080971125167358006) (lf 188431) (lf 188431)) (node (lf 972888033719779464) (lf 927853678659469356) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129454243913) (lf 972882532000006152) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457327) (lf 8707628891700623392780) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 891806189405683748) (lf 11208351879)) (node (lf 1351139264859291684) (lf 1080981571400237142) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1089988771729391762) (lf 1116998272784728128) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 97863514972210) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 981874338628845584) (lf 7305712387385840779306) (lf 9731956871)) (node (lf 135801968320663) (lf 8855419019271705673744) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 918836584202731578) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 129755190755420) (lf 16846315707) (lf 16846315707))) (node (node (lf 188425) (lf 837765199141748782) (lf 134153707094086) (lf 188425)) (node (lf 125907571875973) (lf 8265123215508996046876) (lf 125907571875973) (lf 125907571875973)) (node (lf 876647) (lf 1117004865827668044) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 909801898499457032) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627507527822) (lf 1080971125435793466) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410282221707) (lf 1008923970718318636) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846266603) (lf 14966423564) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 134149814779916) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 91269397528596) (lf 155659)) (node (lf 319523) (lf 918844286085726280) (lf 319523) (lf 319523)) (node (lf 12249124496039062568972) (lf 8264961095818015064110) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726093) (lf 972882532805312532) (lf 15906726093) (lf 15906726093))) (node (node (lf 5033287691) (lf 3539313) (lf 108858631045156) (lf 5033287691)) (node (lf 1974447) (lf 98965710536720) (lf 1974447) (lf 1974447)) (node (lf 51132995510293) (lf 119858847760468) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498612) (lf 13288333382) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10805715085) (lf 878307490923020316) (lf 1062942977796309034) (lf 10805715085)) (node (lf 16845856939) (lf 918833290499686428) (lf 16845856939) (lf 16845856939)) (node (lf 138003407855819) (lf 8043699256020504772672) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 7305577260705321746440) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 107214598996022) (lf 14496268376) (lf 14698127515)) (node (lf 127008023109831) (lf 131953475846188) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315726437) (lf 1080983764853276756) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 6272559594774731063308) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 7969885233938512265236) (lf 7158066364012550996100)) (node (lf 11745419399) (lf 981896879892283468) (lf 11745419399) (lf 11745419399)) (node (lf 12322920488879339913230) (lf 1008901980485746734) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 12818546724) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143965709) (lf 3506559) (lf 1098997064119549988) (lf 42333143965709)) (node (lf 100617462112403) (lf 927840488949137424) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441649815) (lf 7600923349557583544374) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440393833) (lf 14094426194) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161436819) (lf 95668450738220) (lf 7453376426261984362564) (lf 14161436819)) (node (lf 516155) (lf 7527136358968959959068) (lf 516155) (lf 516155)) (node (lf 53332555702301) (lf 8265123235300205346880) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034785) (lf 6272640657369000624136) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361557) (lf 878304194132918326) (lf 1098997064119582808) (lf 10537361557)) (node (lf 48933166948361) (lf 981890277923356716) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 747672311309844488) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 1062926485121433612) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3293533) (lf 972858889547218964) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 1117005970372755534) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63228026183699) (lf 981886985428484154) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 1062954526829281322) (lf 1990771) (lf 1990771))) (node (node (lf 918813498284261508) (lf 864780748316999696) (lf 111061815083046) (lf 918813498284261508)) (node (lf 16443154581) (lf 7600959357463881646096) (lf 16443154581) (lf 16443154581)) (node (lf 66526963769431) (lf 1080963973643927606) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477912) (lf 15838576735) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 450583) (lf 113260637044780) (lf 972885278631592004) (lf 450583)) (node (lf 1614019) (lf 8043699236229295472668) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695256) (lf 1117002666804412488) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3187075) (lf 882780299929878536) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 900822190994817082) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 1008918473160097836) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044900) (lf 1098983321566609416) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195187) (lf 7969876222341210996748) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 93464662720548) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 1008926176385433690) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972369477) (lf 981894682009878600) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 1004413780731969604) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 1080953530431176720) (lf 107763548586026) (lf 11745222791)) (node (lf 1107989974220062870) (lf 98966515843100) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509769) (lf 1008908577555513402) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846332141) (lf 1099008064269221996) (lf 16846332141) (lf 16846332141))) (node (node (lf 729109) (lf 900815593925050414) (lf 8707836089169320017990) (lf 729109)) (node (lf 8412634141899923931268) (lf 9150666010240467468316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 9150566957436944203852) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 9127559176) (lf 3195149) (lf 3195149))) (node (node (lf 4362346525) (lf 900827140743299136) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 1080987063388209196) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943787) (lf 105012756545548) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 8707836057283482812428) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 93468420816916) (lf 1204357)) (node (lf 1400995) (lf 109964249694280) (lf 1400995) (lf 1400995)) (node (lf 130305886822541) (lf 7527136368864564609070) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152652) (lf 81370840555540) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9597722763) (lf 3309941) (lf 1062960569982205988) (lf 9597722763)) (node (lf 1581201) (lf 918813493921415184) (lf 1581201) (lf 1581201)) (node (lf 48934106587207) (lf 1008923976355545174) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 108864469794886) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 927831143905607708) (lf 7969876243231931924530) (lf 3422724115)) (node (lf 12953542813) (lf 1008905283047260188) (lf 12953542813) (lf 12953542813)) (node (lf 999919527894007962) (lf 927847081992372288) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105535) (lf 7969660047360073564168) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 109964250480712) (lf 852060) (lf 14698111115)) (node (lf 7896134315035445444742) (lf 918834384642424876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852630117) (lf 1117024657037197396) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 666609716838957068) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 111060607123476) (lf 2483101701)) (node (lf 127005875364007) (lf 1080976071694614604) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 864791196093382710) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 765703202493775910) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 119859854393379) (lf 134148204068900) (lf 81000833945388945089052676)) (node (lf 102816619585683) (lf 1080962876280012816) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164759) (lf 7527172402059630149686) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077785) (lf 14496292952) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5704425477) (lf 12080144428) (lf 7748542345840383574084) (lf 5704425477)) (node (lf 1564859) (lf 8265006121918684200988) (lf 1564859) (lf 1564859)) (node (lf 12839366271999406604316) (lf 9150666030031676768320) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8657838145) (lf 7305676339897124077576) (lf 8657838145) (lf 8657838145))) (node (node (lf 10805813389) (lf 918841538581725238) (lf 10805813389) (lf 10805813389)) (node (lf 12101532535098123534344) (lf 918844280247222316) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 6912794663) (lf 882810539452432392) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 7969741114352389636108) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 81370840530964) (lf 2617319431)) (node (lf 1053944579064422562) (lf 123156241842260) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020455122562727954) (lf 900825490670551104) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 882803389875388466) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171471) (lf 918823943845543952) (lf 11140923430) (lf 1171471)) (node (lf 3691405335) (lf 918813494458548240) (lf 3691405335) (lf 3691405335)) (node (lf 8120901719) (lf 9150666024534118629430) (lf 8120901719) (lf 8120901719)) (node (lf 8255332411) (lf 16376389748) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 123156241842220) (lf 1062957271447568452) (lf 12282159251)) (node (lf 1613893) (lf 927827290783072284) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450662432) (lf 9150593976835685220424) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293443) (lf 108860778528776) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 927848738104918074) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 1008919572671741996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860028488) (lf 765688908842614796) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3359035) (lf 7969885229540465754124) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1140924421) (lf 3342697) (lf 972875381952888868) (lf 1140924421)) (node (lf 11745452199) (lf 1080987068958376032) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045651) (lf 112162266316876) (lf 64327672045651) (lf 64327672045651)) (node (lf 1675405039932162148) (lf 945863686705791044) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1187857) (lf 85764860043292) (lf 108863060230186) (lf 1187857)) (node (lf 991287) (lf 927827290380140572) (lf 991287) (lf 991287)) (node (lf 1117015867454570696) (lf 9150666026733141884986) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105589) (lf 6272523563778688778248) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 927848737299611694) (lf 13556744266) (lf 1269787)) (node (lf 47834058006599) (lf 918829986595848236) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 981897974504915022) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 7969939270536971042824) (lf 3375377) (lf 3375377))) (node (node (lf 794657) (lf 927848738507571264) (lf 794657) (lf 794657)) (node (lf 8634058124478159274122) (lf 864790096179101742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 105013292859412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 1098955282677727244) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 7748515297854340235284) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1080973872671359048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129756131049612) (lf 9150449847353957941294) (lf 129756131049612) (lf 129756131049612)) (node (lf 7584210991) (lf 122608700391460) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3473785) (lf 852004) (lf 11476787339)) (node (lf 131954281660560) (lf 1116971880478507024) (lf 131954281660560) (lf 131954281660560)) (node (lf 47834326425623) (lf 1117015864970772576) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 14966931530) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 115460666966066) (lf 10134659219)) (node (lf 1532061) (lf 7527091322972686172188) (lf 1532061) (lf 1532061)) (node (lf 53332555817045) (lf 9150512907644345892928) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056383) (lf 9002677715489687502856) (lf 2056383) (lf 2056383))) (node (node (lf 51129237069837) (lf 117660831875158) (lf 16375513192) (lf 51129237069837)) (node (lf 1646665) (lf 1116992771199516716) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 8855446081551400173658) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 801717702841630732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 9932865556) (lf 4630618117)) (node (lf 1400875) (lf 113262784577614) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 963870387895713846) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242088) (lf 801734198536060970) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112709673787531) (lf 783715955024183312) (lf 7305676356389798494246) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 7379535378184181071888) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 9150485880549023481910) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121032793) (lf 778332) (lf 8121032793) (lf 8121032793))) (node (node (lf 85771907383428) (lf 102265520603180) (lf 13154189380) (lf 85771907383428)) (node (lf 1441222253865320480) (lf 7600959364060951412764) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 778331) (lf 8265060189303468556360) (lf 778331) (lf 778331)) (node (lf 2105537) (lf 8707628889501600137224) (lf 2105537) (lf 2105537))) (node (node (lf 270359) (lf 963870386754863158) (lf 270359) (lf 270359)) (node (lf 119310502109321) (lf 981894675969933356) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 12818907144) (lf 16577781927) (lf 16577781927)) (node (lf 3391789) (lf 93467883945996) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 11140382756) (lf 9597689991)) (node (lf 24741897609229) (lf 136352529055828) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092909203) (lf 963875885453852736) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 11946156082) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239499) (lf 89619862028304) (lf 972868785957175334) (lf 3154239499)) (node (lf 65424633159703) (lf 981863889644453904) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865737) (lf 8265006138411358617658) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056427) (lf 1099000918718709842) (lf 2056427) (lf 2056427))) (node (node (lf 14429905047) (lf 136352529055788) (lf 118760544075846) (lf 14429905047)) (node (lf 97926681115941660810297348) (lf 1008892084881096732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909216) (lf 963882476215369804) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3482023) (lf 111059801817096) (lf 3482023) (lf 3482023))) (node (node (lf 1237135) (lf 981891933633462330) (lf 1237135) (lf 1237135)) (node (lf 120410416455883) (lf 119852807913516) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742763) (lf 891817738975625228) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 118756651761676) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490004103) (lf 3309933) (lf 945863679390810148) (lf 13490004103)) (node (lf 16040452263) (lf 702640709660016656) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158293) (lf 1080976072835465292) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675405039932047444) (lf 122608700588100) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 1224996691971784716) (lf 783715955829489692) (lf 115460130095146) (lf 1224996691971784716)) (node (lf 67623924949019) (lf 1080949679992438812) (lf 67623924949019) (lf 67623924949019)) (node (lf 1117015867454570696) (lf 7896107289032050409536) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1056891) (lf 7453115184498247565320) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 981880387217866798) (lf 945866979402203210) (lf 6107144219)) (node (lf 98531217785703672605851654) (lf 105565196386348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 8855419053356566134862) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 972852292477452296) (lf 3490065) (lf 3490065))) (node (node (lf 10805813393) (lf 981890282822516800) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 98967724130350) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 882786897200971796) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211591) (lf 891794094777729044) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p35359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe621cac35107290e5e1a8839687e70d4c1f943f586a60fd2234c35508d112ee2a484ba897b152425e47618c4e1d8228ec5470a3914662a385188a2f151c28b451b8a8e146a2adc5450ab515662a285588abb15142ae52d786a24b5a955c35525554a9e10b92a6a42b152490a52438432490a90fc339243d432602891e2a02704d464a4789913a1e223cbc79703954046808901321c6122486452e180860d7a41cc85f10714b7e03381e6a5bb09e404f82588b7f16fc36452db8c1a18442c552d9832e051a96bc06f0b820e7296ac2190dc61b7416340ef81de03ac017435f868e0d7a969c53d0e6e154a966c73709ba14b409a92c124ca4b32968d2d108e2122c243901ea5a34b4423f847b20414b4682384932289119e1aa8466a0234b44863849320214b46245848720194b3e29692b4a59b07bc0be81a8a59711fc8a341bf8e5e150496284451082210c45488a510aa20cc94781bf09454b2639784db0a5a4b04963c1f10f2721840d487ef0f254ad60fe92b4a58b061c36d84450a15155e29e855686e3012c1b852c38c4a188c2c552c18a7a07c42968552a57f09dc12b52bda052454c239914aa57741648aa847d23514ae638887190df9119e3378466a56f1524352838b0981119e0978466a56b14f439b855324960cfa959c3530bea162a958c04d24211eee3f087baa55f049423452ad8a92151427d52ab8a8e15242314f7f8b7e16ec39542a984260aa27bcc355024a119a7bbcf771ef211cc7bf4f77890a11e47bb52478e76491a954c35508cd47f643a876990a61da23e1d1fd0f8516d606d827485bb16d432b82dd0ada08ac3ae886ca54f17d4053825aa54b164c2e942498422022c12452a38c6218b42c552a18422022c127529f959a2cf40568bb6a2db45b48a783ab226545b61d883a522d94a762758d50a537135c26884d51aad4a661d8859306bd311694c8c3705f2311294cc2f305ee319a94bc7190e1e1b3a94ac3370cc219941895293807e3e162cc83608ff3214c3fc478790a61e1a7a7cf791f0a11ec7a75291a522124423c8f7ca5233de423f8f84a51f136c2a9443d8a8a03a421e528d8e961572945c61f0666036c13952898a7a1ccc2aa52878b36177c108808b04460934942c7b50f3d4a0e92f87390e554a061a8854b0a920e722afc74b0abd49fe14480a101e60fca93ec09504991f3645087cc8abf1514103855ea4f703a408952798d02162a235c12f08d549de3b287f2a4eb00e41ae52738422084c87442bb805e474415d82eca37346e489d5271813a0fc2937c54923a600bc0c481e6a4db1f8c935c8a90f8549a60e981e50225499e29e8555034e499642b878d914a1e32931c64524c347f440d525f8dbe1b742c540d58bda18d2068c0d1002a035292ec09d07e5496e92c914124a644d292cd25907fe0ff47f25259a2f6102c7ed5257838a03fa92ac17f0a19494e20283fd1f99481e2a580f3240d494604e83f4a49f493c8a084091fc9493e203840d1f9949367f09199081644f2925c7eb10bb217c42e52498db6061c18152478c461caa922c05106dd490e337812f0585490632f858b0d361a3a918c56d2462182291fc493022e04e291ec595044148ee2db805d070148e603d87a10ecb228c3b246d1824604f602681b902791b3636887110d9948de39d86fca46b21f43d152338e9e1fc2918c8791142218a917c4910cf9088e106803d04ca088a916c5dd0c0948ae023810d019d48a60ce8138a44f177c1318604a44b1fd443ec89b10f9488e0db810b01951d663fc875924431e9c10f47558eaa225433e521f8d52057c176480d901a22843f8521d901a22843cf521b8b3a010c2498360a43311fc08c8138a42f167c11152158d52057c25f47858f4a220c3c25213809e0dba0a3c6e10a3105060a380170281484604d80caa41715142af460b86a6482a303c60b0ac6181a907d1f7027948362ee84010c11482e2fa80a707e5480e2b385d0800f001c0029202a413026c13b8258a3ef048408f81e68f5716cc8fd85d323ee1eaa903c633087948162a5863308810db61a7836ca387086416691c2a407195415447b38a9610f23aec75d0f6548063d8880590a620128ffc70d0c8a229c8fec8a911091ff6450880c86e70d3c1b9474f8e9e1ff28fdc007000216cc11451f98ffa47de450886ea3eb105c85051e3869e478a3dac8a10f6947ce3ff880ea3d3177c8f4482b8eaa20aa8f8c009000247be2d8837e90e3174c3a8c75110e147b62e985690ce91ffe3a887fea3d70d3c1b847ad8f5a228c3e751e990f218228f3c80d114221e28f2c8a30f59478e2d38372a3c300dc0198fa4a3bf048c0a248158eb220528eec7c111161e3a8edc8a10f5547662d985d2a3af04940a251d590b61df6445877ca3a705640ae802ea3a3056c0ab802ea39f1b840c78518a39b036c08047618a8e0f7c21e433f865a0cfa3afc61f0e6614fc06d81fb0aaa215442d87610ebe21043be88890a1a03fc2028642a39701f4040802ea39302b407d51c7842a0a0c12a51c5880e3dba8e1c1230cca0b0a6b5cd7309a235aa8e0c215004615f411c4f5987460ec41d68f58843f083410f51bf80ce01ac0f351b7809e46da8dec46f090241228ddd1bb237a00cc01b8f8ca37b46ec785803d1de146ee01a803b00823bca8dcc40b080e3faa8dbc41306e5) (ReplayFast.packedGroup 6 0xa6c1478b9118ce2ae460380ad0e6e4d3295fc733163607c49838c81257e2ae414682970652301c63386e30c3e4c6c98587eb0a46202c64d93490332322c28d80e326d70f3421652bf96361ccc9838c8103e24dac2918c9b0dc24dbc6338b91015a4afa9b7cb1b05160c645c88c0718aa4db6056935aa6d72c6c9888b90a6d3013c1b6534b8e6a4d2a9b3c73d264d4d963c4877aa57f0ca498a9349257d4d8e11093618f521fea9afc07909ce040c9aed1d50aad4d6e06d824101fe4a2c9acd26b0eed4d5e36d83cf0a194d568e882eea6a7038c21753518dda1472988c1f1015a4b8c988885b038a1df407f53098c3a4c229a7c0dd085e0eac322534d81b64c5619f931501fd0af63738191057a0c4a9a5d31b111e190a9a4c3df268f066428d47978f1a1e5a9a2c0ab04ca097c20f92a7220d4d0e1328fbea683061c36d83049f833f04132910ca67f061c286533d856e0ba299dc25906254ce62d2836aa66f08042ae5335831e146a999c61d08594cc62e0839aa65f0764089532d87be146a995c59b04ca088c994d2350c114c9e102855ca62307c4988532587c602a2991c3df240d4c860fd80dd0c3a190c446885d0efe202c2ab8101085e1314039837507854c7e1ef931d83321bb428d4647870a10ea320c6470e06190298dc1ef26314c1e0f8852f0aaa4c2c42b8c670f1a4c1a98cc735067d4c5e1208272a62b1dfc3f553138e6e0cfa988d2e3261f49940d5530d90ba1f22985c737067e492c2aa530981ba10b2983c3191722315405a930582fa06aa981c09d01a54c060d592650aa94bfe370851aa5fb18741bb842ea5f71bfc19f488f8fda223a64ac531192909ae05a85ff04d54be69798556a5ef136464a43b786ee0eda97ac55525e721744465279a4f20402978c81b0eed4bbe3108274a5db49e4322478f8efa1e3a975c3ff20f94ba697192c5a3aa040295fc0dd19151eee3dd879ca57b137464a529990d22152949c75b10a94a3e04f80a70f654a3602f806103cd4a1e3ab879aa4ff072c435527d81fe190c93cc781111d49d6313843ea4cf189c326525581ba0402926c12f0cde0b1215dc3390575491e2d19278a3db16448f6475f8a421d7a0dfc693037d0b7610782dca47f07c4933523d86a649fa917d2d12579488e397928ea42f165c9175209a49e49328e4c1ed239147be29f92c49f0b102c94948b180724a62457c6df248d22b610a92be8b6b0ccc2da48ab8a8a4a32454c3471f092296132928691470d1c93a48a18bc649f244ec53f24a9226e1a491ee912b010490b488b841a48f242fc0472445214e021923e9047085c90442a584260a9210dc20d043509ce199827284970844125424f8422093a126c21104990f761a583dc8fdf07e48e645558a7a15521bdc34906f50e061a483808457083c1154227841e089a114c20f045109d6199827484df0ccc13743d986960f62138c33304e108861068220843b083410e42ab84260aaa153c213054d0d761a3835c86b70d1c1ad4361868e0d8222ac34d08a90df61a4837c86ff0d241bf438386920e0a228c34d08a111661a6845888a70d34229450d8a7e1432216c54308591e563f787948fdb1fbc3f647cb8fde1f2a3c0c7ef0f01072e42f81ca8f23217c3c8481990be2062405c85f10451dfe42f877e8fc3217c40540118fc200423d4c7e10f511dd63f087748ed71f843b547d38fc21f4a3abc8530ead213e429884e8ee7214c3b9482d90a620b2444c88b1111208644588208f8f222c3e347c191161f0241ac89d1069202644e88089087229442147d9914a1f623dfc8a50f7d21a645488688eb722a43ad484191522102418c8a91061206e454881a8faf22a43eb488391062252426c883109920fe441883e8fab220c3ea484b9136212a408c89b10211dc644d8770907b228c41e48639142218a3a6c8a10e99209e45088268e1b22b438648a791621c32436c8ab0e1921ae457870c90d3229c386456d90d215b2433c8670ad92196432856c90c7218c2b6479d90da15b23cdc86b0ad9072e3cd81ca8f331e640e547958f3a072a3adc795039500463ad80108eaf1d5c00847538ea600423a6c74d00214b9e21183f4a5cb01441b94301865e0c02181c32f06050c1619783048a1714fc28544a38a82128a250c541094112962a084a48857150c215442f8a8610ba1ebc34b07ad0f6e1a583da87ab0d2c1ea4457869a115a2a9c53d0aa5153e29e854e8aa314f42a851bd891246f296ec21725b94b662a392d8a5a707f49694371869e0dc20a3c547028d4ace10b92b2a55f0d5495752e383f64a22938c35324e111ae337846aa4a30d4c928521b868e486a111c59b044549261979248a4bb0d4c92e523b869248ea922c34f2489484e1a7921285130cec14444418a96110212ac21704a9096610b825884af085c12b51b786a646da1b7c34f06dd14562a3851486d70d3c1b543f786a60fda1f8c35307e10fbe1a983ee8877152c21d44398a9610e221fc54b087d0bae19c82ea85df0ce417742f186720bc2231c35508c50c4e19b83128473085411c425b842e096a8e3c09f238d0afe10c82be85870864161446586aa11921cdc3510735130e2a484c28983152426044bf8a9212fa174c33905d10bb619c82ec858f086416342c184320b02162c2190589097610b825c873b0d441ce439986a2)) (q (ReplayFast.packedGroup 6 0x396c21f83f2a88320b43d34e5b866e0ce416394b31c060d2c0468e071b7e3a341cf8e2700b20cdc19c82c7041a396c3a7874d0702046408b8e8b892a4aa47304e5b8ec61e7c03d80b12881380e7018e8b1c8636ec7118e5b0692084412f808b00b2045ca589440a96737bc6e88ddf1bb237846d38dd31baa0d24109811700b2025444594b18eae1e9aa57c339067652b62e0806f047152ae2bc801d047152a62f49250a94f0eec1b854a58b36087c91a920ca947021c00e80cca9431ea4110549f8c0a22049d4c7a9043906a69d481a8a93b1ab4280549b811a52663d387730175525e2d8837aa92b129ca49c0650735524604a85e307b5523e35b848b0cf552363d288830ced522e19c833b066a302617b8c08a913105c1b95487864e2bcaa42c3370672520e097866f058d5206025836ea8ff013c1b9547d90fa1822301c87d0c0551ae10d946b017151ee20b836e996b34dc17b8cb4a8f3187c13887cb114d51de195833b066a059c0b8947905ee307ca3b8acaa8f30cac19c833b066a302455d947781b64a2c3e38798a8eb0cdc19d9468973f2ed41798b9ea8e70cdc19d8c54a8e3195408b82f305521f3444882f90cf551be33282c0a8db022c05d546b8ee21e8aa34c09b04a9519e1d585b128cb01641c054638b4e0dc23c2c78504415186a2a823ca8bf0e8c2d892a4a8bb1934a2dc33b066a0a7aa2cc4a71ef1515e0928142a8ab169ca29c3bf06e1514661c82f318ad513e33d944d91061e92a25c6550cf54abe33192aea893187c321542989ae50a2a23c735288b07e498a5015808a010480a544388be130a9bac66d26e95106020821a8d831a4c26986c0a6ef038c9bb53e783f603749f38556a87f0eb4952543d83321bb428c543b81ca039c01754398e8650caa1bc73d0ab922ae10388aaa86b14841e79176a86708049055431840a482aa17c737285550b60fd93a6a85707ec2ab542982a21a4c25154278f521e72a12c5a106bd508ea09802ea843474401782af05d9507e30e8642a83b07c40bf8523261f4c3c2a9529d89ae138c6c3529ba5364a746ce541b97e213ac5e0541789ce505aa0cc15f0985505e26884e91aa550562748d6aa82704b409481e6a823139c26e8d4ea81f063c1f2851aa81b08b414453c184b218ac9e0531383fa1f8c989540b8c6603cc21f532581da4c929a0c241268150260da91f6a80f01440a15405860a5006a00833ea80707f412086db030e4c4c18294018fb21f929ffc09b0f814f1e9e3835c8f8317ac12c47bd8c3e090413487bd0f8249ac3f4827303824c629fed26d04e54fee0fe9312a7f3090413487bd0f8249ac3f482730e060cfa9fbc6db27a94e2e434938aa7eb475407f53a38e6607ec9d153f3a72203fa9f8c04701954a4e29e84d102a24a4c2ab53eda7da064c15f53ef80ae08aa9f6d243058219b428c53eb8092021a9f4c15705d14f9e21693e59042216a9f1c88d0c854f8609182bea7bf057c26053dd86aa0d4c28b4d9b89a2366a9eac24125164f5418243e787ce065c28d53958c3a1ddc3bf881b111a4e529ebc3df27ad4f6e056927ca7b34bc408053d78e1e1c4c28d81d90f654f563ec87c4a7a7013406553d185420bb29e7c1d90a354f363a88864902b10bc21685b1102a0f6a9e5c0b90eea1fea9e4c24f00ae1d5c3dc475390221d4a9e3c5d3278b1d443f953c380960db29e0c5f50f654efe2de839aa65b1b8499653bd871210ea9ddc5eb051a09629dcc04902854ede2b885810d1d4ed641a88589903320421653b38dbe096a9d8c135034d4ebe8ea8c74a75b210c42b53ab867e06ac9d4c7910fd54e9e06e80fea74b4d841af53a38c3a037493e53a1906221542ab539f8cd21aaa0c4c1890316472a9cec0c324dd4e6e3e18642a73306240c5802ea72f17fc3215395885e0e9c32253938cc63de29c8c77d0f314e3e11282eea71b210c40e538b910a190a9c4c421270f169c34752f78c3e036c412881b0f021f2c44292f6a70b187c06d885510b649ac3be888925ef4a2c97b80fe8ebf061c36d875ea70718249c0c77511014dfe3bb861d079e4df640d842ca6f71a843955379879e4dde310842ca6eb19a439553718c4209ca97bc2630c8532862e98c9f8ea21e8264dc7eb10ba155a40ac8150f35322e06d861f24f9320697880fe98eb036c07f4c678e8e157262ac5eb04ad2c6e2d391ea9573328414d8ca116362ae4603c747266d2e460fc80b126292ae655c8c9f26e2319c39b81fb26261fac42e8557098a202c3bf8ca10e762e446038c8b01ba4c5408080b100e64bdc6408c750c260f2432683750c3210ba603cb91194207ec9b88c6726261f8c3eb873718aa3204058934d051e301a62acb1b17220c7c62a8ca1257e326c14786db030e301c9b9c24106094dc614c8ca19636328497cc73d266d4af603c81008edf1d443b74ca19636328464f83250e66319c0fe93190fd6217495e8556a57f1b840c7932ca02707f49854c95a5f2190a58dd01319420a6c55c828f180e036c58d829918ce07bc5c880ad257e327c9a680ff0e061ddc93585b5044a4dc464080d1192a3f829b8c73d0c2615740e78c4505de4dbe390864ca0274afc64f901326ce2ae29a4c61f2695404e58d81ed26de319c98d87eb0f221cd45c880ad262a071480981a4a60f1d4443d52bf963607c495f8ca10532) (ReplayFast.packedGroup 6 0x47c66d691f11bc6097c72251f19c4e36e471c8dad0ce6105c76682611c89470635f85d29b97389c76285950ce60fe471c94af0f4e1fe46e5835c9b7338e411d8e991ce238e47138ec50b2a19cc1fc94af1b720d743fd87a91d32389c4458ec49d333a6471c4eed9c4e01147388e27007a19cc20b8de29d3308ec74bce27006e36fa726ce27006e19cc1fc8e4d06b93a06394871728b937866ea8e1b1bc139ae2d885d09c9f02ec9c0920c8f731ee43b9946c9c9b38e4a5783b1074a3a5a71ac66325512a461798a909c6708849b0835c9c4706e40694e1d99560bdc6834dcd82320cdc19c9485058e199476e4dbb85ee0be45c94db987460ec46dc4dad866e0ce419d8cc384ae52ac12a4673998619cc6d685950b2638726d6ce810b4238ca339c6731d8921d634486c88ce738e466188751b7636b46e68347008a08843d387a10ff21d4433988b1091a388a717c821106d388ea578e230b623a4a711c3b10d724a92339cdbb10ea011411087a10ea20ce419d8e6b0ce6018c11c856f0af238bc31b86168ce719cca578db9274a39a26e6ce391986388c6e682209c4738e4a578cc31cda16c43d087511c4638be35c85ce9c471e843a88e39295e330c73685b106720cec31b86b90ba60eac6db80631bee08e26d6ce39198652bc7268e39198621d49b18dad10ee1ea4110804500823a1c1678dfc9b5b36b471c8cc31dda36ea710c11d0e99373601b8dcc9b5b38e4661887526c652bc02282210f4e1fe41af8dad1d3238841678e009c43123c7494dad8b6236b42e84df78ade15e430b4dad9c72330c6dd88751cd216c402282210f4e1da43cf874f0bf236b411d8dbe9ba70cdc19c8123058d36b6396805900f60dfc30e87c305f2522a3e1d4490f8616d243acdbb1c3a38cc43a94af1c421bec71a86b928bd21d6a578e211c660e8c43788750e9e1fe4a0a8df71c5e36b471a848d06be0d6c01f91f107f6374c2128e231c5b17a492e4dada95e388419c833b238208542d18dad06be0d7423a83fb081238b47118dd30cc604942f4809d009a162c01780551c9d36b601c8daca82b010c1af848f1c5d4d8e9b19414a9771c5c39286c89cd301147348220a82b1c5c19c8725066a1b2462253a58d72373a9b1c6fb1b753bb637d8e869dd7004c00f81429d4b327c2e74e698f421d44a2f4e65a74a0882640cc810441396619b83391d0e51bc72a4e4d9c9a39b41d58dcc9c9b52bc6e5c3a3076239626ddcdbb1d0238cc775823b1b9652bc74b83a5008a393475283fd26c6228a726ce1b1c9a0984a578e97074a011410f87a70ff2228c2038ee49c9f15e42d5925d084a0dfa71ec08b017136ee71e8e4f1b76373611d8db69b7736ec11d8dcc9b773994734823b1b753a9e3a885d09cd3386c02294af047636e46d883a304c2087c3d387f906ba101c6e44e65879a39a47324e8b8f52087a735d4af06720cec2d585b10472018c6dc4e698e3e0cdc39483390676394c2bc85f70472007412a4e6587fa0114a57821f0f4e1fe41ae83a31cb308ec6dc4e53866e0cec1308257047636c2727ce3d1b5b08ec6d64e3d9c7a390ea578e8c9c7b38f47134c8180720eac3d387f91146102c1fe8c809c7b39c472183ab1c7a228a721c0370b620eac02c833b066a1fec3f9876b0ea201ec2e880f70c6e0a7a71ec0371d9a102c1fe888b190316c41d580590f3e1e9c3d0874f0ed21d4444d807b0ba207cc06e86391901386e19b833b1b6717d4053825c8caf16c402c82130bbe098410f879f0f421d3c431875111360e0432e865b0cae17442e9861d28521cb441c886a998738e4a57833706720cec661856f0b1a15c42b985a70b4a08e402a801d003e018c12e82c71b6650541cf8e1b1d323bb47358e351dde394c1a485b1042600dc2ef8261043e1e7c3a788630702197424a92a91db9386e1cf833706720b1c19d825d1c86396470d8e651c7a39a41a485b1041a00dc2ef8261043e1e7c3a788630702194c7454e439d1a3b141a4865504260e7c19b833b04ba16c4a5d874f10c63a9c44d8e4f084a17741f98e42a9771e7c71394b3806e222a753c5b106923a9aa0ace3919860cec19c856f0472004c1b653cda89a485a753c74f10c6226c2f185df084a0fcc7534db39b9e37346dc8dcb1b5a36c46d985df069216c410682610caa218c3cf821ca4e74f342e94e5b993e17426e3c5df10c5330e71c8e5b1986371c39294af03c21314260833906760dcc009801700a2012c11c8da91b7215ec9548dc5092e11cc6af4d6b9ad650546b44dc7998638e46e3836b077e36fa6e3c23b1b8d34366868cc69c07005c1b94d6b892a135c6b54cc39c7252bc39481e506720cec21f8cc306e6004c00a82390af20fca661ce39295e330c24a8073066e0ce419d83730026005400b803100a2013c11c85790af616ac12e82c7255252cc701808d06963a3402c8e0724e63b147578e271c8a397408c80110b2a178c32e879ca9733af40d18e069987396c71c94af03c21c7c39481e503b60ce4392833b06e6004c00a8017047210fc2bc857b07e6330c261851b08d1343617982f71a29330e19c83351a1a0bcc6614e5b9cb638e2650c5951942222aa5bc7550f4952d62cf8220a963150c07181ca9cb752bc19b872903ca0ce419d837306d6004c00a801700620144025804f047215e42bd85ab04ba))) (q (q (ReplayFast.packedGroup 6 0xdfa6fdc5df04c64a826fcc5b327dd37d62d883ab0ba537ae0b58f7491370eac44d437b8ae215bc00a801320820dec8cf858d0ca637ac8d890ab1fda083413294b7112937ae2b8858d0ade00c46f590b51f0e3fe46fc8653023200c400a801308aa115c24a850307360fd48b8918100b202346fa4deb8b1a37ac7f14df9a94220ba6fac20d0ca604641a6874d002222444178de89bd7427c3298119041a099444a879f0f4a209c4418de988aa19ec24a8a158d5a13f21bec5df043e4a14950437b86f60e6c24a8a1506fa05b47c34a1582da3c1a1bec11902da3e241be8f2a86f70dec0b68f5c86f7046424b837b07523e1c7c48f2b1e0e0df6329820d04ca1154a20889486f7125c2628443142a34ec6a3816d1f0e3e247958f07080a09941bd87a711290dee24b84bb097a1c840ef837b07e640e40b68f6686f720b4402842508820df41bd83f5001a15a428184589bbf102c1ae4ddb8d5250626ecc01d07e536de1ca839d00ca0f2a6d4c03d006e3bea6d3d1e50f41329e39b8554990316843b0c045044107967138c81194e39546ed8dfd0082045c6d38e7b1b52375474381e50f3e08842cd86fb1d05079617f81e506760cd48ed87cd055215a4327865d045639dc02a805700ba36dc7368047021a0ef4253829f08c64aa41cb87611c9937562cf865504420aa46e8c7cd0f3d37266e4879f044215942b082a90f5a089a6e4d1db0f9a37d26d4cc811caa0b5417f4da782de37f2653ce2719020bfc02285a11b5237646e88117194e375416a82210f3e476c3e682a90ad2193c32e822b1bd2015402b805d1b4e377c6e4816f1bd5372619b833b077a129c1cd92a90af2009412e4ca7994e123c6f64da99cba36a46fd848f1cc536a672e8df91b5237242478e149b9339746fc8ee51b53372470882ff0b66168402281e506720cec19a848d08ea120470c8e0d1c1e198c16a82210f3e476c3e68227045636c4006805500ba36a41528e01021a09041de84a7072e0a7c5ca84630ec20d645cb4dc98b420114247848904421e7c8ed8ee105fe16cc6d882d51b9208ac023805500ba3a4c08683bd010d392e0f793aa9bf351d46fc848f1c953976a3a8e45194e3972769c6550cf9329e17f82d5066e0ce419d8ca7181a09045cc47858f0a04e2755c11d1d553af62d08045043d3aae32e84568fa71f4c3ce4e9b880e22a272cc125027d38e628284568ebb1d743fd4df5844e373e2b482a8990332047134dc5912219da640c2a1190216842cf8e5905963a1a640d485066e0ce46408e1b1ce201146e78dc51bd2374423e8e391bea19941638017003e08843d387f906be05ac1cf80871b4d38e67388e1b1902373c6e28dd1290a37a40228e389b8b371470a4e99802e393601280ce9b9b177c3024dc5a90a371423e8eae9b8b0114a428dcd04421e9c3c387f924360d7c1fc839f1c9a067490c816b1b8a3a5e02380871ca700740674dcd808a373411087a70f0e1fe409c8361033a39361fc80d09c83011ca514def802e00940664dcf9c36381c73880451902521411087a5110605ac6f78e411b9e11f40868dc49b9f011411087a702d61fe43c38dcf06c1373608a8dcc9b9f0fe4022810d290a0cdc19c8dc51b9e04643328139058e0674721c017004a034a720d485092604346e286530cf60ce419a8cb185ee0be46584e398442194c23f94b69c370cdc19c82c927c13786a5088989ba70bfc112823c9b975214757847b1da53206a4283391ce2011464091c31ba6193c44587a511063abc769847b1b731ae433d4c819902381a6d8c2ff1b5b0894039823c990339c4022948511161e944418c8109263abc6d2c6530cf932066f18c8128ea3912640c0451116521475787a70ff21e1c1a382ff0b660cdc19c811908fa04e41b088b1033a0fe464082c7002e0094066810d1b7d32063278665068e0bfc107879f0f4e209c43187f908ae177c2f183610a063bbc75583f929511da620a94a88d7b0cec19a810d053d19ce3d4888a8caf099410f432b8a0a0f6a17fce271c7247c419582ff1c4e3b142ca867307f238e4a5783390676195c7468ecd1cba08743d387730ff23bb435e8dbf00c608e42bd8dd30ed239c41d1835c8ed30fe420b8de3297251b235ec32b1d9a389c76285951c7208743cf874f1dda1e843a887a70ff21da43da94af1d1a16c432b820d0ce60eac02c8e4d0ba2174c1bf807b1ce21cb430e84110f86228474d46578cae38e2195ce271c720ce419d86bd00e6018c11c85791ca60caa35ec6bd079a389c640832b04ca09846f0432b8d7a386c71c94af1d1a39142ef832a99033a5c70d8e271d8a16543398e39295e104c6d282611ce239046408db09b4b3a5c7138ec50b2a087c6e58e708d7b38e4a5786bd1d19328e91a86048d7b389c71c8e9b0bba0cac13086579b5a3912195ce3905fe397476285b10692389c2ca820d043a1e7c431864f1ba6381c11d816b1b7d0bfe7138ec50b2a19cc74c8db924ba0bfc209821f0f4621f41958e9b241a3af2195cdb90ce60bfc20b8ecc85ff4e0492e8e991c4e3b142ca8e39066e0cac19c8335047649a410f879f0f421d3c3a88e43069216c46d28dbf0756016432b85d30ba20e0417c82f70d5a1a4c35e948b28ee328c17f94789c87390c71c53819d9a19cc71c833b066a08ec93493638c260a7a92ece271c72) (ReplayFast.packedGroup 6 0xd1e1a38f8491630d1c45848a18422228244ac20d112953de0749274a39f151c8e754f5808a0d72a79c5b10b66432a981c04f08264c0a72ec47f1cb90e362c4858723a600bc1c684c0a9e301242d383bb23d553be2c98760a7bf1aa49ef54ed831e146222dc6e508b553ae0368396a9d3075c0e781ba88b7063c22d8518a9cf17b41fb54e58b720e62a71c06903cd538611982eea9bf050c0dd54dd83fe039c0f34f479e8e5374a6a83ab227d5376a698f489e8f5374a698f46a9bb535489854db8746422aa6cd1670746467aa6bc1170f0908a62d98228a9ab0ec41d29162a9a73dc41d18f56a9a34dd416254cf8a9603a40f354cd842a0d442e0925ea997148c2a94a79909620a2534ca6909a229e2a64cb0b026a3172a63c4450a4e41226cec4dd099636729a7c61d01ba1fac3f4877f101622249a78100a98b18ac2c553d787be4f5c2ae81cd03a2146c38d87b2a987036c9fa92e2a75707c439b93aaa983037430e842ea97f026c12d54bd8e261c6c37e54b983fe031c93d54b78c3a4ab2a54c17f295152ae26391ef275a1542a54c1f10355380e23285731c0539760208e5ca947195415453a18e5e07dc9d09428a5c30e8c970547b826651eaa50c5a728fd38e608c8e38a563351c2688d4a8f0b01043c24dc383724ac21bccdc302d6382c1bc8de7291f0b3c7504dc3a8aa370aa3dc3791bcd3a1e2828e8706554a161068895250a2282a1fc41128293b5e2488ed6a78b37f440287a6a72306e49e9532f80820882979c39f23d5488623f867a9dd3327c1104ee38fea3b6e43e86009ccb01141d68e649db301147324ec981360962754c5eb10453a860dc81408ed71dac4034e958b4a013ca3d4e91809e47aa712ce2506b5371e108858f1b8d3a2e16a82269ca3009400a813e86f30de47154e25a78a4a925e6c3ad287e4f141ae46578ca619ea1bccbcd1da239441bc8bcd288238947648657081a3b0232bc5df0b2a182401e85950cad394672883788caf22043d486569ca351047244e2584ca097c7284bcd86f251045e6825f1c912f361bc91f108220fe401e8ec90b2a38943fd8bcc9c4b00f47128ec89cff1a544344e638b661742718c5eb04b52f3673a835d07620e8c1d68e911b862f3475c4e258b2a3a2a70fd3910201113e3a6844f10c50de61bc8e0a9b23387c6c84a299452387e6ca852316c511265aa85231ae50de69508eb306f23b042248d5b88ee3b5a224c3791d823a7c28284490e2a1c8c2a386c91b21112676083791d3e4a8491085450a92151c6ad8ee31dbe11b42244d5b9d921adc76c847729412f362a4854b265d1d9e06e81fb03434d7408040f9834203e43b380b690e321c44494a298a8e3642225c5090a0e49fa224c5051b1a133c6c243798156382ca478e251c3e39fc20d83ff007e3b242c992691db602341a585490a8e152c5e68d5f1ac2356c51483610892112c1e887f10e9a218c02a83791d292f3671883ff24d23b6c2a48547179a11145e54e319c62099437d8ee89c3f3894934871d1d42387c7318eb29d4715142a385270a5a35b2731c4751cc5387e20192690a8e39e428286fb1d0a2f341328e1e9d4302ac20d4e6fa5e6190a712ce250df63aa2712d2691d423a8c7378475081202ac2fc8e2508422f22a50c5050a8a151c6c685491b0a134475c548f8156432437d841ea91700f410f52818a0a3aaa74ac5ab25023a52a44c66502460b341624e2584ca38923b3c76700f551e6a3c8d8a86ff01742db837e9cbb194c72e4d7b89d235eaa42c04f0b4a5222a3cc4d11b294a76274929c80b7016c3a65477882e4322a3ac5a525c951761ff8360a883151c2a59433814e17d41fb449f8cca0b1224ec49f093a10a4213927ea833007406554158a8e152c1f883ef002a15c41b953fd860e0ca29f0c40906c14e960918142a7030bb417782b126e308d42c5531583f6037498a533181c64dc2997c3bd22e14ca60f892ab0aa91dc6071862127f91d9e3b88766a55b1ccc97192aba5e61912950c5490a8e4972934c6632555497609284648eab1d543fb446b86aa11aa910c6ad255947c62a3854b230317a41f7517180ca0e5a7c4c73d28653c7e03793309e0f1d043674effa78a174277ed41325513bbe0e6932e9ddb1644a474ee580ba08a2195c08d08060caa770c26511293a4e12f8f3e9d0f15ac22b4e778bd639da741c773244139ee41687d09cc7110c7314e77860e096a736c6e10a29398e28a85050806358272ed2191cab1e1c44b867c9c9b17ac30b4e198b2a087a70ac5e907e538362748d6286f717d41fa4367809e012c02885a70b4a0da41b3837b1c1a11fc7ba816b1c19384604684050171383e280889b0e821caa706d04508ee40fa44dc5010d3a13e2417c27704b11156994821e86f700c400a801306f61154417889b1f2538062d980570451226e82185710b1a15bc801904504ca087c3d1887d0f3e08341a68653113640dc2ee840510c618142e38d3a9bd70c7c162489b8ca6099410f879f104e1d3c1fa83f30a06109422b8451001a12541cd889b205520be2c68f1d1e163c7c778865304461e944418db888ab15c42c6856f006200540098deb02d63c9c3298119069a08347008f09105e115422b84950a060e6c1fa8efd1dfe16c42ee87550ad920be339882e9c033dcc32994b7044537f62d883ab00b2)) (q (ReplayFast.packedGroup 6 0x365427584e31a95587e0e782eeac3b327c10e561b874639aab0cd005007a3e52b0ad1d10e521c9c39082f12c2a079ab0bc04500824082b0ac2190256472ab09c57f0b0a18d2adec3512b7958462d283c4ac1f16e41ce560d98be311c63091ef18b9582e33282c2ab7b0d4cade960981d210eaafdc72f0e6234caa0bc0371ba9335e01980351f2932d666b8cb49ec757ec7b64f4d9e523d8c7c18f4d0b36505ab03c06b2bb158167b6915f07564642b01cd0505f23562b00d4e12841351e27184d71a8d57fe26a84eb09c2362a6a4c5230a5a3522afecf6d22760ec48c855fb82d640f2afcc1f71a6557de2dc8394abd315bcaf455f5826a349aaf9c06f29c957c617c8d569a8b0be46a2541787fa1d6294dd4172535569625d95a4abdf07ac59b55ed8b2649daaf5c7310e6a3562af4c5710c6933ce0bf817d19e5579e2cc9276a8471ca4393872100e2130c1aa9422ab7b15f4ade55d98e521c6c39387132bb157962f683f2abc7026404b81e6abc3013c06555df80d20e620e3c69306ee071c25255dd8bde0962aedc0a303cd57667bf8238abaf06b4069558bab164c12aeac013003a034a15ec02d00560af49614d95a82236542708d56aba701340698025027d574627484e31a49573e10b821913fe425c4e555cd8c2652f2a65c14905e14a6629e929929955656aca855297eb0bdc5fa55cb8bde095a964c06102c136de1df8418903f04d496443b580f20ed2404cdb7078112864a489470b150ed61bb815109c24d4c40f8789101220d40ba83b508fa1282ae4c3770aae4f949a955c780420e62ae2c0db16f1570e2bd85810c6956de2a193570db656da5c5cb85079e2e2aae0c6130df9555eae0955717e15706271955717c156fe394871b0e4e1c4c39095bb05de50847bf95bd8b0618d2addc21504320baaadcc5ef1d9156de421886cab6b179430b54c58c5e5312ad9cf272b6305ac801504ba09611bc813502fa04240bc1d28f16ab5f1ca439391f7027d36ee1168dbaab5b257c6ed55ab809a04fa6ddc2b105d52e565d282f3172912ee1aa835109752e7e6dd8b9e92bf08641aa866f0b1525764ae895f0b1525664ab89590b1556a615882ec899356a426984c917c956a65ee84df17d5569e2738be0ab4b474c26055a38cc61a3aad0c0130471567e0c78468aaeb1304aba84baab3b027c12c559ba32244ec1d1915eab3334fc2758d72a71b4d5c9c69378ab2f04d4581559590ae02d43c69304ab270be45bf5591860e095aac7c72f0aad56360578af4ab1749942a85589855a487aac3d105076243baac2c15f05e105560aa84a2ab072c6409a8c92ab032bbc09a8b86a58f4b1c2aa476b80b2519c3b5807aaaff3f8c35c8fe6aafb3c047f183b11f9955ee38987210d9155e618c8323058955dea908ee499af0be41798cd68fc3536c84f463d83fe533a1dbc72d0b9a134c31e87e1076d55d60ac8468aae7408481783a320a1537e012818b29bd43de87b83a321dd5366a6c9142a9b7536c83e556b89d60544ab55571816a14bc982c1f1260955be28d851503264aa2ab6c52f1ae955ae1bb95698d261292ab3c7330aad55962928d2eaac71ccc2a7550f8b9a543a8b6d2d70789071e0e3842e9eb345b47ac55619e4e41f41d8909eaa1f1394a87555f8b623282aaec04506c1556e02c95151cd5556627384e91a0d543e399950f0aad555e26e84e917c955561c28634aaa704ac0f34b7385f22dcaaa8c03728860eac02c9238aa9f057c177554d89e21b3aaa5c01f010d1f863f0888ca1f30e9487c554989ce50aaaa3c2f317391d6602287588c07180c3d14ee58b6e3b92aa2c1cf2415550e1d49162aa4b04aca925541a82611a23acc75929e93a0e01e8e831c7954fe18382d0aa7b05f4964553b99f254e617c8d42997b34141798cbc954b2ae417b8aa4aa6f2ae417b8c42aa470264a9155358096021aa99c061098554a6a9495319b2e13746d1552f9a6a54b626e8d28a12f0664189507ba0f6425c84383fb216154ae02b9276aa5313a42718d929eb33e047ac8f4caa4f01b4257839aaa4b0c2416254198e5e07dc2748556a5c3004ca0c475d8eba4b82a91c1b1019554863d888052475547e04c81b101a5541e00a9506aa3b2f1417c8ba4aa371c4c390868b0d915466186825aaa2f0ddc2525515a3fa01ea94cc6db2531544e01280caa7434e845c45511845a0bba84ac7731c2141ee84a9083080241ea84ac3fd080e425293bc03900f649dc451550f90b6222431e550d850a18d2a85d07d08163e92a84c09b019d541e00e8086aa0b049c1615503808e033aa80c06507310aae32a811705553bfe77f835ca9ff04e400780baa9fb0a1412b4bcd8b262f32a4fc59b293d3bf69348efca52707dc949535f83e64d7aa6ac5ed25cd0aee2c382ba871b1a841c64db98b2236e2a55c51f295539962c98e648f87187c3e14e698b2639a29a6c1f9269906fe26781bea47b0cec91e54d3a9aa534aa65c1f1299536762718d9ca98707eca6154a98a4652a2a7dc10d27e14e8626793a0a8bb00fca2e4e3988f238e2970c59325c13b861068ee0a7c300fc9f054878646521aa58c333296150462749410a6f3038c9bc5357830e4d5aa7cc1f918e94c2e0fd930aa44714f491154f58b4253d2a70c15b29c1510e01b8e189d4714c47514da9808a36a27c2c6a12885) (q (ReplayFast.packedGroup 6 0x18fc30c8b3b2caa207c5d8463f9a6e34cca9e863e967757bc59b8b3915e6477464a4267995e09a40ec81df01ca039c0748109020e2cec1cf828d063a0a6c1db871b0e26099c37e4cdb8e6a17fcb26864284cf0b2c1334caf84d232b60e895ec994f0bdc6574b3b851a0a6caf495e5052e0edc30c94e51676329ca0896510a025812653c71b0a0236541b58f592be24ad428d925b1a922cf259dd4e5051a0a6cae195e50e361c4c39094310a3613f42618469002e56fcaf9426985360a3414b8269010a2cec1938ca70c3250442809606994f07d430c96410fd621746538d952ad92cee13481112bd92c7658e8b3a99370bdc6564b6385f22f4a592c2f9164909a614d828d052e186464d839f2c720c741938cdb0596099c40f8b371a2234942988268903f0c9c18e881e84cf18640fa96410fd61fa442e888904ce35c46b5852f0a562d8c57c4d6b8e6e155c6b5921f198f0be46634b638a5e14ac5b18b6109d232526b8cd71179e2bf42988be09ae335c4afc953185f235ca6b8cd7116d5099e809826705f22fc2133d6410fd222243f287bf0fc649ac30c95fb04ce54b6b2e8d7284cf0be4133953099b70edca5e481fa3ba336ca438bab176a207c5d051ddaba254b266dd5ef1836345469b8c958e66325260dd5ef2b2a1cbc64a8d0b165e336c40fc17d103d09a6af78cdf166e344460d8bb11a6634940be80b50bfe09049d891dd04d157ee17c963eabf317fcb1b552faba254baaf7c1f72bdd565669995f92bf65652b2ec4e31ac5596e26e8b4aacb33f7c8c991012136166c741563f8c3258fc3f187e50fd24ad493587bf11122fc46b98da304cf17fc13355f3abb208f2ae9d41308c9543e2ff87bc9aa7006401380d29937574c6a98d9519355046a08950e9937574c6a9829b052e1864af9965103ea590464d95f0acab02d42ff8fe4aca3543c6818cf9174a341439781f7192b17fc64a55f3aba6354c1db871b0e261bf434686850a020dac11e8f59042a5314af9564984824cc2b03c31d2b96581ab22d5670b9a4aaaafac5cd0c89329e17c8ca717e235cc2ff8da29aa708140894d479a8e353c2658d52998f0bcc66355d3abea0c9c28095d31b2a3d8ab03d50f2c0e59640fb965b2c8a33e42ff8ba4aa1f543c68a8d370bfe2ed2b22d6592cb617348c8564183ea58fc398833eac2b0be466a55f5821e57b6389855caa831ca43939540aab3412423d9022aa7b57d459c551b80b257b29a4c5951d051d662d087589a3b048c09f4cf3842a08f23c9c5bb0b1518fe59c8ce12a7a349a1dbc3272a3618549b3828d053656f431f82970bca17e430c87210f260c749b893812b76592412b81cf03be5914039823b01020214b0a934919ea0f8ca87929b076e07dc3978c95183a341469695c91a390ede6998d031a560edc68d4b1d85ee2c72655d6551a691e4ea8d9367051a0a6c31f82970bca1c6c67a8cab010a0c74b23841708223bbc28d95591a5234dc59d8d3519e6137409a852d03ee1ccc3c98552aab30a6c9b3863f052e5564ae8872f03ee33d42fc8619192a32d2aacd3670c7e0a5cb2a4cab99ea4d9c14d863f052e17e430c8cab2a1f34dc69a81f72ab2595a655ccf526ce0a6c31f82970bf21864b2a81f7196a543c655551b864e179414d86172a3618fc14682970bf2186418e82572c72581c04285f90bca185c12b86192c0e1694b2355959a262ecc59c96412b2a3382b03d6512cba2ed459d8d151a6a338c0fb9606acbb59640fb872f192a596e6898bb31672590467080b52b1559665d88d331836340c66f85cd04824412b28d4112ca1595e3998c94acab0bdc6594cab85ee32aab29cd9d2ba234a2b28d5591a695906689852f1671581e05a9606a82313a42758d028c7f0c9c31f5349a70258040eb80a8a49707f46c5c7370aae492c9fd463f8e421794146829b2b7a590430a9411010a592417c963919ea362c31f93489b17335467ac7130e4221d231fc4c5079255546ce84d11b15099e6198bf11b462db467a87350c7e09043de827104ce02ccb27c5b31941592e34486caa8231c8414d9349098a0be4b1c85f90e26186436794112c7d58f62738bc4a8231fa444494112c794d2617c963903ea0a3414d85f90e261c84b2586c9269258fc64dc73719354d2638987210d924d22b26c88f26312c8e1798b22ac9707d4344963f0fd62174ab693499866368c9a48b6cac934e04add96452c85591e1e283cb2aaa13eab22c0bf018a47429c0d5bb27014dc6add815f2a9e56a49b84e8384be3a0a854c25f2151590e0e781df022559062f2829b0c2e546cb1c85f90c3207d417c8ca72c7d55b639b8556994f1fa44448ca72c7a1cdc321956d16dd58fe0fa93fb2632368a653c7eb0fd221744448ca72c7b58dc6d14d719b2614c46b8563b89d2506ab1cc713264d58de39a864287870d441a783c2964b0bcc59256158102585266ac2f319a958ae262962aaaab16e4aaa56358bda162a980c1fb015e14bc9805633abfe3d62b18c3cf1fb558be9268ddaac5b017411552b7a56e162ab15d5a5253556de29295b6ac53465435c9190ac4f07f42ab56078a5e562a96fc7290e4e581c96f8238ab5b18ac1c295acac4b04bc234562395720be45544acba286459c1d28f74957b011c0434abb957a0be417b8aba957b2b2c1798abcac4307342ae4d95a822) (ReplayFast.packedGroup 6 0x4ed62ee83daa5b3187429692d8894b559c9da84a4a51f189c94787c0910f038c44347bb84221eeaafdc6810d0e5312afac3390d3e1caa1bdc0a706f557ce03795f2a37f1a7436450f98e8e189c2ae81d1087d43ce00c8027019d43b68df82389faf0ec487c4f35a1da43cc1d58f349f9f3f3c7eb83a31fd95636058958cabe717041cc53b3861e4ecaaf7c66b0cce1caa83fc47720fd429623d90a48cbf198432f872aabdb1b8c18955e983da4f6a977c0e325dd579e34d86990b15574639c95c791361b22a5fc5eb297d55a60a884d72ad154ce14f80f30c6654caadfc733285556f61f68440ab731ce437e55af870a502aad4c4b500da0e6aad3c69d0981214e2ce88530caa3952ad2c74309ea1562acac5e907ed561e1ca95f72adb16f4395554f883e106caa0c5a523d5134e8e786e127261bf20e3c4d3038d54f610a8288aa67481ca8dd2a7051154360fc888ea9fb01a41cb54e583f20cfaa52c1f9269f1cd49a7833ea8f31cb4afa532984824d0a443c62126ee4ca413a41c78c3a1cb42e68645110e223441a81c6a53b4a7482041c79016071aa35c66308c5508e2bf95c6a8230a2414f540f8c3a223aa02c0dd288d4e0e4a38949005d4d4e1ca839b00d21eca9a3c05106d907163969644837b090439a861f037a09cc0e081c5280906f63e2926b0fb21f8c18281bd26314d0e99893772653202c3e452f58e86482a96cc73326514a7680e83a320552cd6296851f166939762cf8e5c837f147c0df4f458bde3d126a3c5a11a8d4a1e35195a89b771a8c6dd52398c424d4a8eec5ef29f945be3709334a2bb1aa4aa74f8582b23e128abc6e9281d112e29f844a889f0d34227449d8a86127207cc03301f1444e03295329b3b1bec168435b8c0248941ad4449889235ba534cd9d253a51e2531ca6909d2135c531510d81c602d49fc506dab4e2eea832d193237240227adce931eb63f9412f90a097bb2f842688bdc9f773eec132826320c93eee7dd82611f41335e85a8cd71ff141268249131074e44fa824c3ad0742458a81ad13b08123f7a819c06529c9402684d8fdf22024d248c85001a45e4b44244846f20993ffe6928b330a46348a7f7d2a708353f062dc84312a011fd6299884b0fe93e1e1fd8fda9f0314a42978d8c9efb0294288819a9c6716840228e329ed3010c02290029e7b027420a80d29a93352479e4f67a31245741d58f6a9eb73a4c8834f55aade385401292a925b139be102927a91431ccc73795628f77178c3dd88a09e9b1ccc97a86429e8b16eca864e939d2609849a14e939d263e927a1cbbb09aa2f72790c595075601646b04f039e423c0a6a4cd4920da098c7d44f3f84c609948344f2184c609947904f3da21a3fbc12f90ac911f223c98c4f37abd256d2447c88f2c6d3cb6239848523513cae245848308e24122792d2d91c293c6e24684751ef93c5e0af84fa9e1f1694ada4f0d80ba4a1a6a8c59d216d351e2cc859321691dae2ca859b0b42455a22ec4cb1aa10ede34686852585099e2748d428173561c79c4003851a02e404283b704ce000c78793671b2a11741fc80f71a8e596205cc45d076e099c0018f0f26ce1c6c389828d0dfa0c74167868d0d0a08f410a85bb01720f0cb1a841e8173572c1fc80f71b2a1dac07b80b89e1305cc0b78f0c9e073bdc1308ef29d27098c8344cd784be444a3b1cf091d263cb205cc0b90b1e41440b58f8081731d8c66b8fdf017244023b5cfef215a3e0c88680330ed535261308fc08ec73c0c78b87631e75351e2f7831d04ad0a1614295dc88bb099c06280bf018e0edc001936707f203dc390828d05360434083810f2b7256f47878d71042a16ecb0092df2bb256bc02a801f00de0f24ad2962b08ba58cc6a48d4701aa0f7c18e819a9e1f1c4c390964a9ae3043411e4d6b82d640126b0c037247208826a3cd472bce05ac8104d49a2a245bc8d8951b1f05351e79d8f2904c23d32001ccf500051e4e32986768cdf19bcb12476b8116097ca354003a6ce000c3b2c0850a011d4e2cd822088bb104c8f5843b2bd1000e13383b726ce1404001828d053611741b1828d053656f41db82670ea6107a3b1c03b0173177c131808b270602e23a9c71b0e2617b437e8685047a08543c9445dac8e17b420e4003851a0a6c13383b726ce1404ade84fb01ee031c05f8107021e03146a387290e4e13ecb0991d303ce570cad795b9092a14041cf83f90e361c846a49423098616ecaa0845d0a22580431a8503268e0b1c01785d900aa35843a9858f00061d8c2d88381100e1ea4793932f1e251d8e79b8f5b1e1e3c947aa826100825292001c7630ed6519c0018037006a2004800881107b51d8e3b18037006a3ffa3b1c07b0eca1e84445908a8ea71d8c7ae8f3d1e863c6c7b38f2b06921d4a3b1cd6b0ec600dc01a90088ec701ec3b187650e9e1e841c085610442427a6b5c16b206535866b08d6b1ed23cb479f8f451e3a0d2c3a9c09507b6083408b80410ea535ae6b5876b006e00d48054d6b82d640d26b0d05b02d63e1a6a4c5010b720ee406a84189a8f099c9b38107051a0a6c31583850876104cb234caf8d1a16a260dd5ff1a8d2cee0fa95ee84cf33d4133481f83e2562a31fc5231ac109a60be8e4a84cf0a6c14695bd064e09a418e829b020e0a5c1db8619195e099c31f8d15174e3444ae88c1a8c7f))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba448780cd140202bcb1844cdae7227cc26689ef26420d644fd44cd899a5ce44f9974113ee282430e88d1141a07cc9bf888d09ca190a9bfc0dd0efe202c07f9333015e0f3c48793dd1401498606e83ff08164ccc930941e941b03743968a0d09ea3e241e1890f00e607b4ba2810126fe2802990c9f3141215d42c1834f128a185c2ff9140899b5ce44f988d12e8227dc504834f140a1ccc266932109cb17fc4a244cd91a207ec30e89ef099a28340e2c4e50389133646889ef099a27f4399861d00460d3c00d869d0976021c262807926be4f9c1ff8f48ae732344b9c8073069e0d441e2807913dd5ce6504802300365ce4399872d140a2834ba395a5010d5ce64688a092e8227dc30e80dd069e0d4c0f981010efe2234b9c8642ae931a7427884baae8f0d3c1aa8f491ed63dbc23a89faae8b0d4c1aa8e6cae8318ccba05743a6a22802ba0c35106a603cc220573fa346453423d91aea7bb063c9ee573d8c4e10e2b9dd42d26b24cc2902c0f324095ce62fc8418ae6f0ab47e95735937a376c5285733851e0962b98c49f249a04ac0a3572f8cd6118ab96c5a30c2d143e395850f2de55cae34586ccae530bbcb93c5bd0d52524a987c17d0a5e02d498757258a5a4c3ab91d13b232a124c81e52c783e2148c96357218a4214bc2958b5cae3f16f434e9492ae3b189c819571b840a4bd2b8cc5e50bce1caab8bc7390d9d310e62182f318c95c562448ed8ae27198c23450878e421c4c367476b8ed6351c843858f21095c4634086870b153a9e3d085671d4d42be85586b9215d5c3e3a296e0ae1b0cec07580a503cd5c2e814848320455c262de869d07395c1eb638fe2ae0b1a7425f4e2da04a122c8ac445f882a38b21c5c3510716056425f845f0b155c0e2c985b31dfd5c061fe9192adff45d41ff8fde9db3168476c53e5a49a487a97ec6272c1d0d9e1b6836706d5133606e84cd25fa4f94adf56fd83e2148c2aa56fb8bfe14bc7a656f98e8613c4a18558f83f6563a717c69309ae054430e80dd085a38bc25155858caa5af2432c6a92b091ee63dc8dfa8f3716cc8e0444d80b20d343a7874d089a519a223c0590b620d34019858f0422022c2ef88650f361ffc3ab844728cd5bde2e0921f04715636ac68a94adeb029c2fa8258ade757bc23456f1881a448ab17d62f243d5bbe0658f5aa7c30e7c1b5537b822a11a29b5c48d27c1392e3f5880b0c3a03749b580dd0fd61fa43bf888901fe507c05585f9083d21162a4937a90434dd4163450d816a392a0e0c3cf0db6061c9ab850d108a0704410842c860305f418056eda3ee050ab75c309058d5ba61dd946281fb03f40e0810286630cc40a78794a7b314841e7850ca75b07e406e93d9298114362aa93ad0a195b9e27a855eadcb0f94ab75671882a59c2aedc255013e576ab71c6890d995b8634f86ceadbf187c39992ab2b7d5b7639993852b7d4db60f6936cadb718bca4956c9ad923f9ab6cc66f1bb55b5e1df93c2adab27cc4f8802eada708ec8ae56d1a43e13f2b67c2f915715b362229428ac0f0474b0356cb823a3744b0352eba5d6424ab64d14308164682b63d13f08164672b62c5e907e95b0e20d959508455b067ad8b9e9aa3164c6a8555388164282a9ed19322ea10147ef4b6396c62e9a8d2c2172a79412e132904aa1eb0ce40ab95531fa71a7c17642af855e0ba27ddcfbb21ea421c12f8fd2a2a3166c6518222a12b42543d35149821a2af2825d04b20a6454423e91a4a097412c244847322915afe2ef8608ad7b16cc16a85d310de476c3e6822b001a0aa2786c20f1e194f2e9e588a29bc30b3c0a04da58b3e37846d244578ca6115a64fc5952886327c6fa56bb81b64fcab5cc7010dfe1114251850b1067210c41956b7867618c4395530f83e24c3ab5ac2cb243d5a8e309864c832f065cb51565f808e597ab59c73b0c995ac690f866f24295abe1dc96a4ad5b0a5c67e56ab8cc2198ca7656a986e6496ab49c3c12d260f22b53c5a7236d5a962d3836aad1f0d4c2d1968ead47064c01756a1810a590ab10c43908761c840ef84c2a79f10e421d871b279d4d460cc93508dd31cf4b1092fe8dcb1b94374858aab831cecae0569f81d210fab4ec05123d55a6e390843109855a6600c802b027d5a5e4268534ad2b1d0c2ac569380960dcab48c5e70bd21452b47c5e90b155a36324872a905b20b444b5495877a5252b45c5430a7e02542f183dc9b33150c29f85410a7a36641c28d7cad13043474b56878e7a1562b42d6552c7e59a2b41c6272d031d04326567f8d3a1b1ab3ec09d245559ee0868abd2cf3007c09f55df8866577ab3bc3bb06d959d61de93eaa43b48741ee56738592050279ec04d1e7959c604e804d019d59be20a966d813a033ab35c0491cb159462a1853f2ca159a629f853d0a65599e0ce8e58accb14fc2a0865308a1598e0868e40acc3042ca674a798a7e150432984772cc229e422856618a7e14f423b8532acbf0274017565d803e4aa2b2cc83f100559562a1853f0bba0f52a4bc5430a82525ab28c08d07ad591e0d18534ac8b14fc2a0811908a559061eb963f8ffa2122b1cc41701a14bce02892f2a56f0d3c1b192b6ac6f1d1c2ac56358e8e499ab15c0510b4a10441b94f3d83723cf222cc65d08b1589617b85d283031ed4048824f03021d32b03c65d055157fe35f83b30bad) (ReplayFast.packedGroup 6 0x4c8419780cd09760d441aa8a2b146a28e44ba8a31037e147c36d8a2d13d6558a4c5c89d11ea150c990832f019a0d441aa84cd131628ac51a8a3912ea28c40df81fd0a3e1b6c516922313d7376c42a8e7f136d262e266889d11ea4c8425d892d038229bc53881fd192a25520e0c98b0a4207024c5c32f019a431cadb8a58925b1c1c30e8a7714e207f40c393d891eb4c8419780cd097628fc5248a4d148a14f40df851f0db629ac2a7869510ba21ac30f8977052b0bd426640cd852a03344f54295863e24b2066c4bb019a29ec4fe8a3b052a29f452f852b2ac62154420892d11ea0d4c8b78a7326ae5bfa14ac92d06aa0a548e78a72852b033453d89fd14760d4447a94f7149e297c29584bb053a1394969885510364de414a492d91ea27f451d80cd14f60d441a9958b14e624b4a7b9435149d24b6496958b14e605fc4c580cd14f6297c4fe8a3b0a564c8409a923eab170d4c1aa935113d6262c0668a7b125a07c452f89fd147614ac25d958a931724b44fe8a3b0b0e15d42c1857d016a257247ac8f52e96033453d89fd1476297c29584bb03f6154442d877d016231d44c59741285a293aa0ec405285947e68fc8df493fb033453d8a5f069e0d4c4688a7d26425d14539851f2e86216c44496dd131627f447a94c32c9651224fed6dd13165d0c42d888910aa49acba28a7311a229f44fe80cd264229ec25d889d149e190c99885f92e96098ca0e93b112595b764688a7d2e8621843f684cd2dba4c6c496574b8b0e15d42c1857d12b95d0e0668a7b14be5d14539851f11a24c8425d854eadff227452756dd819a29ecba288d114fa12ec014834f2dba56fc47a889d2e855b76ba5885b111217e44688a7d13fa03349908642ac9717e4055841cac6311ec7f340cd869e0d4c066841b0052006c97c93670195033652f8029003628ec39e974525f24c9c539892d019a23d429280af1fc10a5614a898aac5b26d403c88c8ab930c942724969865e0ccc4b4491981ba036c48c9741120150e64e880791199509e0fd96dca75326d42e689c6a58b5d1c4d5522583f64b1286ec6212b91431e1a883550d261a54b184a618a8214fc5304a6b86a20d544dc8ddb148123961a8835511c929966fe9568942f0d441aa89651bb625f248fca611bb6270a25dc4c50976247a239c473228d247e26290c7142e299448f943914d5247e50b891f005a0d3c00d835514a204fc09a91bd20462876236901e93df0374a2244bb86a20d5425e81cf09761c441a7920b0782437426289ef143929ae53584e314a1431e2a690c709ba29428b4c619087144ce1bb9238a1e31cd432250018c3a187c52497411309285e80084cb09aa285a800c4c52001288e42e96fc943b28742748a22a1bf0a5447650dd898a27bc27384eb14f543363c687e527f5431e26584d114b125eeba0897a835306a4a725061815e530a800c34f06a20f026e8c0af27e527360ee872a8ec327341e18dd1200208ec3b050019ba227341a890010f3e21bc640908d28be42aa800c35106aa476c3e689b32c0e45a26e8c3c305aa08ec80090de8ec30d5483090dd0b42581c6e88760939b0f0c1a790c705aa2732863c34f06aa45141a891330786581c3e791e51366273282ac69f05d5023e16a808f2c0d40061a7835120c2431c73490cc811f1f3c8f289b280b7023c02d4a27a7522262504c20d0b361774a13821e939b08ec86343fd8bba0ff430243c3869e0d447ac835107863db484d915f0b4238cc1fc802900360d4c02c8d6101ee2732500c77f29f1273606796fe878728041a783c3005a008c01485830036273426684e512e24e0c12c90f104820c544e849cd87860bcc17c89b514461a7c4e64a058d3e3c1a500c3c3132d25d630f861d12ea5d0451349fd8c3e18745279741131527ee2cc82630c0a489445149f78e321c3c36549cd8e72592a4d9c5b72c5925b682a847d234d243e14c84e4903b0a5c27247978c3e32522a9c521271913968008a050a7a1394266896d066600b40118029069e006c1a9889d13ee207407196d5139a2804ba7890f03e228242a9841d13fa02ac4d9879713f55d3eba28029069e5d0e06396c28aa72804ba188550aa52806011801b005a00a4272889d103a5b54ba28a01200228141a785232d86031c4874553a00228142688151139a5d1450085532d7227eaba1c4e5113a2734266896d13ee038c8008a050a7a0ccc0a8875a939b5d14500817f030e243c18f89cc913b0d441a99608903b2074ba28a00903b40044fb8a05099a25b429083cf26f24e3440e881b139a210c42a889d063e243a44ec89d0dfe5bf2800d36709cb133414f8023003600b401484e52daa2346309974a89cb5d3c27288d114092516262900091a323440fd84cd12da0d4c1aa8945016231d4b9d87770482206c4e693792e8513961fc974709ca27daba8c1fb01fd5d3eba389f6ae9b1d0436453f583f64fd42aa574b869e0d4c20c49b386a20d546ed814f13655d1e1a883532e7928262fc8613141218747a65739810a0f12266c28d09994ec61a78353018e10823c7c78f29511e5e3cb93b0ac6327146ed8a64a6ff17e432148e59192376c47252aba556153a990d32114f61ccc53e53218e5a1cbc53b4a0d87fa45da266c28b099927ce30e965693df1a7425d44cd851e1332272c9f311a200a400d835325f2)) (q (ReplayFast.packedGroup 6 0x1e448080cb108624c2386c1f3053a0a5427285c9029e008c2be8239005a161c16380290b06097400d80870e1a01e44e889970642244c0658949048202b47dc82d51f651c36014858304ba25a436c870d0642264c12089388e1b00a400d80cb0e1a242c4a08843815a3bd416a8ef88e1b036c12088fd02fa1c346d78e1e8e1b036c16a8db51c3d1b6679982d51e5d172601180290b06097400d8087135e58b44648965064a241c065893d048202b477b4295853a25a417989af2c5a23244b282950fde154e0fa80cd09761ddc3be885b285e2714ba489c10a8205443ad818702fa270c9ee8906853b154c179829d063a263a220d1d50fdd0a762a9829d063a231444e88c5051a266c1a883551bb6267c46281f50976258c22089a70e6e4374436899688834d9c46243b586ee40aa14ec0cd053a154c0fa83b50b9203dc066869f0976008c00d828f13561cd42208073010e040436b877d134e216ca154441845a08f21dac441053a154c18e83b48daf1d0c27a86ce876b0d441aa8ddb03ea03344b1899f0c421b5c39b8735134e26ac50284f5132e0ed44ce46d786aa0d4c9a883511bb629844cf815113461b5c0bf831f12091b5e0fa832d0d2b1d6c3f194e488830a742a98441063a258c4cd86d706a20d4c066869503be06fc11294e50fc649ac8b482748daf1cd4962469586a60d4421d4441819a5d0434a429d8aa60bcc066829d2e82110406e89b90d2b17244cd44418aa60bcc14e8441051a2322220c55305e60a7406684410b930ab411690548883154c179829d051a231214ec35306a20a5414e831d12c62314071960913350a7606b80cd0052160c1a8835301b603744b189772e6e0ab40eb84410e364cea14ac35106a6259406d80e3119258244dc41bf8d3e0bba066c0cd0b920a540df890b019a0be4ae44295819a0a7439781bf09760a544ec92c12e8a21644ef883505ee5b3428645c985f2154a14ec29d037e278c14ac2950aa70c64272454f86320a7a286c35106aa276c6ed89ae868b05fc294850c837f5d140df829d9156139414ac2f9019907067e696311fb906fe0668295037e29545378955069e0d4c0e08a310c2610620e0c72f097614ac0e088e903f6111c2ab898110c213343f694e483830a7480984e4837f070414a8345037e243a223c1fb2b1e02c49d741bf8a9e12ec9698855108206fc9ab9747088d06fe066835106aa28ac0df8a2d1bb60bd44db454f8a3e14845154447819a28fc0df884283830d1414a8a35088e03343988a590a4a5d1c52493570382211c31087ed130a539486f4447946a296429284cd130a5d1c9c68a48868b234414ac0cd06a20d4c1aa9321088e0a5452e8a7714e206fc5338ddb138e0d1417a84cd130e1884b108a4c868b0d441aa81bf14ce376c4e386950db614f428f832f09760d4c94c88691252215491181fb2c425d3c4784295888e0fe4990832f019a12ec1a2829514aa22dc537891f0a7a153c5229741113a2604474861f03f656fca1396df10aa595c2e285c910d21b5c36c92308a9f153c935861d0aa612ecb1388610fda07f419f4553899a2604071931712a9153e30e84bb10aa221496095bf124623a49bf93b0852b4c8419780cd0a7e1b6c14a90c7200221a438688850f8e153c524834f06a610642fc941e888b11140aa454f8b0e15d42c1857d2e8222744c288ed251609044ac4295a642033414a8553113a153c30e861f147e25dc0df84cd10870bd4535454fa64203341a883550a9e210c34986952e69210e36d853f065e12ec434929910aa2474b1395c88a9f4c8414a85530db614fc19780cd09760d441aa81bf0a3e153c42a88690d2a210c2e6886d2752376c50c486d869e0d44b9c484389764aaa2a9c6db0a7e0cbc06688e1037e239434a855310d21d7e42a94188aa7187430f88dd2e82230214ac1870db614fc19780cd097607ecadf8855052a1a4ca558552852b12ecadf88550a7e03341a88355052a29446ed89bd0d2a154e434861d0c3e25ec51f4295897656fc42a853f0a3e0a542a9869510d2187430f8a412e8225f22a9c4bb2b7e21543af88690d664ab214ac4bb2b7e218442a81fb06a20d5414a875f10d21a4426181490f2a036c06e85528ebf187430f855394d65d0450b4295897656fc42a869510d2187430f829506a20d4c1aa962112ed111e990832f019a0d441aa898b088e28ac51a8a3912ea28c446c81bf0a7a147c36d92e313d628b2223c0cd06a20d4c1aa855311ea111c52e8a7714e206fcb108a66888f154c47a974126420cbc06684470a7e1b6c3af90c714b2261480088ed0e1a21b429280db0efa22244218643267e10140f980fe8ebf1b6c29f974126420cbc06684bb06a20d4c290854f10ba1d7c8b4886a8ebf1a4c34a8a170ebe2392223c32f019a12ec1a7835106a60d5452a8a6f1302247c474852b0a7a153c06d96df0c3e07eca61885510b63d3493588690efa101420582730dae04048978447226d154e99084bb069e24b426685530c3a070452a8a6f130223a429581fb27ce530c7a680ab24a524b699084bb125a070452a8a6f14e223a4295854f03fa4f9c42d8f4d0efa50722a9ca7714e2154c4c3498b913a23d44fe898b14761874310898694774c8425d81c114aa29bc538852b2ac6216c444939712a9247e1a883550d261a5448f49fd8a86) (q (ReplayFast.packedGroup 6 0x131445b87e911121fac3bf833b0042009c2bf82170032253c46080d7234a1864393888f0c8a17fc7498a250156032c0d88103036e01cc1d981e714220f241ce84b5239e1d8a460c1fb0e6e03dc80993fb1b16131445b894f0fd222243f5877f042e511c0808b91015602b40398a251eb63a4c48b8641076628441e5841122de1d8e3b1851f148522f645e828f01ba1cdca22895b015a249c19389a8917f00ac00c8142917b161c1478a4a916f1fac405877f280a5294a078e4b24aa5304206807306ea0f2450744a1894209142c38a47051e29d4145828d140623ac4ab81f90c3a085ca028f3f111d22d610b889da3324274130910290eb57b4194486d8e765a8a423c401081a3f6a421c52d11bd1d8e46f8e4b14791c363b18a6d0e1a24923b1c7631242147c48d47638a4614b4529470d8a4e295a250c245051a1cf4122870d266e128400c80270196161c2c4802b042a50dcb4381cd09de4aa40a396c30a3b0efc11e44a18b0e508c99b828f0b1215dc2c2857f286e081c28e87631e8e284425088d31222287c42189ec8ec700642bb91ea8e1b0914386828f0ec520ce0ef8288903b07e4a074763851a161c3b147618aee1d823b1c5850aee185c879802707e61d8600c96a88e1b0914146824521e60a3c2bb8585042e185c7ad894a8b0f03cc31991a48b0720cc8f744d98a7e05fc0f68dd0848b1c3449784d9048a16142bb86171039091626c89730b0625ac1228983202614ac4bc4245925e13644b9829b117e02c42c388b50432082c10a82170e8e1d8437d8c071f4a3efc7e48fe11f6a3f9c2ae88ff0a62167c32a81cd1fc619f4af685b31122259c12288628ec324bc40e858789b20a6c87944d98ec6160c3b0858712de211c45f936709b2260a423c0f7053d1d862c1876113064d9c14f87638b0e1c342bb80190c2647ac21147618ec2160c6c5896a8b0f1d8c47f858312d6161c4238983259e25e2423c58312d6569417c89888b0f13142c396871305210e056940489b313644bc481d842e3d6a386c019004e1d8c065858312d64d9c4c190cd0032009c3b180cb26ce260c47f80ab0e191d8e19389608ec3160c0fa896a8e1b52a44bf817112ce4c1429689788e130a6c30b47018c3a1b660fe888e8d2b14bc80945c9895a0e6a2c3c4dd12f1160e191896082e306640b845758c5a0a221bbc377103620c421787092a2d147600c8021010d1106220942e89cb18ccaf242a7845615a415344cd894e3c7a25dc5f31d91111636186c50e550f0e2b38ee286ab1c8438986c6869f4b44917894512d90cb67ac834f065a0e847ab4353a31a197489443518b6e3c321a7cf49065b0ea41d79130853b121c238914684bb120c240846d229505c610c82170dda0c4a066c1fb191500a64138e3880471a5c222401b80364d9c25d801b004603340fb82971b161392011c0290976008c1e1835106aa376c27c40cd80362714179881c80530cb4011c01b053a00a42c1810d051a0a6c12e85750b060d3c1a980230836185a016c4f90d99008e1a7835324b6107428e401b899a08ec011829d019a161c016801b09ca0bcc0fa817120aa1724162417189ca03342c3802d058e1a5427a81708d2b033435684bb069e0d443b0911720ee44ac734911a8b9303342a9c69f0529006e266823b053a03342c3802d0e8a006c34f90550d920b2c162401b80460d3c1a883c100460a740168587058e006c49c8299019a13d41928905134e23144ce89ab0a5a4c4228ecf5b1299006e066802d00360c84286c13f0d120b42266c023065b0d441a783c4852b1ce443a41a181ba06820b8c4bb1b162712011c29d019a00a42c1835306aa05c426682f30046059cb16822d051e06fc82a81d703be0a8412d82890e361474a1c84cd03ea0a54478873511d250049244295899a07d4196974100f2284c51086d90a86037439a8694804713340fa832d2e820d441aa8295004623942e4850d14d6376c2a945c9899a5d04520828f269e299a011c295099a5d0401188cd13ae0a3c1bb93ad13cd008e14a84cd03ea0cb4ba08023137223242a9c0dd0aa60402011d7410046006c04380cd0b0e00b4116828f20aa0b142e4835111ba0ddc7ab45c982a213340fa974109761724418870d0efa1fa419f93190e02545c526470d899a07d4ba084bb02020374526870d02ea1e243f393188e1b0374ba08327123204d451f45c9899a07d4ba087770fc6040406e931914990a5626681f5065a5d041a8835513a226d446a8a131bb6150c06e8a190db21c320b8c29d06a20d544b482951bb605c42e489d111aa25c450c86d903e6036c2a0870d82a2387a2e4c351069e008c00d80871e8d15f6781876284df1fbc9ac85b482e305c4460807912e105c6011801b010e05c403c8029053a160c12e88cd04de090445e426f869e0d447eb8f3482e31724112816702e20d441aa82951bb60a744b489d111aa286406d85410db2072c3e4802d004600a400d857d04dd1b660c3817d14364f7448945c98046006c043823c8afb09049c143a58e8a1d0414f429580520a742c1825d0046006c0438587005a0d3c2be8351058e08e414a84e50b921c3446688d5118222f412086d910860b5485e83a5217d210e1a7835121ce0e94872470d853a0a5427285c9004615f411c802d0b0e0b1c00d808700521c344b189710642) (ReplayFast.packedGroup 6 0x1cac2af851509524aa21e7c0d7079e060a0dec3050306035c45c88db064a0c7c3b888cb117609040de93430da61b6c1e6933511cd0f3e31b88d0860b035c13681830c6e584c013802101ea0f3c26c88db11d6232c45d817d0a8a035c30f824126864cc439e83cd0f8a49ac3ec87e3110a0c1498d86ff0da61b6c467864311ce0cd410385f90a2a1cac2af86fd095223fa26cc183079e13640f680d701b6153c07f877724d64a2c3b089430482272a3b0c32311d9153e05689571156250a26cc1ed01ae036c39a944729ca265c057894f1c96252a1e7c183035718dc06b826d0a9d060e06b884301b61d840c184d9079e009c10b80190ffe06ac3bc88f9121a1cdc5c889150c265bba3bcc1fb01ae1de445380ad18ea1df43f493fb13961b8cae747798a461e3c80989428357035c4ab89e1124a02b40b881ed18ea29b43bc817f0f1a1c340d548a7927e05c44a9478f83f6035c056878f18e9210e3b08183079e22e447588cb02e2239c29183192026233a3b0c76103060f3c06b88b911b623ac45d81f102fa090499887c90f8a21743ec93730dfe210c2aa476183060f3c06b8761148e255c492824103da02b4998935918e91d8606b80db0306136414c8761122e27d44a78737132d1d8606b88a711f2250c0be873724964fec80993010fd61f8c291877f101649ac3b087ee914f035c120973b266202b493593131219060e0c187ff853213623f6c4a11275060e26c83cf01ae060c46d88eb119e4fec3f5880b26ee0f342c3c0d7063e45bc46588bb2806239a0c1c0d70ee2060c523831f13c2255c120934326620f343e2916f0fb24d04536418381ae036c10b8737269a02ac0c1894f172228943098f5a8307035c39b934d27f61fac3bf87ef00661f8c935880b2026492c310937724724cc49778403011a060c283876083070ea402c834b27f61fb439b81fb0a7a035c06d83330416229c24c923b100e200400888112922060c28f8587117a26ea3b8c0d713ea0c7c4e5894304824d0c99883cd0f8a45bc3ec934113fd1d869bb923926624bbc1d49491101e1ffc268923a89b30f3c26c8927149629d406b8325063e281c4f2895b27f609043b844d989b223ba1e7c3cf11de4be449384d983da292c06b826d12b602b463a877724d64cc4120854f13c90f3e97c80d70666086401382170032032c1e78f5b117623e44a780db03da150c26c88ab286e250c20f81cd079a57b49bb893f104a05f43c0879502ce1fba26cc217004e006406583cf1eb616141f98760879f009c00c80cb0e8e035c10c802b0042161410b85f90de6184c1f9855d11561ba40f481cd062613641e78a2511ae2454b6a89d301c602b49fc43cf81ae0f3c45c88db1196443446743cf81ae085c0588fbf048227544e583cf13b9136606b8333117623e44a5895301b613623b0c0270032032c3b0894a89b3237426c474b8e964cda4cecbdd09ba132c5f3499b80da538a21ece6f087a266cb048713077a50c24cdc0e91cde10f4b6d843a932f02b4a22499392ee06ea1e7c0dd03f202c45c883cf01fe1c0c9be8776931f187466d498b81e200ba4c4c1fb25d1261e192829e930b167c5138db88e1302740278413019e16942f4870893070264aeb4981ac5e57cc8ae497f83e25bea4bec4c72495175e0f9807924f251e22eac05128ad16e6a9089b28ac3175c2b085d48b0716e4ab640238b06008a00dc01b2e2125ee00d965e8dcb006c37241978036065a4bcc01b273925de00d939892eb006caf3497380364d524b8c01b2bf50ede00d83b692df006c9c0496d80364dc20c4c01b031125ae00d960092d3006ca624967803650ea4b2c01b2841258e00d92a292c3006c96d495980364b0a4aac01b2505254600d9246929b006c9374949803649024a2c01b24bd250600d91d0927b006c8e949398036472a017c01b005d162e00d858a8d8317343604931899e492a497c373078d09162629431048924b629193aa925300fc7d5492383b6273248fd403145d247627d83c892371ab4b1d429d89060a7248cc61f21e1244e03796f68577162415d491182565baa487c59d26d5242e2d08d50920f165499742af82ae0aba482c09b276503be00d826d01ae03ba480c62f2b5923fe3318efc85771a8c15d48fd8a623e0247ac48b1e5923c62dd92de91db035c4c882411269061e0c393f691d311a483548e581d21eca066c7330199238697c84fa91bf0be417989c891bb086410a814f127621940a8895091b34fec936827491ab272c0be890c8b0f14f406b83330432085439b93fb0fd61f8c0e5858710d1234e0f8928891a309b414f48cd810a08f2464c61f0e664e6c94548c5853628da460c9ad094227a245ec7e324d61fac19980db03f216d416f81ca916f080445a42478606091c18248b58e8615723b1c1f503ee280a2c3c6912995128610c821520a9091e12382dc848b086410a886520aa298a081c7330c3a4bb4a1640d78942091406b828d0516233c14788ef0b0e236c30e88bb03fa009c10b8019111e3a4c06583271185035e06b84a1048a161c147828b140e27d406e861d128607ec07b8027042e00643b185f91d265bbc05580ff116a1ddc40d81028ec7037430e873303f6190caf48f4d111a24344058103885a0f348b789ff0a3e27e206bc4a1048a22f40fd87370b0e03dc80993fb1b16)))) (q (q (ReplayFast.packedGroup 6 0x101c3aa88a88167220c3a891ec8057035c01588c306460c7419388cf119622e445d81ef02fa02cc3ef87eb25f64dca059c0d701f6037c070802b11860c9c45c831d119605f445d82410646233c0f780270032032c45982190416085410b8791107205c40c180b30546047446388650942238ca1488f2830700ac46188bb064e22e405a88d70646035c18e88cb048209b410c821720c60a7c132861321d502ce105802b118622ec19388b9042e086445980270032032c19188cf03de035c18e88cb048205f407d80e101be05c405987570fa21ec43a6879f016a235c10a8183033e08842b282a905ae0b5486042d78056230c19180d704da4d8a0cfc02b11860c8c45d80d7063a232c120826d042e4d8c8394183842a085c132905d05aa373c11541719f3a3ee40d281330082045c6ce874d1f8e1e7c3a940fb8056230c19388b9063a232c0be832311760e0406b8241119e07bc1998219042a085c07d88c702e242ec71f82d9039505c606b833302e20b5c0e54171842a085c16a8e3681f700ac461832711720c74465817d064622ec1c088cf03de035c1998219042a219417488e3029215040e5402b8306035c1998219004e085410b801901b600ac49a80fb132a0c6419288ed1322240c065817d03da02b41c08fb91bae072c0a482d705d2263207dc021004e16142bf833d01f61cd4398873713522ae44d2862725f221b4194819f02e20fd207dc33d126a086410b94e50fd61f8c3c887d701f6240c19480ad02e257b44d081cd295250dc4d240fb926a035c06d831f13224d044d092bf17222662015c0d701b6060c013801906460c7419380cb05b603ec47c8909048200aca7287e324d61f5c13993410e0e24849b98177265a2e4448a402b864e086401580190e62143449541638482036c3e487eb075103ee191831d064e009c00c80cb05b6035c06d85890aee16142bf83d1127e05f407d87c90fbe1faca7286ff0e061cc4181827512ba0b543f640fb863a24fc0be8323064e0f3c01380190196035c0c1826d053e189c07d80af10da252a07dc77f0f22035c06d8333034a03ec6f2816303950f46191831d064e009c00c80cb05b60f4422683d30fd51136a72873105e623021e9c0ad1402035a1e8c0ad06460c7419380270032032c16d83cf01ae036c0c1826d27f217e414f82f18e76499a16dc3cf01ae036c1998219042a085c17888d5121a272c05682410702375c7dc8fb303960b6c0a482e913610f3e0fc81ed12190ea6139870329c90e0606b82410f921f7c1bac2730e0e4dca178c9350646250a16fc39b1e8d0b7639b9444848f1b8437e41fd8eda51b20ded04f237a408a0d5c0ad103d06863998644833f1d0c3d9843903a2482c27a84f10735060e06b81830c3e06f40d580db0342067ca8694472026492c9fd88d9081a1fac3f187e90efe49ac44487ef251624642ef82630b1e16cc1d9860910f221ec8ed87512c4a37e20d0c1fb01b61ccc29e861f104a206c97b87cb0f022154442928b04ea040407f855528921914019840d0bbe163c304887910fe1ed48ed87731bf637e4a36817d0661067e0c181ab03fa06f40fd80d70e6614f430f93092982067c9bc83a903423d34b2b85070a120bc20d0c0d7079e0f441e9834b01b6082c0d092e31312530ca5b8855006601642c785b11082182491888790daa0604226850a8343035c1e781fb0a46141c28481a1285a0b743be885b2acd06861a581fb01ae036c399853d0c3e0ccc16f96df2ace06842c788550066016493587d710d21ee4123827485bf0dd4399853d01ae187c1998219042a13141c0864523fe22344428691093252c4935814905be09d21c0c58f0b620e9c906887910fe21ec3a787730ea251b42e98001099e0e021e7c3d303f6036c399861f25165cec3e4926b10ba1dfc44285552dfa0404a2486450066163c72743a98a0606f40d581fb03061ccc29e80d70b1200ac10b9427270a155428385090a0a0b74178826504c623a2178c4c506ea035c30f8333043208543e186432716223434884992962052416fc2df05e213044df42dd83f6035c06d87330a7a187c199942d27e61ddc9ca849b24d621a413a82df0b71067e0d5818303fa530498481bd03f6035c06d87330c3e067c3e4888d251609d4a2486450b66163c16e83a929220c14409880f284e4e144268751074e155429c84db0ba50ea6200840529850b7606b80db0c3e1f2413a94c100ba4a2c98480950e662234a2486450b1e0d2c16e83050a5e4182182d6bf23ce524216ec19d01ae187c399888d0c8a163c2ef87c904ea14f41998219004e082c00c897f04c6098406588151f3e196c16e886a83fb035c4fa83250632253c48b936d13a9067e0fd80d701b61dfc07f819f13ea0c944a780ad122d067e0fd80db0efe03fc080873310ba1554adf853d06664c24a60808d08060ea40fe849b098e072c0cf853910921ff49da9491119107f606d861f03fa2214935928b04ea52448f9923a83fb187ca248645276a47cca3341ab8356233c19188c28357236c0de80d70306187c80993fb03fa223c3f587e30fd2202c935888926ee4cc448c83cd0802163c2c388b90356148c465949104821ff48f441bd81ae06f40c1830504da18dcb09858900560f3c19a832506321cfc492891711f224242a28187048224849a186e1079a) (ReplayFast.packedGroup 6 0xfc4a741399caa04e24dac93d29d526c687b9104935f1b742c549ad92ea1b224d5c0b501622a0a4d3c0ad1659268e3d995f31e8d268635c85912b09267e1e284af0795266e305925a814b029470a499982e605ac82949959e7605ac80c4991844a0bfc39582e3101e162a4c6c22505fe079c4a0877893131c6438786c8896312c4173816092ef15a42e8495d8756556a4adc16103cd255e2d8894e92ab25d436a4953809e105c067494f8b263bfa4a1cc1505f2309249fc7c3019d24ee37f8238926b3c1c36685a312e924ae091802e924f043c08381e6924b2ac409a8a809247248c7d7858f1f59248e2ca859b1ff124864a286fc92332fd455c491796fa2dfc17a8ab891ff23fc3d3490d832e146246fc1db03a606ea372c8df14160bdc4d845158dca1452484c11712070b546e448ff80761e1c3b994fe8437526410d48f39a3e0bcc66548ef8e3e146a476c74709fd23ae2cf932e91d3125c28284538ffa209c9da800f08a5239e62f82f3187d238e49e84bc91bb596427648db807a099484a822291b31cac16148d591aa23647ec825f21f5236613082651f79235e2f883f68a27144c49148678dca146a3c1c119034600ec1b08783027115b63298e3885af165c2ee834b0a0a194c433856d102220ac16b48d59f4642441319066832b41bc7d58263216106460ca8191005d12e625c93be91a302941fa48cf82de4072465d0492b351d763ae95d49193259c08948c7852e2a3a461c47f1ee923061dc84cc917b1684aae48bb92c603be0778288917309dcb7a48b380d6019c0f348af87623b62454c03b03464862453c59123b1221608881e690ff45742334871835a079a435c4bf02b2050a432c86510d64134246901e90d711d423b902890cb556482c48498d3e1b221f8c3f307e217c428c476183ce25dc3b048438d3a13cc367483998c60c646284821904205cc0b78f0a904335ac794481f8b3608720eac1d51335160e0ea858284170754105444583aa111240ac1d52e19203e0ea97188a1f075428747ff83aa5bca3f7c1d52dd91fb60ea95da8fbf075441047d983aa5ada3e8c1d521e91f2e0ea95d28f8b0754a6847c383aa578a3dcc1d52bdd197e0ea865e8f1f0754ac3477983aa43b23b8c1d52be91d860ea920e8ebb0754a6e475583aa383a395c1d526e91c9e0ea94088e470754a09471d83aa4a3238ac1d5115d1bfe0ea8f7e8dab07544aa46d183aa47da34bc1d50e55079e0ea81e68d07481c9e0463f83aa085437786f50c1e3dfc2c545878b2221c433d45558e8613c4b3f454f89ba325a2a5c7a10ea239aa2a4c17f258d151e01b8ca088bb137422e45458af61a3a29dc75d13651436132840b0eb1142e14582548a13009412d41d583aa3b0226cc04923bd126e16486d086c31ff44138e8685bb0984b5f42d985aa581a16bd3b5001e115a0f1c59f1da507762c9804306c107560f181d505ae15142a484fb0d1207720eac49b05ba0b5c0ea85450a8e0b6224dc7150e461b3a1bccc810b424d84aae42dd85ae07542a28a2885b30be47ff832303b90b5e0f182d705b211b41bc8eb885af0b5c16cc1e324d23aca16bc4751ce9078e38e87150a92151c2a586fd03c65654a1f802508ca0b5c16c8edf08ea3a2216cc47705b10b5e38a871d0dfa078c2a5845f2882151c16e82d717bd0b760ea87150e3a1bf40f194410a96117c16e85450a460b5c5f042dd95f20b5e7248de704be38aa0f1c1e31ab63acc950850a83c717e40ea82d70a8a151c2a586131d3e0b745af8b5716ba2d8428385090c3a1b647ff831916560cbc2a58b570c3a15145af87330a922d6c0f1853b0e46190c9c588850d2e1f5c59093d106050b760ea82d70c2617e42a285490a76151c2a582dd0a4607c46c28d771b1e1ccc30e888f1ffe0c64676832f02fa136421493e310ba072c24d855689b3151c2a58d7709b2223440594c124722b7c1488c2c89b3151c2a58d770c3a1ccc32142dd85ae184c2fc85450a8e152c6bc8d8d1b26141c284861d05ba4d2c69242dd8a8a0b742a2831919de0b5c5f086131b264f541458c2e85bb0a5c57041dd83aa15142a38c91191e148c58941d5864e0b5c0ee81d509b206ec06380ab05ba14342a2832518c5143616b8545156a1c9c2a2850d01ba5014a228731193a2ae430996808a1b15142a58c8685bb143419382d703ba075426c81bb018e151c28f8ab30a3e0c9c2a3854b190a07740ea84d9037602ac06e82dd0a3e0c9c2a3832518c1143619382d703ba075426c81bb018e02ac2a2854b192214341928c5c8a1b1cdc64193151561142e76b8e0a89b306e4a3d4499802a00940a143d18df6108a16cc48d1cf10b5e1e8854505b231f419382d6889b0bcc66243d185ae0b642a3832707a10f4eb678c5887a331ec28f8c76879f134426e8d5e85af0b642a382d707530ea4296863e87532d3c28f8b4a85b716042b9861685b30b6474f83fb1cea0b6c16c8e9f080652146f342d9a3e20b621c0c0131ca50b6e16c8ed108023a7a16cc5470a9649c4a0a82d91d0a10346ee42d9880e10246f942d78a8a151c16b8b5f16a214945b342d78a8a151c75188fd1ac50a8e19b85450e7a1b8c2c141558d2e0552105c64b2d19067e307861512e9060e34586830b1505c62688d7a823b06dc90840fb82460b340a140e1a3f2519a06fc59d091a)) (q (ReplayFast.packedGroup 6 0x424c20290a096432c8483a4f3f8b3e46d250bd2fd0c990f3e1e78a169ad346d41328ffa879f0f3c2658d689e771bd43778a249e6b0dec9034f3388123e1a1c3c38707c2162a797c1b92d313cb60db81b103cd29463908a5094070b14ae187c48257049c0954a018c4a170a4fcc7250e2e1b3a432ca0110ca124450149c593f2271277ac7432dc113262648ef49be7144c6f94f29a0fa554c7d24f0d8e721b224a8c9510d993c2eae1865e8be317b42f84f0391ae539c3b84eff9f9a100c89a4ed1a27e3b448bc4efda2e2524c31788e49df31a1c36a454f8996153a77bc3390d3e203a77acbbd09ae2f12759ceb32de93b9e7ef91750806463a751c0451d453b8e39c89ac9dbf187c4504be7ab4e2f9a512c33914493b5ea05899a9da755d45344ed187fe3f8a760c69f12c93ae61f0839c9d67502c3054eaba29e414424991b29d4700f40208f909d3f10fc749c7210e3619c44b44e8988ea469a743d1ad229a0e8c8b54e8592d210fa73fc71b087d39ee2d186f5101e185a73ccd0b05f2359a73ac00309713956b0c803b1f5112c603584b08c7f185431f405b8692016a108c40b04212f761d58bdc936b508c4da42dd8b360b72122c24500551b0639686c090a7124c429496d8d5225b2729c1572679393e02294249c9715cc2344e49810601fc042802b005d38fe308860d053600ac2c546ff844a1bfa0d4c1ed035127ee01c93ca8423177c4fd41818422060271bc26522a11eee1a587ba92cb56ec4b2499b87f2266a715d1b9232529862408a6093b738ac4ed970a9c5745348a98491204129862438a609c4724441684e1f9d5639ecb034e1d85da56ec4a04a6f94de08541744e0fa2ee3f841ff913c940711e4501914a9c1b0ba4177821913ad25ceadd8972995758546554df198c631061798c40997732ec1798d02825704ac0f34ded9bda101c2048df09bdb3b9c2058dec9c1740d48c745158f72145225fc93d097d24e60408939127a1c8c2614a01a576280496588649be71c8c3ff4de79ede44f41d891969bbb1a74b8b4dd7ab262ae24b0c6110e7625844a288449ba32fc417c8bb09b9f3dbc0b5903e94ef1cec11282ff042a29da4ffc9ff0d2d363675a8d8c9b9301347114daf85a20c741634d8d92ea1b1c37786969b1702f4061802e9af72e349d08ab897cf2f9c6bd4bc1a0da13742708bc097cf362c26a8be69b17139c6bd4d85979e492c5d34d7b978213445de4d7785920ba248dc91b2c7a506a6b6cba517822ef44be8bba9ad7188c31281832af5293ea1e8467149d1bfe17f86fe9ac706c44934a09869628226afc64d24ce539a6adc70f0e3619326a8c3ab1e4d23be0cb851683b7076c4774b35966a3ffa3c1c4790f0534ee0eb80a912813486233834e9a3f5c7c3644d0d804a3852676c0c719b73bbc5174ccb8da204fa663cfcd04be43ba64dc4dd1a75256e38e895a992f0ea46b68d630a4e2d421d4d72107513256881825f2139322e1d68ec48d4b1a942e14c87a21642a47f54c51a5d63e92230c461028d30fe2d29480985f1c5c394864c985b1c449b74c159c1a359a608c26104ca3f125fac6c928aa1b3a5eec59517b92f7e36895aa97bb00dcaad4b7da2ca45041d1919c96bb15c48f54b5b818a00ba1adc599091a0d6a5abd15d09f92d3e79c82611e4d2cae1328fd486a30d241a84b218caa428a56fc26521552a267d6826320e126fe12a89bf0fd929f63ef82d094f7487c6224a77846a29d63068611128a2892539ce1d05e60be465f49df844a0bfc379893a8217277c686410582160412538c1f3151129be4eb82ec94db0144aa04a6b81465462533c4e91921298e0128254871b028c12d438b871a0e2c7c24105820a1b4449c46eb8cbe1a3a373c3130dce1baa530c9db20b1297e2f586fb12ea1be43654983809a260a52ec16b2085296604e85f694af1aa44b54a518e3229424ddc9bb0fd9295635c91428d8f25d43634a538e76291c34b45bf8b7e1b2434f823892f302f44bc430f8be60c3a528c5f713ad293e3769096862f026c18b8254949b1d144214a4b8c2a183c4eb4a49a422026c18d8254937f00744df4a478b060e6c3508960861f0c3c12b4a458f724aa2521c3e30f6529061938a3f8c26034251ed3e5242928ee7f686b91fe128e60568b18946f1d144244a3583aa0e6a518c65f0d1e15bc3554a2f83fe06ea516c6ff0ef128ae1f8925a945355bc2314a278c1a1cec30886f3144b275c34b4a218e320c2c1764a1b83061b2250cc0030651285e1e78d6294270c1c90f4a0b94160f12508c57b2551282e1e584f32c1d281e39c8770940b348c68585211a49280e24788649403219424992ba93ff2114352858a93fb0bdc62049f993f241e41d3908493f30eb41d0908e93eb571c28049eb93d634842688d2493d713742658d2a93d312447f049e7803655ea375c6eb0b1527968d086b9233926664cc8f1d02de3e0a4f1c7b913c31c8c95449df998e326a4eecd2705e6333a4edc489091612148aa49d98b060e624ebc6a70d46162a4eac1970a35274625692d6939b160416345f18be21a5a4e5d1e30d9927264418db8938f3f547e683a31fc527168559081074642324e1c6ab0d2d27062f5858a937f00940b049bd8e4e06d40d7895a93770c340f344b98de61be434b406d80da12e204fc09f01e926e61798c10936f) (q (ReplayFast.packedGroup 6 0x29d639d8a7494371a7c50d498d842a263216bc47705ad264610c899086b7101c1ad4a059a1e2812653d4ad07910f9e98e86e107ce38c24ebd11b0ae63de2419c2b113ae0bbc4b18832983f0be465349b99372307a1c4c389225d22ee89e8e3321390ad615a88ba843700f410d520184620a228fcc0ad162d47dea8891f383be50328f8cf7f0d2d47be08f84c2a3d3487c27d4d3b9a760bb28f3c98b0f652a6e0578a9aa3b33a64068831f058d3cd679a8fa8a3a705bc0b98f12a3a308b414f51cb815a2e0a811c0b115010a1e143959c98f70a0414f48d191a2408cb62481598f620546484bfb97f62e0c63e8c7f284e2ab28e3c22d18892d9e5b38d109fb308b48ae4a679fb2299a8dec9b3226145b611d916c914f1ae445351b98232045c88f516ba2d62ae2866c711219946ce5378c449b4307ec5544b6da3622ae2294cb6d0a5236828d8d629235f1aec35f919e9e9f16941e54b698a5e14845b44a5594aa44fa64bcc971e9d46b64eb896ea3530bac17487112a89469655d80af1639468e11a823ca2d70be45fb516985f22c2a656c3c5295a08f215fc12b057d145621c8cad0875076e2bd81db0a2932ce6598d24a2b31ecc21d862f073544de89b849108ee40ea8aac3730dfe56828a9ca810a5e2ad28a8c9690f654536a9281baa297452c01dc03b00823e928a5d003007a3e4a8a3d137230e11fc81f5145a2ee4274881919b250a40fa89bd045231a11e48cd504fa09e46bc23f91a2a23749740c7911a90d71a8443548e3824a238a844c1b5035e1c72842d21b25393a2600b954a92173a2448590890b2242126f9c4ab095237ca712c5931c4944be4c5843ea2570cdc15f4f1b89ce566225fce511cb212fa521c02f1316290a615c5bd273d0ace1598e489853523410e41d583aa3c6a609d01d20820ec47894c0b9816304c61580231851299e5338ab8986f3e4c1ff903691fb1adc33b415582aa30da292cf1f242a52b21d4c3a90a4a23f288dcf7924ba15ec43343afabfa0ebc1d683b31e910ebe89f83af1ee1445e21883c49a47348c34b498b81da262a886d44d0cf143ee8cf914307623dd287bc1fb13e543d609587de9e4b3c948c046a5871e1a92686c46325523434ab74d238dfe18d268bcd23183233749c68d16a1e745e41d88f5ea14f44fc8c4847b233d429617c8c5c9a1f43cc295851f1a1d41fe2538ff09ea72c4c63b8529191d3d2e370972e9d13242c2cf859522b1326664c90a71d113c6e27a84f1072d0a763dc8f7884bb097414e4e89a0fe422264cd0b3214a420a64bcf1b1e9611dc7a94815991e148463b425d84ba325c2468814992f0974744915298f7326463d851f18f923f61d488fd192d0a76b9f829d22aa11bc8d450f3aaca34425b3cd1313e63422292cc970a4a14c45b350f1a30e466c23d913c91770acc45d50ed88ee44e264cc52b0a4a3262875c41b08625b0a7bec12d1ef9429e2468475214d439e19996baa1cb02bc07e50dfa40226ca86ec03f1f49433638c87210e4a27fa645ce7119163ad2468c5e911a1205623b914489cb17a491e881509c9431e70a8d2aa18306cc49f450996be02b457043118be60c4428487dea17f1aec35f8ffa88b7455c22d858a8ddb520c376866ea17b39c47198e26a177098480b50ab9eb63612854c607212f48d440f4edb9db61e8a84ac0172a254246ace89baa11f048c3e25081a1024a7a846c69d2a9942064d5958c9a53462c23e9042996332c466882f31a5141e6254850ea0e7036c4cb507189f227642614c41a4963102837c01f01ea04aa836c6f1088941ae14d802b0c4618944f3506785aa3f224d3c9a71581418e1798af0972f2e9c1798b96889b11346885061853600ac6b59680a0bb4954ae2810097372ec41798b9a95232a445494ca38bbe328a82cd6cf18ad4146af88d02a09b0be456a4b25815a2c765928b1ca093353c17c8cfca06b02841fa4a418536290269dc1df1a7540a654982f9153d408e05081e6a0431b8c194501f8c4e21b280cd331261a5062800caf3015e2a4a7ffd5311a21253e55c82f918c50f0e1ae83c3129d305660a84dd2a59328e2cd8ca3043d3fe61b980170ffd3fc63dc84629fdb01bc4b94feb80260e6a22ec45d25613f6e8c98fdf081a463a7ecc4e31571180e301821e9f3f007c7cf4a879fb202d40588a869fb32d2c0568ad6896f12dc4f04fb9abe63ee2518ca310d2d3f5e06e89969f8f177c71b425384a60a227e2c633240a03cca8d4df39be6079a7dfc1b901a13ef64eb82ee9f7345741ca94eb0b7a0bba7d9c50326f53ea63198fa89f5f426c8c9826122013eb684d8fdf04be44027d4c0f30511099e1338d3e9f471a5c2c186aa9f3f00740cd88b29f3b004cb3c4f9193ae0baa43fc87f2905297e10b8a5e9f0f56ac7288121023e249c9e94f8386860d041878cc32b96471c34b82e7137519fe09582c68cf319fc2b286789f03026c7bfc27b2bb93cce4b488e49dff187cb2b45f182560b12288c5f107e6144421a81e69d9b25a421c4a1d9fc60e8c7ea447388163b320ded1bd037a121450e41bda37a11cc0de4a61a042411c23a904e93b729844ed4e0fa23244541d1912495bf3fb456f91b0892f125c2dc4d2fa13211f48014d2b9c1e3ccc77f4ccd829e333247ec8fd16bd337e84f8fe304ca4672659ccb31a5e34ac0118cde9eb3) (ReplayFast.packedGroup 6 0xa5c149caf30ede2c04831855315dd02ee4558af301760be4580868915dd02ee98a80bb14fe1d0c14b8af31092418a05dc0bb09ea1b3205dcaf90c522bb41498afb15ea01e406d81f301ee1d0c2658151017604043bd8789106a05d40999581131252ec36487710d22418c2518af311863a2418a8a7c8baf036c30f85d68c5318a41458af305f2418c580869f0dad18a6146828b15e60cec05d82f920c62c04577822d0d3e1d0c82a869723ee0ab42f9825b085f541c11e42938526094c580429385261db457a429385260be457988050c3e4bf2149d30105260bdc57843b5a39a2bb2149c78f05f22bcc14980db25f90a4e17c8af303e601e42eb810115fe1ddc149926b262502ee30c842f15ea02ec58083b515fe0a6c313862914fe2bdc576807903e649543bd8777106a49ac17b956b0b6a2bc457d878f844a45721dac3b514fe02ec5808619085e2bd4a3c888d0efe01e40f985d724aa036c98243b581764c34580437781ba49541bb877681771c4c39086cf11f218ac57b8cf501762bf42178af50e521c6c38984f115f61e3c1da48f999ea23e43178af70e261ca438d858301762bf42178af514ca13c457d83b5ab0205041da4a65885e299457a48f9aaf623e400d4a65ab02050457c84e1207902ee2a680ba8edb13bc2af876e885f1db4217476f85f22bca217cb010e421b5c05dcafd01761dbc58040bb95fa02ec5328afe817713a46138a7f2b7e216c05d877d085e50b23b7c76f15f14c563b68b00a6034c3453f476d85f2521c57740bb83e62bdc3198aed01b6189c57f861905f213a4a0c8af32dbe215442d85c524d61df494585b52ea20404216808b0066015c05d876d23b60bdc115442f89d207ec98092550066037439786192b1e4f9c42a808d24d6206c21782f915e610b405d876d23b60bdc30c89b305164c4e2da8aeca6031df442d94188edf1dbc9808afe8edf1374356876f14fe309e61384dd15f1309e2a68297184d4c3617c829715e51dbe0fb87330c3223ec47b95bf2cae215442d886124d6206c3be88890c8a163c0a98aed0c662bdc3b393e7298250b403b8405011a37d43b780ba82a7163c0fb853d0666036c2da928b2ea2040402b85b30bbe00cc04580790ba621bc8ed874d03024fbc0a98794a60b2bb43198af6a60323e4311862514ca2c0400d87212e99299617c829915e510b6216880585322bfa216c2f705162bb4216829714fd10b6a0c885b0efa07dc06d810100ea5d44578888910aa206c9358859106a13a439794490c3e5b7c202842d04ea1714112822b22ba1ec457d880514c94bf61458aeca5f717a4b9652f784b221d28f8c5b305ad3e6e9d991f09f1f3e3c7cd82611f194bb60fb81f51a214bae9758bb29853167c61452eb8536551a974d17521363f7c46d9192a5c71e94441867b2896194c88f4dd585aa375296fd15d021530ee1798c3aa5b7450489a8401227928362038a0ca3fb123c2038378968b2b540568b4692c3073428d46a58d4a2582541cb4515062cfc40e8b2c834f07b405781a680f701ec8fe8df4a5a7031c7c352cf8c3e223a965c523191d4b1e30b85e91e650a8e15192c0a58b4aec20e498f931e2e02961c09b2781451e8a38fe2a5830e64277839ca57f1be4379860f13fd4aeeb7a8f5aa50b099484d5147a13e4a148ce5137a26e451a958d0a3234209947f34d5da3323f84132909c98d30eac7ea4c2795fa492c579498f8536315c6348c7318d607d44c74b699aba4cc4613452996d214a24f0c4ab13c14ab62d9822aa557091c46b86fca54754542e952a184ca4362690cd2105a10e361c68288a53f48245db52998b060e6a946c3a91a9d4a262cd8cd6a50b236c8bc5161adb2487a6a7d1971ede4584790909c99fb01bc11e4cb999fa32e417a8d4ea50711dc8c4527984c243fa938c21500de00ba937d1651ee64284790919ca4d3442413090a296b7169cb4e470d8e1a2d6c1d4525f8df24972682cd052496355292ec22505fe203c929c6f90de612e413f8d228a8b15bc2a252478dc255ba920cbe124962eaa5a1cb4324962cb291fcbef0b9a2fc246acc7118ae31bc4968b0c874323546a483a11f7548f678f82891f5257da91ac28d2de944ae544857d0756235285ccf1f0479273618389cd2b21335e60890b50b2e42da608c5950b22163c85c4a8999ae2a246088cd692ff187c4bf4f3f84421d4c79f4d0da13e4674130910496d315345b48448975f07d40f98ac6974334347924b9383d206ec59d4023975a2e4c5d780231741236689588d8a183034402690c08a2f0fc428b4cc7998e41f2918d0952b5548be3dc8fa2a4471a9c3ec521b8026007c1c45219901e348a907c01b12ea1f62902c6ff047147be1dc843a979b1afc5e64da19b42318a8b4d16915710a0e0a1945723dd027e141809ea25f0504432511b81423a12846c11908f21e126c6c5952c3a174a64fc23b0795307e1d488ba94eb45847b7909d193e465a50dc33914e923ce2508a1a8ebb1d741c042d788020b5a230cc1f11e506f626281bc81e303c49de419383261182352c62f0d49094e3a1908c81d703ac12942878bde0a1a495c2191255270610b89c0935300ac14d89a8918b23140154a1f80560a6c50f4a5b80560a6c52d4d0f8e7236324edc9db2e45291e3888a4694570fe4515438b8ae60e2a4d1c39f1345)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c842884833843220ca7c3c35721090f0e2c783c2948f1c9452342b584320ad269dd5bb1a7512feb4c84be9a5341e45224979881634a2375c5a70dd516260ff8978871716241c5438980260e2247ec59111f90c4638d8310896f077c25b4f3b8b863e1a530c1bd14c11e562d18f3a86ff437c1bf4275803656e20a4c85524d62184199879504ea05249c74fa79f724f7a78acf7d0841354602891d687df444c5c042a387ea446c1f740718df618542f582171dc65a1c03886150bd6085c15190cd09f90f9e84f8d5121150a8e05188ab0e7a01c47f5829f28e609ec34b40718de617ac038922104ad094623b8f1484073ec47d584771f4d01c639e861528e601c420896f5078a160c4e0820304f61ee2101c6150e7a01c420883c5082a029ca1b81cd11565a1c27a85eb042e051c8758a25063a3112038c8ab01460a7cb4380a30546106c1dc8365286e07440e788ab042e0944101802f045e01c2101d68707ce50dc0e781cd0e7a13bc97c947304060504183813104f63fc2151d2f927fe026caf092e1240e0a8c1e24feb8dc6297ea5f92a725fa38c2101c025063a38c2051c2030146020404293bb017e029caa740a381460a3418e8c5481470a34101861527fe590c05185eb052e564452f91b2840717ac10183191fd5080e10185eb051a095a101c0a30df6080c6fb86cd010a30fc146823b2dea4b244658d7b292623948ae80031889080e05186fb0bd639347a785a5075e4b748f4811304061b3411e88ad25930c7482c51e9851a4ffa051c28d01453fbea5f8fee814747a4042930123d217ac12c80a30df60094a39873915e646fc9648884a3d347a42f5825918aa0074a3986e30df224ec11e5301a6ce14028f4d3670df64ffc62a8319063a2bcc11e82352dea47a42d286151a560f4a8f4c5eb042e162c15c91e8a12317aca399090a5fb0054aa749c38e7a13bc4e14acd852e2b342fc832521020a2c14c8c211a8203344558d3ea5d7179431a52afae5647aa934cf011e72097c7934c95992a3f8291ed2692341355e01b80411e25340e1d98f5e8e5f355c39787311a05355e6ab87371a0d29960fd935d14c9473601880cb23752f3e5e7909f0b2641f25e7c5950b4244fa220cba716ee11045e75113955602b45864a178e8e285a85ec8f5209d3b76023810d2cdd3a06168953f290527ee1d8859313f537ae16d8e991bd60342730c5dd080a4caa4fdd277001627ea710c06505362af2634cf0118d23f8a352c29b00561a92422c329066a12e2407d21f13224572330c5a300de17041cd84ad073252bc10a86c5101e162c3308665108a18cc4894dd59e3e3ea4a7e923c99171c6ca7694e6985f084c7104a4187623daa394d2d705d5056e0ad82e88d7b1c4438c872112911a2e17f8e59027e0454345912905b23b72345c04505fe11ec6ea8e608b87170c35e8dd2898307843928eb514d236541dd84c08b8730bc14d85c3239a290419c83351889170e17f82250b8608f404286fb1d01170e17f82250e521c940268c8b1d6a08f408692c71e5e3a24a2d8087028601941c085c3180e13e428091130d16116c9574c8b85fe089411e8b5b19162d6c85e83f92d11322e2628c8aa58f0134b3d4ec19d825b428e0cc0728b515961d985690aca470292ac439050e10ea910c27704794736392974d28b542e68cb8f6f213a22bc89e4e1f8a0a387a4f0c085079519fe095867f13c20b843e14c6185923182852c29b258d418e1fc91e29c7b00f412f8e3c95f317a457c4feb8522095a1a8cab9171a0d445c44fc58a56228277cc58b12c603aa6d0c6532441366e2d189af088935ee4659501075d33d62089338935f179c4d74c618246086446481b523bd311e2d38e90984f244c78f4b01807a176c2b5932a95ff167c01b822095fb37d47358dfd1c5e519a57dc04b00ca0eec0434af98b4a104430b4af78b4a514a57ad72705d5152e2ca94430756152a141c28312392bce34f8f0c910b04244424af18826484a577c58f0ba24c1c9134aed85364baa54dd50727212a564ff929892931a5c22293b7129129fe26296b114d129f68528ab88a4314842748d9a94cb03fcba88bae93c300bc11982c69327318c6238da118c252ac62f46038b36180a490c02b002e007c74c899291f70dac1b6856f1fd523e62bc8571276e248247bc68909f908be117829e918f0a7c461c27d047921a64b1829e903b27840f3480593121bf23d7cfb91bb51a4e01e949b291519665dc8ba5152a20745e145db8b3e523411043518f5e2e3c3568dd705162dc430f833302a21a4c24a84e903ee1cbc2a6853d283235ec252885510b649ac434877d1112231c32c861f066607dca2480db2dbe4a2c080975104ea176c949858f011601dc08d83508f5f0a64ac9476f95362f223b6d49321711a4625b81e68a531afc35d90b6889314a4224438d9f8a0a7a0c6c1d9031a0e32314d53f1c61128e921943d27d910b6b49836a876b4eccadc429384763cd20a9c22505fe085477c41398caa045c09c40bb85260a642518a7f01762bf457c84dd03ee23ec47b8aff0e6656fc42a885b10c249ac3be88890c520a2c57683b50c3e51242da96df2516163c6fc81530bbe1ebc216947c8c5302ec57e84a314fe2be426e95bf10b622243be885524d6218439988fb11ee0a2c576861f28925b7c17b81528947) (ReplayFast.packedGroup 6 0x25be37e92b90dbe25ba857c02b0c1e46b2848d113211f2aac62b8c73280a31aa373ca251a4616ec7a2896305721b9a181c17d06053c66098873d0ab2514c39e88ab25f20ca437186fd08224d9c309829f240e15740e881cd0c1e04c401580712bda2e642c5866917573ddc11e4b998c6248021b4c2f318790946948904504a23c62098c6150e7a169c37e8d5b0dc64ae41b4836326ce00ac97c88ab065204c48e8842f12d52a4e8fb829e826322ac30a85a70e7a1bf437192f90652423ca5e92b9048e0da41b185730ade4d9c01585590aba07340e781d1052a13f45d5841f173204c4549866f226d2eae84a8dae9733107c9538f5a95272e645f282f51755235e05d81ef03da2a4a098c8d7087e3cb41c881311485235e46b801d004a0e64827c7ff0985411e47a904f208a11dc823508fa5f20da430a85a71a3a1cf437e86e3257215c4455936724622014728825b1c3a5b02844cab119263174a028c82a0ff0efc61f49c39f6a102c86c41d383a6270a837c1d323ad24d60e989348d7b074c35e463d83a618f2665c1d3199519fe0e9867e8d4b074c352506d83a64222348c1d30d2125260e98948952b074c54a41d583a60752442c1d31109366e0e98d9a9f07074c7c14ff983a64b4a7cdc1d31f353fc60e992be9f57074c7fc4fa383a64a625efc1d317bd3e7e0e992189eef074c9294a3183a628c215fc1d3057d3d8e0e9922e937f074c4df4a2783a6289a468c1d311a137ce0e98df2853b074c14e4d2383a6348a796c1d320fd3c6e0e990f49a53074c6944f0b83a6423a762c1d320d93ad60e98ff09d5f074c7d5493f83a624fa188c1d3062112de0e984b68a23074c28846eb83a61baa746c1d31f4529160e98a448be3074c2f84e7b83a63e7a095c1d3025516260e985889ceb074c7964e7183a63c2a722c1d31cf512e60e984b89c4f074c73a493983a624e24ffc1d313fd26ee0e989ba92b7074c4ad4d6383a6358a51ac1d3146926f60e989bc94a7074c52949d983a62762516c1d3145925560e989549167074c459475d83a61d72493c1d3124d1d860e987608c7f074c31f458383a6160a105c1d3041511160e984448a1f074c28747ff83a61ffa3f7c1d30fdd1fb60e987ec8fbf074c3ef4e1b83a659823e5c1d30f951f160e987c48f87074c3e147b983a61ee232fc1d30cbd1de60e987789ab3074ca67475583a61d52395c1d30e551c9e0e987268e47074c391471d83a61c7238ac1d30e291b560e986d4929b074c4a646d183a61b4234bc1d30d2d079e0e981e693c7074c4f1492d82fe24b265bc3b32a853126853886527d643ec64b83b121da43c25dfccf905e632da40ec1d310392ef61e48e90977703745324a6194c205ac7bb4bb9859a477a5c4cbb9110e2dd25c2cbc5168e33946ac8ad526da3092345c48f0d152cfe0e995c30f71071e55c8b81171e2e140e38b889407074c501802520dd2b3e5558c73161a31249b68bf8908b067c4224abf97762ef4a638bbe95472b3c55f932915452c9e5828b2726522cfa703c1f3257924ee0e982c12c161b8c00f869712c624ea6f6ce91083d37a68e98f629ba7466c53a86b9232d37360e98eeb01ea1fba6e5c1f703d62d426dfc0ad285936c60e98f071b365d3261dc6850d1a162a5e6cc3b18b12a1e09a8c7684cf3c6c1334387870e4542243c48709124112506c0a301a127e6a56921525ad0b7e1cf82de8edf28348bd83fb23311c96a0596f524a91c7e209966c8e2f09846e6468b891a4112294c051009a108a260d1a707b511ce329847f023237a219dca870ede02ea19cc529215d0cde9c383c485ff241c3d288830d72124433c41e18d7241120e9c1d303c20bfc112871f0e2e08f402594632a821bf219ac7a5110636820f2d69d0ae651620e9cdb11b7e07841df81d30e2e1c945fa84c083a71c5c0f081d324160efc6e941e19d8a07840e9833b066e079423990911c4e0ce439283351c8a097c14a8b9e88e7389c19b82ff044a08f473881e508e600fc2d98bcd1d6a38cc445879f0f9a1a2c1bc83a3073e1c9414a82cf1ce213f47038e8d08fa129c757468b9ce20de4719839f0e2e27d44fc868b1b960b42345ce1b00921a2a4fcc717264e470246fc593278d0cde19b833b06720cd462294bb03ca02ac46f849904aa0ca497c8e710df637b44fc84c507a242aa46fc337066a237c1944de383ea4b3a02bc0570072164c2d983b1254507960f28de28b87198ca2c41e58b86079249ac5a3126a2564222530785123ea48195305894e38d297ec6b91be94b2627983c8a54b262c21d467b880a48b21afc35f0fe61d443fb88830cf615a495251a78a0611a285ec3b12e0533360a88ccc91eb42f447a849108f2469a8f4c8ab0a0101ee1d5805900f542ee82190bb200500d66ab9003006a3c9a8ebc0bd035a250449351b3852e0ca288dc5b1074e174a875d4530ade525286fcfe3081a465a1c1c79f0f4a1d3c44183830ad2485a24fc2cb093d43061698238a10b45e42009196820b170c082438b8b020e2a77cc0271df130be1a68c2e87fb16641fe50798b26586a1c4c5c321810086010838886231c3c18844b7839e12da77ec0851df941c639e8246975f03b4ade409f83ee2eba033c067013d3fae2f592dc81d718b407540a38536028a7d8c04d019621c60d985c310e13eae44d90708a23)) (q (ReplayFast.packedGroup 6 0x169476a853d0bd22be414d873b00563b1c36386b72d0e2fc46b980b115d5070e3418e730ce63b542ce87f503860ffa406c3a31d8d1fd60188de48ce719cc74e470b8a7e14f420196468e0b1fdc0d196968d0719cc0188ed50b4a379474e8ebf0a7e14f4201965110262134b4e8e090922591a339c0311daa37942c68cf51ce5163675f85338a7e14f44878409091a1fd21ffc3ff2ca22034a2e435f8b3a0d7a1fdcde51d7e102473941c9a466525a09cc7a910a100c609c80311daa52147398ec71c5204346e08f3d0762254c76c4139a90a3a747398ed50272070e2468ebe82731a0c723968b1026213475f853f0a7a0fec29940318ce61a0c05585f91daa14fc29e8031038604e406883f91c8e3afc74e848d2d1658fc29941c3815617e409c96391ce504e6385853f03860724382853d25f245bc6cf927d15c900c633986831daa17a4384845f1dba59c4b3784150c2e005c01882db01a21634192819d25f20a7c7d4822d23b236bc4298e7d1bfe395c248813890a73b544a98a0d1162385c4298e66941b3b5429e8dab1b6a51c463148b1876222c43fb87f311061d4435c91ec92a712342498e12902f0e8ca4b4673a90a38a47398ec70d06391c0228953141a3a74b458673102d283614d8415180e03424a9ce7305363b5429e89531d7e1234570495381560a3c0e481c301fe1ddc9358e730c9618dc0228ed51d8e1644385853d0d722b4c73485b31d1e38ec2da806f0b7e30ca341d3ff051e3b542fc80ab0146283456d809b12a617ac73992dd0d063b74b388dc11c12124c71488af1d8d2b6e385854303860724382853d15ba49f46c04a0da7fe028c05585f90e16150c29f81c303921c147828a0d082a481c6ef8adb24fa35fa782c28f27fd283697c8a0c9bbf4c74a5f45998b32377a153c2d5054d02a677780a89d6b01e4703936502e93a964e190c49c07391478644639c06118a6f6d085233930c66ad92369833502c14f4b3f9e8e0d9c7b34ad38d723a9444548d1a412234469546dd84da1b722f6cb3f183217b45694c0d977a0f1a569cc0d18620be45694c0d967e1b7414f4bff83e602b40be80fd02d6069259fc32317fd2b4e14c8c188f7718749a546dd851a0a1222ac9e712a90a1622a82850bdb0bcc5ff85531819115614282f918610a1e25581e6850b0a5c1468c1882b33f6465841318b361152038c07102624d9c01592f90e7a0a14309855d039a0a1c1b295a524ce21b41db95a302b2051ca1986dc850f0a14038873d163600543098c47083e15740e6813126ce00ac4368d5b1abe189431183b7028e09d4ad1428580e204c497c873d26ce1bc437d8285050e0d94a1b8559039a073ca2a81590d0a0b2c3dd823d0df6107c342873d0ab256943789367005622ac37f858b0bda47440e947bb8056104c970823d0f7625be52882ec82b301c497c88ab02b24a54194428780e2311c03886f102624d9c01588ab0e7a0a1cb43896f129208f4541c27f053d25be0389687050a1bec455868911ee5ad4b6047bb8dfe48142c589630bed0a1e0988370850b01c414294552d0d0a16b43823d00e21eec14382851e8a005405391ef16351eee39e80710de21bfc37d813126ce4be432f92b31bda1b761b29211083d080e953841e82b301c40988b1b2b4a1a3a038cf1902624d9c455873d0aba07440ac84110dfa52f418e92a700e25334876941080e3056420894bd25f201c439e855d03a225bc21f92ab1ca244da0acc0710e7a15740e881cf12de04c42ac94531e324d9c01592f9115605640289231063a5a7468e841f21da43d4ad2860f14de0a7c5cc858b0c9e080c7fe8fe684071b747fe82031e0a3fcc01b86df8d72176a36ec4771ffa3f720acc071226e25ba038ca830e7a056430984110dd225bc36e84690ab211942538515167e09b409884ef2d3a514c97c841700e21eec36f8f928f771cf40ac855908221ba436e846509de04c4b4e84170f763e32541c73d02b2184c20886e912de1b74234855908ca129c28a8b3f04da13bc098969d092a514c20b85f925f222ac9b38eb520420f9c541852715a54086309807125f21b7c97c873d0aba07340e8861300e202a49b391cd208a167c110879f0e9e3c4c820946720553ad639e81590c261044374896f0dba11a42ac8465094e145459f826d026213bcb4e945325f2105c0388eb50dbe40fa75ac73d02b2156420886e90dba119427781312d3a1eec80346dd8e7a056430984110dd21564098801723d613bc231855d03a247bc59f826d0c9e3ad439081250dba400c3ddc96f2146124484e46dd92de04c439e855928a64be420884170c2601c436e86df8dbe27a47f346df8dbe02ec0d191448dbf097c64a849122111b76098873d0ab2514c208855d03a2105c3098071077247bc822859f1f26410481b901724ba53cc12f87ba82b304c49b3802b0e7a091c37e94bd0dbe1b747a587ff002e05648f584ef256d3cae81086fc91eb411c47a8f2b20893ff65cf8b25964a2aea131cf8f04c609947fe4f3f91163cfa802c59f02713e568298f9504ca40124b7cf1912de45448d3d2b9052945464b78f1926ce00ac889c19f05292b4e5418659015a2b4a4b7c96f115632c287ac60f26ce01c412d83bf2a0d42be5cc829e92df04c478c873d0aba073c4b78f190e7a15740e7813126ce42ba876d5cd10d9) (q (ReplayFast.packedGroup 6 0xd1c146877108de1a7413680d712ea06c40db81b9015608f491088c3116617dc73a8161236e0f2c490806d07c20cb4847453f836206dc37887390a7e1dc40a28a2d1ae2261a29fc3250d021a1c2a1802b0a7d150e0558347063e0c9406180c7021a1a1c1b983af0796150c06b8a0f128e287c4e7950f13d9150e3448971131d0d1e378831f0d021a1c34487390d86111483583d1130e0d1c0ff80c3017a041c08681b10be208f470e8a2c87a309b406b8962868f0c7c37884450a8641ac344898703fe158c2cc88bf12e20d1c1e885d51916107a1a3d0c92bca496c1a38b828b331bc4222906b130e0c7c19292f9145e063c2cc80d719e651549048423129628cc4e9891f13e11666378844520d6261c0c4ca2f0312336a2c6cc4118b1158e00a94de8a8709ecae5454192c614fe4ac829e8293488466140318062052229ec03121cd14de018927e8a6b00c49c54533806247fa198c0310661143e01893f289db00c43cc41cb8062072a240c0310eb511be37b86f10d2d11b65e08843133911664958e1c88a7183c37c81af036a1bcc6918a4b14590ffe39c880487f72e2c5c143f580c24faa1f6c82d25010e0e2628be712350d1e0a081b91eb50a8e26286cd1b29064e3248611053600ac2f484b912ea1bcc4ff8a270df60a6414782a30b063d8ca568e8d1e4a0d1c1f68193047a3924a4943478bd249441fa8015003a0dcc7d1823d077a58dc12e8a691c1639e2151c4b90bd20a8c3338f25087e07640a3903485470a6c01585e90c221bcc51384b9068e0a3c14c89ff0df60a8c5d08baf087e07640e88147053a291449082d125ed0d1e4ba89ff0e5630ac23389110a320a8a0d6c29b0056289c3264145820a1d0414d802b0d021a1c4ac864c820b0a6c015806980d21a0430686ef126901a64c4820b0d321a6c71f403187063a3c08280691d6e38a476381451ce63afc0188eb108ea22ba018c0691d6e00c42e18532828b0514018804f02bb0ee458d41059b8201a475b8145008e3b1c0ae838300623a3c71483bd00ca041470489070f3e209c1a38eb1094e4c148b88129025a386c0434105828a4fac79792c7017a04120aec03102ba3704a2a8e7282bb3adc034c16f1c1201a40d681450366057402680310a7e150472c8e7329e251dc86484131b823afc74e8ecf1d620fe423684531d8e1e7c1ff41ad80d205740a2804d098a00c40d68e591ce6169c5ad91b70ab636647978f9d11dd06b60dc814482bb0e0c747406987f638240a2804d00d206b40d98e5880d3051401886631ef205740158125009a0e0c04b802f00d23a3a0d6c1450062198c7bc815d035a075c04c8fb0835b051401886631ef201342628691037212fa0aec125009a396479781ad0366362c4b3815d03cd0fee1fd8ec6827304e49f543fb9c520eb42a0853d1d6211bc72787f7107e1afc2764383870639cc40683fb0e9e1fc41c18e730a1e00c4240845887f70e0c1fd8e728a1f53d47144481880e3afa1c1c3830062169c74881448707051402780310b4e0e7c7639497290a478c8db88011d9e0fe41c18e9c87f7205c763434788fa59120e1c69d0d8a143c26141458062116475f81450a6e38240188347090211d475b8eb10cc6516474781c31d8d0d1e0a283571d7e0fec29b8e091bca00c429f853d068e1fdc4268535033a378229bcde5028a00fc29f853d0a6e3b3c2058ebf091e1c1474d41c39bca051401f83a3038514de37d8030828b37940188145073e39cc5ad85a70a863824763946323d6370429b8e29002e0eac75b8e8f260a3ac475f847903460fe429f853d0b1a14d474e885108221ea41118ece8a8700c473985a727c2051229bcdc107663b1a22cc6fb1d9d05160a28e7308b23adc01894551b8214ce0b58e0888b3382422c8dc11d8e38a4299879f120d14ce018874f292e5ba4747445982da38220a2c031028a39cc5ad94f1077237040b98eb6828b3a3c018853f0a7a39cc86483f91d8e525c401882b109a3afc1678145033a14da0a2c051006214fc2a08d51177205147588e5f022a11621c1c8112ca904e6030805f10e100c60188ecf1d7e14cc09c8e73080e59a442687f7117a38a209ccebf0a6600c47678ed5027237942a18541009e1664704868306da38a476385631d6e5b5c1dc8dc11d1e52cc02c83828ac7158c33a8e8f07763702341c3f908265a1474e46758d6e150429e83b309da20fc41e8873112647b22ccc13907ba3792299ced5027237942488e0907bb06e479d41399daa00c47678ebf1c52103413281391c1212440e4c1a311fe3b8209cc1391d6e14cc73986751d62072474781e58772079209cc48302720f720e4c6751d62150c2cc8ec70392370233acebf081a29e2339c6b916011666206853f0a7a59ac0ce8537027304e411141c9a78a07222c6c08d0a8614fc20196410e15158e2a0853d074e1adc46e949687bb1034b3441c984ca510a0e1c1c90b3100c676a8031038639cc2c68de48387070c1cf83dd077e0ee47638dc11d1e525c40387a907ff52cc71443dd838600c476a853f0a7a379475b83dd07f210441b28e9d1d7e5944241881310562134b32870b0a6a3ac4b338e0887bb3adc0188de503863b541ff8e9d011a19cc35d839f0a8614fc2a0853d09da20ec41e87fd11260f742b1856b0ce919ce24594751c110ffe75b80311bca) (ReplayFast.packedGroup 6 0x128c9219505038e28c425e838525ce28ac2ac8419075222745c141c78b1a10842cc41bd8d0e06b40b681bf0596199410c89e1050251bc18c85410cca0b2c37b81bf02da06b44f0828105861beca3783cb003e0c64251866708de0f04b84926708460a4c14f41ad82da06fc33282cb2a4a1bec10c85a7035a1a3c04281bd2a0a0b0c92184a32e0a005c012801f23c6249c20f858d08de25d434d8eb9079106f61658665037a1a3a0b6c1c702da0a060df81bd8d3e5c5a0b6c1c70d0e058437886fb037e199416595250dee470ca82946f0586490c2519705060e005c00f8fa323d605b40de86671d12352405d9581205e2afa0dec1bd01765604ab98abe837b249c6a4416d838e1a1c37886fb0cca0b2c161801723d651bc37b801f037e490ca8297051f460c1c8e19525037a3d0c0b6943108ba249c1d0416d8de21bec0e381bf0596490c33295052e0a51bc34382c3002e47ac8e181bd1e861bdc00f8fa3060e05843338e89074215f45688b41015a05b47c741c78596071ca3783191889071e0df86650596549437d8281038e11bc17282e30582169c15b823d01ea199cb9484d91836119c2b882bd1702352418393fd25ba0d042f842bd938a3f3c743957303462c4c82580ba856f221411e41c78df60adc0d6866701ea0a040df866505965494160856f0ae2119c0a381c7058a00942c6842124b60ca412d8b830abe099c6a441c7860e0c6415e829f0c66306c6a481c6857b189c60d96371af635246b642b7856e1bdc14b8281037e50c494d82cb0df60a340868dd71a920c1cae542b7856e0a040df82970cca0b2c34785a72c66416215bc2810dee1c8433282cb2a4a1bc42c18a351e3e587a140c1bf05961bdc37d86f10cca0864354921527be11bc097924d0b0623e4234931d08620a0414d828d0c690a06354846f037e4f7c1659215249a19940978469263a10c437886f713b20074af286fb0d1e169c3338422837f1bdc36393270502140433286c70dee4c9c140870504320af437884f90d5211bc4b1896902be0a6c16581bf0f5e260437f812f0e1611a2140c6c7057a19941659525010a0a04493829185c208f2140c6c7010a1bdc993829b057a1994165952504320adca4482c52e6228bc00b8025003e0a0419b82910dee1bec27d88f90d525554237429185220ca2140c6f70df61bc43b889710502282c20f91e2856f1b1c04282bd0596199415b8799260a4aa496483368f330b2c363831f060e0214b2186f7264e0a6c15e86652a4a1bec3788219028e1e643568771108625c40df827f0dfe4b5c06a841f07523d6c53a47998cca0b2c3638319010a1bec19b83b908461d6e90483d28e17035498e47058d0e1402363c6c70a170b2c37d80f5065219941628025035a199c90484230a163d6c5c146c786321bec0d686672412108c15e82cb0dee1bc4332821907a61a1c2a08770857b1bec15e82cb28de0c6437b93270cca0b0c00f92432a0a1bc410c8c450d0e111436189691276233475746c5924e199a15ec2cb0cce51bc18c83070de20af422286c4857b19941658667058651bc18c83070e0a1b1c15e47058cca0b2c333946f06320c1c10c829f12c61b1e34386c59eb6245a33ac4ad1d190b0633282cb0d1d06b633382cb0cca08642d381ad058a0b04b988017004a1a3c8f18281083d11b684d8131232506b62d38665059608640d689590b4e5a0434741ad8cca0b2c0d68123002e0c1c2d386670dee1bc407a82190cea1a3c4a491e300e23d6cac0846d207919d633283190b4e086443441ad8cca0b2c16185a70dee086433a8959035919d633283190b4e0864434866505960b0c2d386f70de208643b888f91449199e16586f70de203d4332866706324254161867523a20a7c91186c50b4e3be4af046c581ea425497080d104321b144bd84188d8b0b2c07a8667212a0c6433282c30cea474411e46758cca0b2c07a8667212a4b8406883192a4a1bdc3788219028a30b423789590c4e169c20c809d12f6357c0a38675078a4c141e5467593b23d1c82c46678cca0b2c07a909505890a0637b86f10ee225c478140f58cca08640b08325064e1bdc18f9731058a0b04012801f02ae03d43338e75050211bc1718c2d2a6619d2348d0430d0705ac7b94667863e03d43328327058a0094b9886f702c20864333867591f20fda333c325063e52243328327229a0744b9882c5004a03d42c692a7058211bc1718289053e1bdc933458d8cca0864a6a94e70b4e25a2140c2810b1a31ea07ac665064e0c7c16082c502ae007c01286f7064a199c73a867508de0bbc13f8c7b24ce03d233ac31f0cca0c9c16280250582055c3338e750cea3a6410c8a510b4e106233ac27904a9199e332832702c24e2418f8327064a058433282c5002e478c2ccd25b07a5163631380f48b134754adf454381b6299229fc1070b11058637d8160868f0a6c015895882c3058439083472e2d0f868f180171c690cb6b4f8c1882c30c7c34487390de21dc40b08347064a4be41968fdf1fb631042c68b7f268a426a196c6f10e721a24237869d0ee20c9497c89eb1be2239c4be836882c31bc418f83250d021a1c344873925f202ac29f826d07a2035c237877112ea1a7434d8145051a058411d8ef92456455ca9990891326153c6204161864a1ce434486f10d0e1a0429f83d1028a)))) (q (q (ReplayFast.packedGroup 6 0x19ac40e43fba2ee22741fd43ab87564102290cd63036e24fa0e4c3b9267214840e4918b07720d9a290c3b9094e23ea0e4d6af07724da41b3836b0ade0db4009839b094e4d1c7ee8521226e07248c340cfaa3e1d744938399019e03440768e74839340ec84c81c9231914868c3840d1fb9072613281c889a73dec78e82c31f15131e2638b9f163a32d44bf8caa896f167c2cb90b088d7013c38f4459817e026c04b90ae8887425490880ee85df036c08092f126ed0b167c9901d0816410a142c59b04ca1a4a122c6ef0dea1a5a0c9c64b032506ee01f8039008a3bca0c5c04d0da249c20c4c28f15f105565ed82f91751039690f839d0b7a1ca2063c0c702c2039414d802b1e1a01a461640e5864e0c94063816115e6310c97c8df102aa008c04f86cd098a1ce48df80e5063e559c9258855140a2104b064155a5f20c94011809f018e058436684c50e7246fc57991cf08860c9c6f88c432ace492c42c883502aa239a011c0c702c23c3434c89890e7246fc0728023239e45bc0c783ff096e18f45d04023818e1ce40b08af3051a0c9c18f8189010a33cc36684c52af626248df80e5064a4be4011921b09b1008e6f8802324962812011cc431be2062c95a8c591a2e17fc011418b831622842268cb305e633246078cd3271a32a20c5c61f0c3a302c1424189a5f2031c0b0873913ea031c0b086cc81cb039430a860f018e058477180e50c2617e40638161064a4be410a821901ae1d8c82a83271be2310c36684c51dfd0396063816107fd031e192855b0312039406480c1018e00ac4a0818b03761c4439092b902da0ba432691d083770c9406480c1018e062c4b98e1d23a203d4618418b8056184c52591d112e503962ad818903760fe497c80e50d521a9c351818b1496183c30a89c1043200ac53780f72d4213fc804418b83120c9c07292b90e421c44375842281cb156c0c48327048a03940e7856281cb062c0128015064a5384add831f064e0bb4a88816d058a19b4ae0829f03fe03943b08a2e848b0c942ad94e12b7606240dd83271bae1164122828d05de08eca5c846b05da336c49584530a5111ae192855b064e0914177823b046a07fcadd92f903ae5a840af94e9128241642808a3500a258ca177c2ef12e653a4024823c848b156c0c481bb064a0c9c6eb8459063e4be414f91d11fb25444122897305d653a4235805102da29f427d825c88b31cec7cd861325f2352478b861305da05b461841bb864e0c7c97c855b098a28f45344189864a4be40c4809f063e0c9c4a783d32c46375c05881bb051e45ac63a877d0fd24feca9780b1013e31d43bb926b01b6150c2238703262e338a0ddc325064e4be40c483d3129e0c7c2ad829f23a23f641228521037509168e7916f249a4a9c17582e90e4247ca0ddd2f9064a0624193894f2496156c14f8fd909f628148c74189864a0c9c1e98189276e1bec192828d14fa4be44a7852b1bae156c18f816d04ae487c0ad81bb14d213ec10a8157190d06261938325051a45ac53e92f9129e0f4c2958dd70ab60c7c14d832525f2062495c86a90bf2028c53484fb22164ad41208edf19c1062618f828d03fe4be4add94e102ae158c12a8189035e116400b8051048a057c53484fb190d091614d82ed05de356492682c5145616047bb4189ab7606220ddc55b064a056c90f828d22d6375c97c894f03fe0bac17493e90e22075c12284fb0375091619292f91b161d8c1228797135106ee97c81bb09a6501c7158521aca61484809415b8466056a0abcd6302ae362a2adc325064e3112263c9b905f230221bac17d04820dd21bbc15103e601e41bb439387260c8c587439387260be45974393872615346e5855b0c620e4c2638b530e660a5c1458a85160e56fc9c280ba8c63156c1c9924b165d131e14c8393165e492c5aa84c50e820e4c367869d098e2d322add65b0725131e2638b4a87272d545a883930ab518962d98ad287270a6c5428631167a01e40f98743122a189426284f116962d340a883771692189c933860d0c224ce44aa8975041643e47a586ef07263122312c631167a2d2c27089150cca189c31283552d4a35ea332d6b30c1a1844687463189ea58da2adcb5116aa2d4c2ad8b2f05e62c7c2a98b0e8ab7081c14b828b150a02ec583831901b62ca4120928b0ab61f2427a877f1c0e2cf2316c62d0c6209b406b89e680a705040294635826a2c322ccd1111fee097c859458d8d6e01044758ca10f4a15a44418eec8a8b11dc32b45418bba04c2289cc6f11aa05fc586450b803a3fb226cc771240a08f21e3c3c70b4e303225ec7190d3a3e8a251ce3f0df911762cd8edb11d504e609c8e408743101c84e433785a20c6c3ef42e5904e15b2161c0411b490af66948a450ffe219c2548512856f541c0238abd2a46217c38e42938ede4b6a140c04d0466057c90f87c31255071e96f84fe837f5b2c40f41ad81364fc20b6c16d037e06b44f081c70632142a0e3c6fb059606fc0b681ad037a15140e389e101ea4ff4140829f23a23f647d4880885030b2c37d81bf02da06b40de81c713c203d49fe8293050258dc11d915d14d235246eb4293837e05b40d683ca850306b40b681bf0df6278433341c78596086437b86fb037a23e40d6816d037e1994a9286f12a0a51bc18f83190d8a1994165946f060e549433282c3004a) (ReplayFast.packedGroup 6 0x342480c8c168883110436246238c4601440548149053230b431b88c507a6042c4b58c071ca1188e05487472c6e1934311814905325b5c5b180d310060dcc00a97330949200e05487472c6e1934311814905320a3cb6b80d30b4e2d8c1e982d12b2212922bec1c90afa08ec40188072361200e14c8149100634546b98c152495200e0e496868afb08f40259676894b15f40b582628293129440180a910121b3426280d3077e13d411e8af3063a0c8c0a490aa90131a24252c803094a0efc02589ca894b200c40484c5094a5b9c14b828b05322fea404c6cd100f43246f444a5894a200c27a84c518fa492c62c44a5900e203405490872d024324401839f0d5a20248c8909b207a2f340208ef5242a31e463e8c7f2abe328497681650b5e1292406cddd07c120265e68ef5242a0f3a403c80700a2501c9d2811f1fa62f32403cc591006201c366880901a6452a404c39f0d5a1b340e483bf1eae3c9caaf8f70900f200c0398de909e613d463b8c7912fa31f2402c25b2255200eb528989015256e2400c6ff04791ffe277968687571694379864b0c920a3c5139154815302a432586490b4a0a3c1b98013009608f453b89de83b70eac81540a98b4a0dac2d292e5015237a42d2808306e502a605481db0b4a37dcada84b90d3a00ac4d78d9b15e62be416d947506e628a400b91371b5e31da0edcaf90b4a02a401581c905b63b3483f823d03b6474408540a98ffe51d406980a91dde13142d286170bce2be4ada88e5052e17e49b38b9316ce0bcc17c924b198a281c6b947ff815251d46f440a9810a30fa013c027004a00544b3808501511fde04d95e08feb167c3e2c59b23411ebe001846e8f3346f48624797ad9e31923cad0f121711dc617c8b6e8edf3fd412f910e8ec708240f3476199b20bcc652475d8e86212211bc56f0af208dc7c847298af60e6a38fc687241d1c7619181408e171c6451082ed05923c2a36cc6d9008a00f47e647098d36280236cd0dd20f91726a768f9d12191466019803d1e4d144601e8f00837706ec6d48f2300663e8225ec4bd1fa200f484144bd808a24a2258c739033e1a5a22fc9712af50dd60b08140865b1a6cb8b41d78cc628a2067d61900823952066d26b0fae0dd2036c41503261c2476e806d078a3b7420a85e90c2e01b47a782db1e7a1bec22f8769086610c41c284b9019a3a64068831f1cea0c942589532819b1bcc37c80a3021e4d9c27d8a4f13c6281c0a394ed1c4646ca036c4150df237dc3848f3d0df6117c76e85f90e0a075c4ed96871a960334aef8431097201b40678e75002603441cd84bd052e1aa465c40cd9a9a02aca05832d1846186406686d92d5a2b420ebc4150de60b6c6fb845f0ed2172419684350a22075c0e7881d0a31144622f84350df21da420a809d1cea034408793670a225a6c27c432d865a5a7c19280d08b93117c20a95df2a4e10c473a84b92baa1722382c4150dd615bc22f839f075e3d1caef9527086239d4aea82df095a12e2375c5e90326185a36ec39909e60e72363c01d0026217c08695230e390f8e07494e1010208ecb69897307c64562362cbd105362a5a0a9c7391e3e12f40a991be8d570a5444d96e28d471cc43968bb289932fac54f84c9178a0ddc5ed466d88724a940918e92866b0cd4475466b8f9a476c16a94a3001a4ab2059c7a501661e82333c59f0d76513c57f463f8d72557a2c2c6b906bd0fce27687c704e50b8e2c285770c2d076e14b828b03b616ec97541db851608ec17194ad03b615bc2b885a30c2a169411c801d07e632b419280d11e8e2b348408c511da255fc1fdcfd51cd23f321b7c65f0c7d076e1fd828b05c652b4192823b042a1cfc37d832306321bcc1a086ff145a48140ec80131cf64b840ed8845014a0dbc4d18d2b1599076e0ed836f0ccd076e1928225042a1cfc307858b03b60f3457c8f47170a2e24abf8aa3015a2c9a1fdc28b05c652b4192823b042a1cfc19183190de612e41a086ff240a004c73d83fb0cd6183c2c5852b03b519ae30b82db2d221aac254892e87f712e43798843108a1a647aa42e384761cfc119823505c615c44078991047608d411982e30ae2183c39f8ef7073a0fec11d88ab12390fee19280d111561bec18c8667248a0fec27f91b085c74bac37982150f2a0c6451b83250e7e1a5c51282e31496169407280d1078a199e1928f47210255fc5c246659d26479a31ec0af016202ea31ac6550bb518c63248a1a8ac718d4636455b810a42941c296108a572be41e245298cea0f12290c393204602ea28bc69f1c8a2bca1fdc2d115710e260d781b503cd0c2e5b98b7a84c7098c7c7900b04be406a163d3cd11d50a464b08c6683672be47878438827b02f44a08e74825b04b4acf40d381a6013c0dc81b70a42077ca3f96d723c615cc09e831b05a204ac163829105a1063e34b830b0f89034e068810d26ce034c0e480f7251904f60278517031e06cc09e87ef023e041c1c4418f8a2e034ca3f857124a215cca429369009e06c40db852103be20748f79251226e063c1fd92f91029145e06981c90a2e050406880f7226e3d4c6a74517a8fe15cc2318469095637bc0968926831f542436e8ec881a7034c0e4947f0ae6063c235916e831f063c083810f017a2074a768e7f0a2d034e0278d5301a2034caea9303020e043c04c89d511de)) (q (ReplayFast.packedGroup 6 0x89c17e82d50c5a1f7c707409f9e8e08ec3f0838b06ca006c46584c5013e26c45e783fb04421e7c3d087b523b61d4477291631faa53cc12f88a50116173c5cd824d0c36595a1c5c39f00363d1c744838b0e8a1ab419e8365064608ec3f08bcf0db208843d287d505f60b4c1fd82d51c1e582cabd88d887f7435c8628e6921950e2e465839f23d10d961cf8f47056e006e4658f47073e0434084811109b20e2c00d841d06ca085c05384f9113624e21b2c0f71e8e0434295801b89b23d1c08692091e8e006c08680f706ca182c28a43659e8e04341c584d90fc22df41b286ad01ee232c26291470ab609941fd455b852e36121c5c297071615463a1932689b33d1c08680f701461364295c3f90a2b1f845e789b11d06271a26ccf470036232c14b838b0d5a043414687e101460a6c07b8df71e6e0b8c6cd8515121617a469584d88a2b232c14b838b05360e7c28a86170e724d9c2d195c68a2b3d1c14b838b0d5a1f84051810d01ee0fe437d890b09b326c47418fcd1fc639a47ea401bad3e1c4c00d932706ca1becabd401b9e8e04342118f47021a1c947ad82972d3e18ac317823b11960e7c26c957b2412252c00d44d996ae2e7a1c5cf47021a232c1cf838b014608ec5ab87e109ab2e7c22ac9b1198e097c50e438b9e8e0434465839f09fa0e2c2118453ada6042a1c5cf47021a48221b2c39f0a02232a184c255142652b20cfd1b12d7a436a013c371003f007c04286150c1e009c679819f1dc6115412285bb0479009e1848297004d0c2600f8085053652e4676828d19e6114c11e4027803e183c30a9367010a028c2fc8b3b061227841e48cf30822105c1b296a1004e0e2c53484d51f7a21c496b44d589aa311400188e487170d941c592b686134d9c042829b09f60c2407483850a56191a184d36709f60c242628b3b0bf21352184c6f30df2007c307861505361aa490f915d2b76389c25c890106520c2437344d58536118465589f31969007e37d829b05c60b6c042801f1e9e0f2430b90a5079617a4146948506e63bbc00b823d25fe11a44fc401f85360b8c9b382db010a135439c957b237e262400f85e92ade008c1d48739010a3e7426c401f85360b8c26a89892af637dc04284550b4a0f1439c80850a2a007c26cc28d09b1145642086dc89ab135414d82db26ce13ec2ad8085004605041468f370a2a3c9473683a98752373a28ad36709f612a425c44d5851a0a5c9b384fb064e389c354843884bb097465844cb803a38c46ea44c78e721bcc2c191bf0ed90e5e786889b0d990e561ca83970af6597225ec29b183a0be461a443b852e311221cc29b098e042a091c123280d069e26a8bd10a4206745f18377153a034421c81a7178610ec1ac93c31f99069e25e85151766069c36b869f2a8d10ee290819d09aa0ddc54e843901a22f8c09a8bd117860d6403c8efb268e3bc21bbcb8f0a2a2bb42a984bc834f13545e8852117c614c45f78377052e2fbc26a8bd10a422f8c298813508762fa426581eb033a2a7421c855110ae216c3c6877d24ae069a290c0c70175135626a851586462e3a26ac0c703522fbc05d83770a5a2f8a1bbcbb308762fa426892b4835306a45e195a5115614545f941a988762fa40a884d50a4202ec9b388ab153a2ecc1bb8bd927ae2fb45f1817f026a149cb5c81a88a4322dc5f982f90e962eca1c3c3871d0910ee06380bb171e12f421d8b8f0a422fbc5f192cd05e62e8cac48b9c8a432e3c34485548a2b0be45d944bd97e62e3c17c843b86462eca21cc63d015a2f421a8c521102e207215dc341053d06ce1fc80d11a5503b628a843b03b24bfc07681df03a2502c078829f064a0c8c0d9841b27e20f120d9c39f01a223441d48393097a2a1c0a09045200e415c31f903081e300ac2d28af9240e10ec21c81b31d9a03b4390871306ca00ac078802f1f0a145415d86c914d20a7c1918aa5123254dc55c8351284e27f246ac28b0bd906560ca8263091e3eea469c2990516560cac094272b2e17b2462d6a5267241c245fc5b5279209ca458c0d3078922860b08c3090e3021477796a100de085407483870b020aec5378025264a0ae48ee8a4290d30094471486794be080a3b7c401276906560ca876f04c209947e14859a9c22592429c8ab1e55037e1ad856b01bd214635c90a28e3f1ce438f484d86ea4eda142c40505090dbe37a836e858711dc161437789aa0dda38bc59b0e2d20ae01c90bc8d43164497e467f84ee3e0a1c5c6a1071504a6094882a846f15fc11b40f58df603d2011c29b0045142e009850a8043169cad1401f803e00820e9c4f503a5086610c867e90931c645234845873e35ea421c6151fe121060328cfc907f37cc4f1483da0da3e7241dce5b120d20ae25a8a112b5120768e58aac902f203c29048138c7a2a7c05a8a8a901f18f405a8a8e901b050481f4809aae249944694805898a50c2401c31d254d188e26286cc8afb03343bb451b8172097cab0406780ce188c14c8149182a3ffc28d804b23c646c49258d148a37146c2be80670791146e0a482990afa019c3118c1516c60f4c054936906da4d1c1b596a52a764f0c6a480150ae254fc40240678c460a640a48b6301a60a3c2be829b01525b5c11e8d5b1eb61c9403396f509f6200c25589bb039a082428d9161063e330a401cddb02151b167ff924b1a2a) (q (ReplayFast.packedGroup 6 0x1e9444180f90d7219e207cc0190b3e03e4820811b87f210442d280512d3a007c0158e59033a275c34984ab04be44147f5838881f30f54019859f04421e94441879f104e1ff4046801907f2169420b969d073e0ee476191972312458c282836106561514329805907ae114408d85e10d6a03e424e4417a0760f540198da487ab1694a2983d4872b0ee41ca43d59eea100c1ea8f1309223dba1eac01908063c9c1ea8411082e186c7898f6f0f063daa30dcf651e220b0c7b044178032105c2018f2707aa0fe47b78f132376167c11087a7109e068ca6b8f410cde140c29c460d918208f2201cf2707aa1694b4e83b9073e3dd401e859f04421e9444184031eba1ae465085bb8ad219da201c03d0c7e3dc21eac019082e3c0215ec50307a9006600c907f01a602a47b78f01080618347af4019a8ea56c400c82bd28ea034c05485bb0c1b1694375460b8a2a410215ec60b20fe51d46e74019857a16941b98019002e1cec30686491f56291437089fe857b16941b98019002e0af2305d07f28ea07242d2823d19e6182c1b98013002e186c15ecdf71e1e1be415e461b8b4a192c147864914ee3eac37092048c1716543058aff0d721e943d088830ea21514350816b2059182e0b590448b7716ec0b590568b7716ec2018fe91f320b0c7fd45bba30640e4161917e8b5f0b4418a94828afb08f414694ac8a57457c8909185011e434a284c6cd16d90d5639c835489a34814017804b047910167ea9165080a456a197c28b1bad0c0e784899485eb25c436a41cb826a2c5a0dec61d24c64cca0bdd1c51ee5053e7a4816b2039036606380d9192104064b8846e81b300c46928275020233bc5708b5f00561a2406c824d17c21424a028d79131256e42fc84b10f7a18cc2f640d981b22f82080c31d192100c61918325162622ac19282f50a5600c40a78101191a1344469410184ea235439986ad0666187c06d81010f9222342da928b037a190c0d08ccd0bbe163c2d98c8d09a24a4ca138eb502f605f412785d30ea21eda080c0db10ba1dfcadf8173020106f651b861f0b6a08940de9054829f09d414585ed03964a2c5f08241029d072e5af828b0bda036c1998d8702a21f240e5817d029f0c6467740319156324429588ab064a0bd418c8275006202ec0a78a4d1681053e3999549270a2352018c2750d3a1d140a78a3d2c5e487c26284f31f720a84adf88550fae31340be83030da61c1c34b86330bda036c018414f989a09d4399817d065e30f40a78b87015a4db49af850f0bda31b406e95af190514ae1918ab086ab0d5436589f709624ae213ac52b192609d42dd85af15c60a2c2f680db0afa01e4b738d4c84eb14ac145861b0c1616ec6c980c716c216bc57181a7015a07b42f6862b01b631d452687770efa3534935885b09ce3ad413a814f0b6a1e3c667462b9b1205440638b610b5e2b8c0d380ad03da17b429e817d063233c230dc60b018e2d842d78ae3034e02b40688f93018e1c72305c0c70646560a2ddcc931b2e0c8c17c8d268afb16bc571832116c2069c18a91c90afa33c213ac73914b61c0c30c96fd1b1e1b8434b84b10d361a6434e827507ca491a2d7c2970a5714ac693457b8e7a20122adc38507be4f3a295c9dd05f2365c2a98c928a3f1c6c2188dd913b1105620a80d08a2b427c8cf91890586465a26cd2e11579135658b8b130a3e2c5222ac38501d90e562538394842708341099074881f44fc8628e011e910fee8018f9320824d2480b43a3873e13f460d9604871702b49d343458b66237a188c0651f450bd60f581f714e10bce377871e84d722c41e4424d849a342c13582991ac909ae1268d0b052e2b5c5e48c7705160c542f68ce726da0c941c9424d85e60be463b8cc10aa6359a114c97b1b6d086e08681ac83bf1acc2d78ca083873f24b78912681b34c6c3f488890fca1efc3f588190efe02b4a0287350bfe0d14afc8b9104d64394320861b01b222bca59921d081d060e11d8f46813f027ca05822921f2232c00d8f47073e027ca0582290c4e10fcb9e81df1d121d5427c85010386262204fc09f051e027c1c583650036232c7a3839f03065bd4a8387c11efe266c20e96810c9a114c4764183813e086c1c5801b1e8e060c46b83650db226c43f08637005601cc1268515194641745be87770c92206c4368bc716ee44cc5e5806908a509367a387e100362f3c10e879f23b602ec077823b071600ac31e880f049a204c6b590610e1236c434f8a90849b40041fc82f50f320d6419d421b813e301c0ce839f1e8e232c00d87e107160d94262818301de26c4045821b049a493ca838248849b067412683271719093695a948716fd09261fc90c6813f027c114c38b00360a7a04fcf4704761f8404f826d07160d9400d88cb1e8e0e7c13d8bcf0db203bc110879f0f4e476c3fc824922c644c486594f30452089c02a82d305aa4fac70783112a0e39dc76b8b7d1f0e0994a6c8445173d092677290d707464312077c365138d027e1cf809f119603bc7ec84fc83071f841b2845481df1f841c5836509a9027e1cf801b1e8e3a24077929d013e1a7c31691f681df00ac9f5804900c6017c0778b990aea55ec0c193b8813f1f84356839f00363d1c744826d008208ec04f87430fc21ab4136836513622f3c1fd82210f3e1ed48ed8ee522c63f54a79825f0492) (ReplayFast.packedGroup 6 0x13846684009898a46c41648c1100a2093c004864f0ca61954893911f024a4aa4121839f074e0dc488c856f0aee540425a84b313160e2425f42438b663634b27826104ca1eac8748fc904da04345244009898a46c447e85b3041e224444c889323b61ea43a88f3f043a173c004803d23f6218c13682430bb217f48838ec91fc9093e59090750cd6093cb5e42a7811e13142844001800e023c26286cd236208f455c82c90002466c89185910cd6093c4d04001859216942d982a7225241d415591db14da0e7c650948500010aae43792f3114d0a9e2d282a72146165416a82ab0f3e088401e94851fcd0aae8ed89b3294e459a153c5b3090619549798586800f023c262909f233e167c8d88509232e0b24241912528960b5444888990f9a1ea400394b4811f2d6c02882cf01f61754047839f20be41d484c82d5092e0a9c845429d8b1e4282047c2cf0baa2d6c1cf805101f60a7411e94f1011e165435f879b10de476c750964f0003000401e90672559023e0479162854f0eec11e429da1ae0b3c35f8ab903af0b3c1ba41ad812206b40eb829d28c2436a14ec29d07ba2d6c851934707f229b48d08fe704461e7c8ed87cd0556442443382fd060e44a416a82a7001a0a92155c2dd0445023e8c4808f22490a7628e81d780a24644869919516b60b3c2ea80fb230a448416a808f2c0e457c3e783bb23ca37e47b641ad812206b41648122835b024402881ad037239640eb852b047a092e1dd81e5821a2a6a0ebc21301a6521420981e503ae435c892918922f20b5423b8e1e83af075c861911f224e47c488e41d78b221ae40eb90d1219e11dc1f6854483cb084c86a9197224612dc8c3919922ee16cc32a834d05b217743e941ad812206b484f905f20ea075e35c859108a106b60d68001007a3ed47e48fe305aa001c3d692ac835b167c11087a10ea206b489290c31f92229c1cf934714da0fe43399126835b167c110879f035a167c110879f0f9a476c0eb90d705aa0b644d9918903ca458a0ebc6550dbd06b68c8866b21a5053e2cf92e304410246097914120fa053c7e686d904ca075c04890ef254e0c1c0d6911483af44d492d8540835b04bc8a0907d029e3f34111879f23b644fc04890ef2dea22e413690c50b663a2a0a7c09121de06b483e913f1e9252cc3cf91db029e17d404d812f227a10646e4901d03ae0bfc8a141d7812243bc04d81ad20fa44fc7a494b30f3e476c0a785f5025e10646e4901d052644f42f98f81049a11e4242846f227244ec25481d6829f02448778ec91046053a0d6c09121de04346e1901d035a067404d9503008e04bc5e7821720fa1b1c42f802f227a106408a96f50f0a09e423c87232271053e136840e825f04bc37d8a54825f41f404890ef01462f3c097932f044240746e186d8825f0244877824b060e44540978ab9062a44fc5e7879f0f421d4414e8637029e16ac2e7429d812243bc051913f0df60a7c8a182770cd64312125d13f20fa024487785eb014652fc62a8e31115a1b6491090c52c9e0e7ca83414f8bd618dcb99828f0ac20074947839f0732027a097c09121de053c09786ef1311053e3908f7f0c923e04abd8e45014e106a097d13f20fa02448778feb0bd6028c10b812f074a4ffc3e096f50d2e1b6400e87b312ea5c242d19131013e18fc8a1412f812243bc2f58217025e1c7c8a1412f812243bc13b90c504da1ab4051913f20fa04bca5f8e310db2222cb27879f073e476ca83840e825f02448778277218a1ab489f809121de2f3c22883072229024609782ab15e6053c83e8091203a04bc3568bcf0556450c19a91390082490c31a9114829f092c11d8091029d092e89f907d0122407448387a10ea20aac125823c812304bc048914105560df437c829c86fb44e409782ab06fa41f435691430ca6176a1bec3dd0db10a76abd91bf05390aae04886fb228104be04891410df641f489f8bcf2286295455c812f218a08f4125886f10ee19ac3d49115265e105a125d1430122450452a90c5049644e489f85b3179e229c2e7839f013e18dc03286f90de60c8c18e89d91f4654cc2598e26849f2244270944a849744fc83e8bcf066a4074164849c825f29548a1823b1e9244fc83e94b30f421d4435091310f4a220c01b8bcf0bb61e4c2b485652272174c89d839f0999024630d907d04c2166c0488fcd0db20df2048c3dd029e41f480e80410c36177c130859b043e1e7c3da91db1bf6093c1258fcd01120244086812f05562a3c0f981650a790aae1658643222904be086802b008e41f480e8041043e1e7c3e691430bc20aac89c9115025e1b1c017461ba0fa09842cd82fd0c563f3432386770c5e178489c948305a641f48a1901d112a1e7c8ed88cf029e186c89d810d056e0ef43cc45e1a0fa450c80e88950f4a220c2f0467782da191e3158fcd20fa09842cd91150c5e4074020821f0f3e476c32142dd8f4621f416e4643919e053c89d810d04760adc86283bd05aa46f2317c62b07ba3f32315d07d04461e8c43e80ab0bf2482416e461b8476053a299c6b10d6a1ae429945e194aa368224ed11508a319543358dc4882f0b2480e43d79e4e09947b943619c9647aa019c0f90066167c11087a10ea21a842d283612d3a550489b902b0026005c253872925510d8635c839f0a8e0cae2b485da81f30f54019859f0442))))) (q (q (q (ReplayFast.packedGroup 6 0x44120a5c14b029a1d5a0d6ceab090e38b20cfc09108ea1234345918d28b22b2a0a1c0911f4a4284a8589fa8277410c8c582c3233104de4fd909e80af496c09d8cf90122015c69c8137087a5be4a9d41379a7e326c925405799f207d414d8d4126321fa444487e324d61fac40587e70f121cd430e8645051a308491c92ef0b62015c69f924b05f2137471240578af616c467c953919f207d407b86ad2df2015c69e824d02a205d409b88de8277496c09d92ed013e0a6c0a1810b1ffe099c7dc924b01d21ecc6898d150c3207120a1c13b24b6027c07b8143075e421c77e88e51f4e113427392e8828704ec92d8091013e13140a18d85031b070c1d88cde8287131477e8109022212bc14689bb215504ee92d813b1cde10f4b7c84528277081404f81430276027c7dc810a8287081404f83af25ea114c8b8413badf207548b88eee825b593432041299a222da4936931a824b12ac0f3812d0b020632091cda1105a115a090c2d12a7e298c4e6411f8e6a1a8c5da411bad4a006207cc4ef142d018e2c792030c0501461dd823d00c6170496b9207047100c614b8030800302440008033000e2d6c07c919500a255048f5836d232646448d886cd213615c41fc8ab90592448432a811b0ce63f7a08dd09b1852208c7d740f987ba5a742b78051268e046c09081af036a553c45983270246501c3f7811f04fa577c07c823882435a742b78051268e34747ce81411ca23b0411c827d0516332c0388208823708ecb4e856f00a20a346308c2702363e740a08e511d8208e208dd6431dde01446308215036a23243bc813b01f33f4c09440338122000404781252c56007c2d281210772085402880330baa0504a0384990cda06d4393827d1b9900ceb15948502420efc20183b9073e085402882c9033e00cc0a190690bd606b2019d62b290a0064099859f00663f8c8cb917901f2046c94140338b3e00dc11087a10ea206fc01986a122b506feabf8df51fa9067e8b390a3233e44a47f3917d00b216c401b94b3011a1e7c617874f231a519472c849513ad050e1098b212116427c84986b9069216c42c885e324e504960488001011e04841dc83bf073e014409282c907ba050c7ba91672146467c3e291a122523f9c95894b31e4216c46c682f70f3e1e840df874f0ea2463457e8e59033a0a120a1c1250592084c09083b9077e0e7c0a18cd71642422c84f8f2721421ae435083490b6249cc4378dc70bb206b48344143824204941ee82c907720efc1cf80510286067c7ad82772dea06b42b8841f25c9070e1eb8f00835b20bc456831b1ca1067e3fa821d0f3e067c35c8d8c833f084c8ce8f7122c644948f083490caa218c50485df22f222e4882414f99be16c459591648287050c66f8f5b0b6209dcb7a916522b639847ea41438fea08743cf87cd02860454193813e828715a42d582c90286070c0a782a8828716ac2b382c90286053e169814f035e06d419088b30ef22e7c13e84f31379053e7ce823904fa0a341458ccb173e13d4104414382863dcc8509417224d050e944860910f222043e687a92946207c83a412587720494094c5d50282501c775811f0e4e23846ed84c30e221c6413e9204824b0ffc090c2cf06ea0b3c2d382150d7a43241dc83bf00a201c4141408f800208ec0008091000e46441cf8f6d011e426c01b86fb232a46c4059c32b1941023e0488001000e464c04782cf02da448400385d5230a0f247b69191213600dc445879f0f9a581c16994ad04da48847509101114a3f7a047c0910002001c8c891930b1e3db41cf91952362426c01b8aff19421e9444185ba80c7018c03783c8800f001c35684c500a202cc8d78007800e023c1cf8b5b0c45023e003839f16b6131402882a30286306a003c0070476023c09084c52d0e29a2090c4c500a2053cb4e92e5079204940388120824b5a742628215024a0f242e092e500a23e2422d8a7f295a04a413e8726825306e420f84c51f1249c41f48128829f085409284c500a2053c1e4886905463e2409f414f8ae2049426280510252050e7c484bf0e221562094c4c5024206e409481430636555c4568f5a825304ec28441219a3a04fc90f8913023e04842be88c305161d8a092c4c500a202ce2d382cf0d1e1754b43886b14d1023e26282150c462d6c1e49297059e1754864805102822134a0385c9093206e420f872708660fda003c4c5000e002637d8508800f0b24167823b000e002484f9125232e3dc432a84830ccd002611d800902e63c9a004c591059208ec00485d30a8e21cc7a08f6f110619542418db8801308eca42800911321ea4a598511111500262b488fc800f05cc7ba4001812206b4262808f0002435c86d905f0b221adc00386cd157208f416490c30caa002486c90d5090602cc2c3822129e600f41dd8e951f690026047800121b6131436690d70d6e417c55c82c92186195411e80070012120c86a4009a1ae26142c3826529e6092c7da40078002435c1d98f31074e432c032839f011e436c35b905f098a01443668ab90592001c092969d06c204a42bb8197110a2bea003c3b31e620e7c35b90d108e2053c01e81e51f69000604784c5000e000460882a705921b348d8823d001244a416a824f033e0e7c1d3916715ea090a127d12905aa193c1a98125255212548ae8243197e16e41dd91668487) (ReplayFast.packedGroup 6 0x1e947ea8883077a05fc26684a71f6a19ac2338fc881c3056c7ef803b06ae3c047d2816b1f263f8cabe803b0b4200e41ab8fe103263f9c0708fdd0df611d490484230499064e246835e81c3170c9c98fd5092a03820bfcfe700760d5c7ee81c10cad056e0b98f0100760d5c36c8fa504763f8c7da83ad2c9d00ee0008f9300763f7c0ad8fe71f4a23ac24587a511061aec33c415b8002056c7c9403b80023e4c01d8fcd28aa05ac780403b9f4a3f9c7f1817f007600047c9417f873e00047c988eb0f3e209c7e6859f0f4a220c2398fdd02fe06bc2538c6903262bdc7f241af91d61e94441859f08ce3f2450a944a832705fc0008f9311d63f343d2888318d25b5c1fc8fe1058e19e42b585cd08b905fe00089e91f2500ee01d82431fce16347ef8fcd077200ec44587a511061e7c413859508e63f74875860c82b73f340b58f0128aa05bc7ef413580be29cc4a1951d02c6187c09a80c7063a0be41698b2d03d63364120817d02b60a8418087db0fba20d43e38271266208941bf915d2ad233fa0adc241243e056c67f815102ee33ec0bf80db1582000cb4f8f1f073616f4175417f86660fca0bbc33301c659243e384ec826b341c0fa81052bd6058c0638b47026a4c6c3f5885d26ce41446ca956682c70414b01413595aa30948398b4680bf29cc116828d00be08f41fa8d7680bf09b409a905114e608b40b1828d02ee08f4a9a804b29c2056c02f8721055a50345ae825a82ef29cc1168dbb1fb229cc157904909fa4aa41a782cb2351058e539822d051a10ba09ac94320b2031c539828d1fb20c74a8e854d25361cbc0fb854d0aae492c5a1885710b62b0466c878d0efa2ffa082c069053629cc169828f1286058ca9d8135158207cc082963519f605dc5d24105820a04d467f8d0709ae0a6c56081632a760a3c4a1819320a104d60b1953b051e250c082829b209a05fc3979051253604d42a1417f853641340fc81632a7629cc147894300d20b4cb1a8d452a3a05de31080db00d20a6c31b80b118ea1ddc935881b0b6a09cc91c822500ba16dc115823f23b621bc11e8e97124639ac5444163851e250c14d816302ee54740bf8c0705f22d120bfc28f128605dc08290512536492a0bbc26d020a05dc27f8cff1a0e135c0b180ab20b201a414d951d134e352418d8db304aa095c20e801516b9058e08280690536058c6838ac119fe135c0bb872f20a22eec1788cfa82ef041467f815105362b040f9905900d229cc1479635180e356c4a18cfb165a0ccc06d86212a3a05dca5884ed0f921df42da8dad239105de6038b2d02ee05fc0be8d0119b20ab418996f50521058e82c8069053629cc82681af051e58d44a18d45185a53e406d86212a3a1ddc3bf926b02c616d4a2282250e620bac1568ce4835f0a6c82681050e5e414494d8543051e250a082c06905e20a6c082904d14e63f644a1915d044a01a46a292ef110e1f241e6877f29f202ac20f953b026b02c4a8e410594e64164ac48fd912864574112829b1a0e2b0466c81f3035e33ec08292ef20a21f243c89049180e2cb4a8e80ad02fa04d40d241af85362b046838a731fb2250c034963520a2365480f953b0327111c5d24105958245741128cfb1f4e4bbc26287c910ba563a052c0af22d101a63098069014a064cb9e40a58df6029403486110c265a4c08281af0536184c74b41af814a1b348d881af00d20a6c12783c10db22f1456a86131a8602c4121424f849e184c054424f80d202942d283f90859090e7ea8fe31f4a18fc7f340a5818e0a6c51f81050c9619243098af70db202440d780690c6e02946958e330486427a0d7c10500d206bc57b809e835f01a446585a5073e0dc4082c10500d20e7c0d78f46849732dc7ab83a71ee1076ea69800103b63c4a082c613020a01a4324864b04960f240d7424b8032197c11e8e3f0dde1bfa052c0a5230238540a380251a51041603483c5020a0a64539864914ee08f2121ce3312ae422a11cc3bd0d2e12b4188420ba14e3264774856080d3082c3138069047a29dc11c40698416189c3088243053600ac03283bd14a601a4a6686a509f9082e121861303921cec14d802b041608f403283bd00d259d44ec8fb922e20a6437784a710ca32c2105c2430c222744a66820a84870a6c015824304960eec39d80690df61bcc2c184a30c920a6431887b904b9092e12180652e3a0a6c01588490971090e147824b047a3c7c121852484970f2c11e8613053600ac1d54243abe6189c25984b884730a3ca56421d917a53d41d68fdf1f2613f423e84a71fb9075613f8f9e80a30ee402841d38b4a01c439e81d52d0e56d416d86171bee0efca3a85e703a603c44c8823c83ab01c499c41c5888a5a520daca6d01af1bec16880f101ae046c28440d7836a4d9c07880a301ee3a5437d82d10b4a17e41fc860f038a2ae43668ee3098a035c4d289a907f605a477f41c5836a4d9c07886fb05a21ab428484ff243e10ea0dac0f1035e3a5437d82d10b4a00ac06381b50c1e3b8c8a58ab92afe0fbc0df85cd213e465c8cf9125208212440d19004837f2adc51c81a6836b03c499c41af8c264ce2078c1af003e00ac37d85a5036a0efc00c83b90c1e03c40df90cd24be08f20dfc01f036a1bec00c8071005616943078ee309f506d637d82d10a1106be37d82d10c260064284414dadea)) (q (ReplayFast.packedGroup 6 0x177c301401180d230b400880638e2a3b22008c043032618dc024826500c65bd4008406784965812008c043014218dc03481c703260124132948b0f4621f433d809100223d7c046854b00ce456a046cd0322e9019e132863703920fe4303404380ce00048018043002205ac793406780860044793828f0092064c03481c70c6e0d5caa983b1114620ac10887f10fe6417c83487fd0ea239ac2e8856111720a6484585670d5a1afc20e909300ce01bc84d808d07b203e421286c48087010c801806905364e440008fbf013a0d5c20c404381be02440218193074203bc0c986370785037e84e80df00d2169c0fb8663068e5aca0fbd09d03260a6c2359093080217740778069038e18dc84c860110f221ec413875112ee38e206fc0ef032601a40e3829b0c6e428c06f809108d6424c2ee840103ee180484c82e510f1037e851804301bd07de2ee840106b61804048887b0ea239ac73185612116417c35b88c1213503be0c98069038e356c14d8637073e03bc0fb8f272ac20ec41d9846b0002426c84990030392311c2ee83f9213a428c3008879104e15b484c84a71d2215cc51441f781de0e7c71040ef815601a46ad80ef07ce422c1d3909b01a65154ae0419380d24284034819303ee02442ca86370002410c020821d1ee6515411d91a10c4a436210ec06903ee000452e419380d2464c0fb85950c6e08747b981932bfd0876034919303ee165431b823b21b21afc2d985cf032721dc3d48001032507de034863703ee464c1d686bf0ac221dc3d48c8083ef0874050829b03ee08f403283bd157907de03481f7076208ec7b941f783ee087603491650b620d5c85080a1015603bc02281c7053618dc41d895720860fe47df41f780d242840508067077a07dc1ee904283ef01a4341417f86ae0002031c04904461e843a887a310fa00f403190df0c0d04162d382c081430d5c008828f0c6e0124050840b1c6e14342ee85df21e65bd405c40a1802201a48ce8f7307620d5c043d2091c65019e03482992be65a0c082401180d2012403380a101220004025823b010e0704008829b15f500460348cdf038e05fc00841c78b2a0a72008c5b300d2452c31b85cf10de21dc3d4801103274284997904280231ff42d9820f051e01a47ad96f5073e01241328f592116424c1a4805d011a17749da80110a06113c08a8361213105fe0348cdf073e1ae458d92b0810f019c050839f00d230b4048829b009605fca70808682ff01a461680a1012205fc14c8b9e82ff1d045fa40a1851e019c1ab809f00d20e7cb8e864d0e921d1cb4080a11eb6337cb7a823b075a496c20e817f038e426a0bfc35700d20a3c7ad96f524b6019414d804904ca464cb3a904306f2123c6ae40a180d20a3c31b8049014205fc84f919d1c6e05362ee85df029a45e20bfc06701420eb4034839f06ae027cb8e864d0e921d1c039828f0c6e108c22040a180d20d5c904406780d218dc024806702fe02841ab8d472aa65b1c75e87a10ea2398c11d8ea4814302440348c2d01420efca2a82992e9a0412050c06702fe064c1e68091009601a46168073051e0a6c0158f07053204141dd830b2052375c5cf81f312d60bbc050927502a9064e04883f900d218dc0248ded1eb2165401e8e190f421d442b08e6b0d7e10140e4953c82ff019c147806900923d6c66f96f5047649640e080010b6607dc7ac406780d230b414786370092064c0bf8cdf2dea08ec0e0820f0b6626dc048800100ce07dc85090930b1e0d2c04685dd1cc621bc3fe8863276a193c2818299043a1934b408747020a0eec1df8ed321350876389834717ea0d8c08241f780d218dc2ca82651076410a0e0d2a120bd05fe034863702fe427c8ce8e370bba5bd48bc417f8382165401e8e190f461e8443e87511cc617442b3860502fd0706850858f038221ec3a88e63035d0706850922d2dea424a0c9c0690c6e01247ad81c1007a427c0c99068838307048349107220a165470c8ea71c6d07060c9909f1f8e46720c9c19321422bbc2d981af8476417a0c9c59529161e8c3d0887d0ea2489c731817f847643620add285232503ee28f823881c3017c82c4049809200ec1ab8fa50db2168411087a70ff203d40708fde81eb13ac2718e4e81c303ec0708fe300763e941ab823b1e0205ac4578f9301ea0f142e18fdd08ea3f8207acfe3009200ec7d28f0102d63e4c2d083570db208843cf87cd0e9e0bdc356850109fa1254a338fd5099a57cc7ee8e6f2c0e3f2407a82cd028103ee0708fe300763e942d083570db2012411087a70ff21e7c8ed82f70d5a3ed411e92ad136601547ea83bd01f6056c72785cd03260a6413a415b80763e942d083570db20124110879f23b60bdc7da89b31faa1f34356835909fa129c8ae8fdd1872581c1658fc881f70ef435694f5043a1734b3a84fd05360a5c8ae8cb481c355fc024cfa502b63f7c0bf8fe301c200ec07d81af009253ba0d7cfa500760de401d8357035e01a414792bb24b506be1fc803b06ae09d42ff8fe525f634aa07dc15b1fbe05fc7f18fa500760d5c36c859301c2087c02480fb02fd064e27e915d196103ee5f28689170d012601d8fe30f421d44a2f8fd50f3e1f3411d8fb5032601242e18fdd01f60b647e4419380763e4c2478fe082ff3f8c070815b1fbe3e9401d8fe70b3a01144458e690f3e) (q (ReplayFast.packedGroup 6 0xa5c042810d0db2024414d823b003a417c84f90590d5a0d141fc85171e510076042828d021a012404880070a1a315c6f18bf8800f01ac14d8007010a009c00e83f904ea04f408484e109ba3552084c0070102021458d829b06ee0434024829701ee341400d81092012028c0ad4109800e021414d8377021a0444084828d09f212bc37d89bb1eb504f60428396803b01ac003808505360a5c01393c3003a145c3558c42803b0a6c1bb8007021a021414b828d003901ae0038111116a009a00ecf5b2dea015a003c06b003a131414d8027047a1b346f48007059e0ebc639406b804e0074262828d079208f494b9087140e52b200ec29b06ee00740358f5b018700cc0b583dd217501ae11e8cf300d6007414d8377052e009c00f80c3009204f428d8d05197a1d0c77b823511e631ca09ec01f004e169408d86fb0c1e3b8a061c01f05360a5c013808d021e041c03688b51a0a268c04f86612af501ae00e829b06ee0a5c013971b1f5e3eb400f808d075e341200ec28d004e03dc00e81071f02026c25d92c300d6111411e909b1eda46445ee915f06124b5a035c28d003a041c087823d018601ac4dd40c3851a009c39c85be803b0a6c1bb828d2dea028c01380f70092070c28c815b003a4ac4abd88e5047a337c0e3895d018604b603785c10db9030e66f81c72116053c569401d85360ddc051804902b60a3418785190386590c01380f7088a08f466f85ef038e257418782592b2200747e995d9295a11148af4033969e3dca013c297004e030c14d83770f2e32d4096803302c604f41b8828d1eb65bd410b804901ee590c9438f331f7249bc13283e6827b0434909804f15e233cc05f885914ae1c8435384fd26a6019a019c12d06ae0a6c65a8797004e0a3406188cd042a00cc0a6810f020e013c09e930302ce0b4415682b10431059e10a8107021e0b2c0b382e70f5d059e4dd896e829b0214096829b06ee23341ab828d004e1e5c65a8233006600d410a80c301ee01240e18f5b19be590cb7a81c712ba4a1c799814d0596039493782652115053606188cd042a0a6c1bb828d025a009c7ad96f5196a1e5c0429643250e3ccc66f81c306ae00cc25e92b12a7e1ae43f68d371b0633dc0f481ff02ce1dc40be8176825b024414d8cb50f2e009c1bb828d018604b40b1814d042a08ec11a823303060ebc0c6952705be055caf98c27021e041c49387c3235a4a1cac48f3302560fac0cd414d851a457411e810d00363d6cb7a8efc825b021411e8085073e024414d8797004e04b4850919d1ee605aca7790430f420b3c3a889e50ac104b614d8377051a009c04283c5025a3c9c0e18261020e031479c412d85360ddc64f84c5010a0f1465a8233042a468c1cf8091051a1e5c01380c3025a01247ad964308160844b7a92871e66107496086c4825b021414d8377078a08cc10a828d021e041c0ab80c502d642ec167804d0316126c3688e59013a199407240c581360c24961916c804f028c00f80c305360ddc3cb8cb502c6000c09680c515f223947dc802724d205ac0ed40c58536007c1bb8cb502c61e5c001812d0092028c28d80c5003608ec040807d0afe37dc7dc82af148504b6046810d020e08f403689a2818715bc061801f01461694062810d047a169400f85770ade0a6c3cb8cb502c608cc1b2870502ae0e6c7dc88e52b122862062c29b06ee012465a81630036146cb699492818715c414d828d0186095c18e879681870a6c1bb85770ae63d6c087810d020e03143cb8cb5018609d45ef90bb029a04b472185a72d6a4aa404886911a5e11f493c414d86c632ba062c29b021a15dc11e814d02c61e5c65a80bf018a295c78f83a2829b0a6c086856f047a058c3cb8cb5046604b42d396b505bd04b608685a906ae034c0008de88187030c09e40f9852e037e09a90588197043426c40a183f204b2046c01f1d29018e00780892452032a014c76702a90046014801100d2337c014801100d20a3c61680631a1900a614780288087104c048402980d200448ce802900860534008909f00d2467431b949e808701a4008919d210a01a4008919d053610342038fe308d60242014d19700230a3c01480490326023431b806900223d6c021803d0c0600a40248193081a00442ef9102811b010c014804900d2071c0088f5b29161e8c43e81930c6e181a014c0290122010c05080df0c6e064c00880f9080e0114046910281f33af43d1887d0eb21c5c05c40df8e7602840398029012218dc0218ebd0f421d4414c8069038e0a6c32692670c32037c5bc8ba9153209bc731839f2e3a0d9206fc0690c9a186401480910c6e02840218ebd0f421d4483c81930f4621f41fe80730156071c14d842b104a1e0407e8a8d2686221c38b8e6307f20e7c74b40a18022010c0c9826122060a6c03481930086004401480a101a2024420c809d272247f485d40a1812206e485d889d080e123c45e87fb0f52241a014c0a10022010c0c9806905360d5c23580df04c2227400090fd202e03e40c984010bba169c03481c7053600ac31b88a12d660edc3008347004200a207cc069113a064c14d846b0086098487e84010bba0d5c00090171ab6013c07785a7038e18dc84a96b30c020d1cb89802990f2193c01490fe81df00ac4ea933525c1037e0508043032618dc854804f20c502860348c30811b) (ReplayFast.packedGroup 6 0x12404880f71e4e41a40458bcf047a558445192770ff601643ba908b016e309c0ce9672800f000c01c828d004e001c20e96f50ed60134024809101ee002c00ece83017238ca005c03900060a340138007083a5bd47ad80f71e4e050c84f4007804e000c01c876b009a006c099828d052e06ec0248091000e03dc00e83d71eb608fcb7a8057073e38cca9588a324ee424c850905f0fe21fec00580590bba1ff43ba80b721160f6ca568cdf07b201f431d84250a9204a200ec04d00720a5c0248027012203dc5cb803d003a38cc09b404d807201240138091081601342049198809b009c048829b0072012420483f90036000c0518df705c60b6c7b78d2b192a05ccb478dd31c1651643ca401b80720124013809100060134640801b0f4e1fe4037816b00aa3dd2037c003004e00e40248091009a32043d387f90036411402ac90f1b9d013600195b28037000c11e828d004e01340b5801b00390136001803905360124013809118261434719808107f24bec61b4039800608f40878107051a0a5c0138091000603dc10a8bcf003600740b5803900de0f1406f86ad016601ec02686d1005e0154459927707f2260a03dc0f7208201ec81540b3821e009c146801b052e000c03783c501be22d405e80bf013a026497f8f3b075101be10a810f020e0a34a56806f009a1b44837813e80df01bc00f8027051a006c00e816b020e02440018dcf200602042038759018a42ea037c06f051a52b4013801b042a043c08382970006037c78f95f3184e22d43e8815f0a7e0a043e18d591b9e1aac3868af303325cc2046c2c509265b2200dc01b007a52b2042c1eb0175009e0bf8003051a08f46f4808d0102021407380d303920124074816b004e02ca074c00301ee3c4c82090032aa240aa073c17f00060a3411e8de9010a023407b83f901663c4c82090032aa240aca5683b9184e3ee407480e7009e043c05f812b24e1039e07b804907f622e407340b3811a000c07b816b1ee23c9c084804926920534059410982d600741cf8003188e373c17f8f74810b02340018109009e041c08780d3017e373c042816b1ee20074793839f05fe311c7ba4085810a42ea084c081000601240e182652b61023600180f7003e028c046811b00920fe46768dcf07f605ac0d19269017503e6063930281cf03dc801904311b640da059c00301ee3c9c7b988db1ebd021676494690af20c344c6408180061a4201bc037016501f600182050226039c93d964319e60f141e592c10ade15e42e08fbc807b00f400d839f0d3e56ec7dc845f073e006c01e869f00fa142c2e0815280fb000c11e403d873e000c98083ae805b1d0c68f4023858e15ac22e4003810a01cc001801d004600b436683d500365c7c786402d804602140409541004601cc00e810d005a000c042801b2e3e106c7e08244804704340168423010a518c042800300460e5a016c02d010a01cc00e93c3003500b614d8003010a5c7c701810d005a0214001803d241101ae1d68090807b0724a4085a70d9900b600180852e3e0a5c0a48057246a000c01684c52e2d00b614b90ab00471544001d3670476008c0168085052e037c00d8111021a0a3401e8b9f0dca10ec21c8003063a01ac42192c480d74a6c27f89bf1f5900f6146810d00fa00b4042829b01ee3ee48ae9727253613fc77e839b07c65bd46fb9064805b00f4169802d26ce0a5c0118b3b00d604341ab8085000e00048a580490476457494d91912136434c2e385cb0b9a08843cf87a523b61f5411382fb24964b3c1328dd0807b0a5c086804b010a31145cf828d2a820d5c0008f5b28c60482016d3670ec9007601e8085003a0a5c146823b021a0d5c000804b01f204240169451255e515457b81211eb500b6042915d0d3e2fd43a19463010a00b2084c0851702154c5ca40f9807a01ae04280f8807b007414b8357000e00f42fc801f011a00040248f13051a3dbc66d81a3160a2cb40b492ce807b00747b8803d1eea05fc7898f2705fe3dba01ec01d051a00f40278f711ee63dbc06393031ebe01ac7fc8f27000e18ec31c801d006a163c789932f0f3e1ff43e681df0bba0d2c1068dbd1bd205940b4815d02da3d5c7a085b12abe045c43182f700b6196c152844b0a6e06143b7406b81a6201a01ecf2700923dcc07b803d04ca088c3d387731c223d7cb7a8f391c7a009e2068f6e803b0a5c013801d00d62e541468cac804f0074035828d004e32b4a284027851a00740358007004e17fc7b9801f01463ce4011831d1ede4d9c3b08cbb048214bc5824027803a01ac013809080d702140868049012208ec1468297007e514453981090d5a38cc82f8345213d007600e806b012202140868049007e04f41fc8e3304760a5c82f909f068a1ab409a413d812202140868049007e0a3411d8297021238cc67c905f213e0be41a24109800e102c08480b5029e07d409e414f829e0c9c582414fa59e04f61938b2c82132dd46f18ba480d70074048806b0212007c2a983232a390426048817b004d01ae00380270bfe3dcc00f83231c4e1a7c09a401d8122001c00e8109003e3dcc035813c829b5bd479c413d81220074084801f02f61d64793410997020a5c08490590942416434f94e101463ce4793926904be043c0368157116a0ca498e85128213001c7b9806b8bfe009e7198f26803b)))) (q (q (ReplayFast.packedGroup 6 0x6411e408180d20b6a029c32905721b8c30a860f02f61be43ec80e8806f20f4115401980d200dc09083230016006437d829d16d900de00c81f5029200dc12f823b00161bec14e828b1f5201248d880530e4240cc0638123013e0a7ca70825a80a708ec00c828b0df2002c37986fb03ea052401b8fa92362097c024829d0c1e18541048185050a031c12e40378de61be4005860f0c2a4b7453587c104f638c41458209030a0c7c089895a804b048411d8574803b4894adf401b847e2e02005c0810016006637d801c80171bec00580192cfa0124063806900161bcc04083bd00323acc16d823b04e20c8c18e8121022608542728ba109563c9200cc00b010601fc37981ff00320204005839f15ee0a3469580c7183d0066034808100160ef40768af70032219412680c70365006603482db001602041cf8af70cde11a46ce802502ca205412488ba80171bec02984b90e2201a46fb80810032046c0058121042e00c400d8036807309c4024403780d204841488323107e44ba00dcaf303b207443bc823c80170a2c03482252442020402980b709721c4408d803900322bcc0638113107e1ab4034839f098a064c00d80d904ea002c9258733063a490466e930f1665006e05b839f0072020400c811b0d5a2bcc0c9890b037613142fc8c99214e325c650820b006e16b47e28b9b003614c42cc4193872609342268b971932429c64b852d006e166208dc081003202dc02984b90e321c4403482db02360c94090822524425034294411b823600e4024411b80d202dc040801900a612e416d811b02420c8c138411b847a1c64388822d0a51014e05b80691e1e1c842f2823d24be445c12c8319115a0c8c1a0827f023600e416d83c5195a10dc2f880531a75046e034832504b208f201cc06d016e01a40688325024208f413e8ea90102034c0c9826b240e00e205bc0f10092020408d812f016e031c0e18359048902de03482db0092020408d812f0df602dc06381c2816f55846f3819f06f102c685f8a3a810301a46fb80f10df602042b882a7009246c406380a985060e4c5e980ad016d020637d86cd01e202a403486170bd21bec02480811a5637dc10f8e4d079646c41e0806501062f4c0ff8c95018e1122040c0690c2e17a46fb91b101022114903812106461422040cd43178a02c404040f1818e0342054d4850df60d5c00080a900d2169499c837301e2005c16d8af92af21b34773812114d2299c7ec8dae824708145e241198c2a0a6c10e40cb81a621fc33784132639010e0ce8226800b001430582b103460782002d137000a032c84e90a32132427c2c88da1069a194c08c8891112e224c09187870ff21d4428185051152424c0248769214208ec82f820f0b66173c43185fb0bb2077402192508197001428a8595000a44dc0658041221a222a002d137208a40fc820903b200616442a288911132209c3d4888b29de00148a5809108ae03e428290368563214484f41a38c16165435c80cba31a466c846819d0346032c02442afa5f20342080cb8d29862dc201cce751732267c1ce4003800600e2031c00300c500ae0158100855b000c85742ab800610520dfc003037d03be00180ee855300ac26842a780562542152c02b05e9036600180d88547000c22a4229805608a214fc0032a690a760158354853700ac17940ed800603b214bc00307dd0a560158c3a8367000c0d9429180060aea147c02b09610a360018fbe850b000c26442838006204a140c0030fed09ce001881c84e3000c1a8426f8006110a133c0032c7104e6001813884bf000c15b425d80062c9212dc0031ff909660018a8284af000c844425580064242127c02b2225092e0018a92848b000c19d424380563a7a120c003140508fe0018ace847300ac1c341918056064211ac02b0d7908ce00191d0845f000c6f5422b80064faa113c0032bc1089600188c68447000c57d422180562a5210fc02b135d08760158ee28433000c11742178006261a10ac003071908460018658841300ac421420580062d120ffc02b13a907e60158f9083ef000c8a941f580063a220f5c003234907a601590cc83bf000c4d541c3800642020ccc0032129065e00190288327000c1c0418d80064b820c5c02b1d0906160158a24830700ac4ff417b8056292a0bbc003272105ce01589ac82d3000c492411d800604720b3c02b032d05960018e9882c700ac4ba415f805625c20adc0032a65055e001962282a7000c55d414f805625a20a6c0032a4505260019506828700ac4a6413f8056251209ec003242104de0158940825300ac49e40d180060342090c003053d044e00182088223000c558410f80062a9a086c003155104260018aaa820f000c55a402f805600ba07bc003151d03a6015858a81cf000c55040c580062b7205fc003158902f60018ae88173000c56440b780062b62059c003155d028e0018ab68103000c56a407d80062ab203dc003150101be0018ac680bb000c561405780062b9a02ac003156500ae001802a809b17fc126403d85aa01749564039862e0a7a013c027007232f434f829518e500e60b18027864631ca00fd6f510e90076ae8850080372c8c59b400b86d23172003cc470121000e00180f7004e024401c8049009a001c051800b0b420072005c0070146007c026801b000600e414680270376) (ReplayFast.packedGroup 6 0x354b87806f02361a2405b80d500261b8418c81450d021a1c0b087391bba1b3c11e811905163c7c1b588cb0035004e08d80d52e1e1ce40158b1b0026005400b929705160aa2015c1d7016e03540158ddd28d6298206acec5023622ac0a286870d02053c1e887390e36046c34480b702c2075c11e86ff01aa04b41488319098a00ac076812303b6006a091c33d0d5a2934ab78e7b2182009c17d87d50f4a400c6ab888b0ea6416a08fc07106d5046e08d81d7016e37a208dc1450d021a1c361846f07a20482076d5812b06072c0b494272b2d02de0768ec50d1205840a086870d02053c1a383d101da00ac05b8121004e515418c95cb0236034490481951705046e2118199031a08a205bc68902c205043438681029e009c38d80ed28aa1b0c39c80b70292027c2b194fb1f36108c131929e81db421c34480090d0e5c5c0b1929702c203b402394fb027a2962076c68900121a04343971702c617641968ddd005605840768371294e5a4cb4a814107f2107c8a592b300123d6c2a7846c81db1a246ee81610012108c90483932d2a050454383cf207902de39c85832a025c7c076402b80621a2462e8161162607bc08886f10d021a1c39c80b71922051413a869526164c6c12685230fd61f8c3f48c8f101649ac44481190d2e00ac30c83d11906095c44781a10bda4c24056858f060a4a2a08cc69d2dca058a05bc0110de200c434495a5016e057c0e24031853200c2089c60f0231042631b811e81db1a1c152404b8e1e012a062c1d3001502fe455800a817b569400540bba5f2002a05cc7ff0015028612884d2810b19d434b4069873e2cfa02bc83303f1012e38d870a80775a1c0054039815e00ec9b480908033024487d90a708f62902005c6f30df2002c30786150032060c02b8039064e01a40908633001618543078057007200640f480690242021410e80190016183c30a803900ae25b4034804b1969021637a86ef0fb20a5202bc3230073002c00c803900d204840138633041100e600580190c1e18540138039071e03a402b8009010a1a04280408580160064013860f00ae185401c838f027e0e4439f82210012129c2188e6d086e0c9407484af03d20c6433883410256079c0cd80150132553a01cc01900d2009ca0581210df61cfc8df800b003200e402bc60f0c2a07a4013800900d20e14ad786fb02420a8c2ad8319064a458425c834100ae0afc1218f7d050d01fe2c4975080df08f41458ca68033002c30a80190df6183c084405780d210d421b80ec80331bcc37c8019001601a40048323063a0484079863300ae10fc2658fa280af01a4090863301e61ecc0ad8411193d012e2fc81531956096c9d184608033002c013801900d20c8c18e8327049e2cec03781a7009634c469b80b91a6634b46708b390a46133c0d5404b803201a4025833f0fd6217403f805700d22dbc4988b6480ff0cfc3f5885d003201a402b8b6a80df002c0138323064e093c03f8019010a01bc05080bf166234642919310814300642fc861d166a3d32037c5f91a6a2cdc68d806f0e5a187406e93da810b002c0138323064e093c03f80190bf21cd498c87eb0fc61fa43c887d711120214a0f8027064e0c745ac8ceb018a35f40be80ad2492069415081331b3902162fc870102e2492a03fc01900d217e405d8085023e01fc44793190c3a1fac5ea8a2317ad01fe2fc8bb1175a2ea45da84cf13e5015e03f80572dfa02f203fc0ad132e03746bf892d1b01012e39887371b45006600c800b00d21bec370860f0c2a1be410e80a106460484991811300964b5c2c1839d00fe08f2025c3c107920624025807f02ce4bfa089c00b0df6183c30a8109843a13ea050c4fb0011006600c800b0df6183c30a8323043a13dc00440198016185430786fb043a01a40908019047a089478f823304b208c421f84b901d2009c3348d9d0002534c5394053815a012201cc5010011009e029839f0df2009c37d80690072042445581d3266e0284263809e8213014c1cf8019004e00e430780d90de61be4084872b100203a2084c06900a60e7c01380390032183c3908baa80a7031c013803907f21bec02982671e7602447b488bb1c661a2c8518585213d014e013803901b2042401380390c1e036437c86fb02e6044c0348049004e00e437c811b0242014c12d411b86320a2c12041138682044a084c049052e183c0048069115650dc27a81cf04b608cc706403980d200e206cc02700d2185401cc00b045e4be401c40a180d217e405040d781a200e2013c0271156036406b800914f613f206bc0270e861574100814101ae073c7e988ab0df6155406c9451013e57cc8b8823c81432ae408480a10b9a09545c0410983522c6463280a319121cc47eb40a1814201ec08687bb01650286320888d0efe02845858c5b16fe07b41c540b798da09d40888c83294a3172013c02701b202da013c0d92be606d404f8009098a01a42fc8027021231c487b8c6a81b30364004811b09de45b41ab812282370364097800b023655ec4c4828e825f002c1fc80d902360e7c55c82b11c6604bc091c00101ad046e08d80690dde168c00482350dea07541b740d98df6036208dc5a3001201a411a8e4481b30e7c00480d902360fe400584f525f22ae406882712afd046e0488e3320ea428c82f89a1213d036628e8008816f)) (q (ReplayFast.packedGroup 6 0xc61ee8f68801f000c007809102663da404f908b0b621bec85083a111bd003e0019485001a42840e3909b213a12140079463213a424c84d839f0776422c88d886f0e9e00c484c8663006a1254923946a806b48ec0d74031880223a2007d6a700070f7484f90a3001e0244001909b0d6e400c245859104be0eec845911b10e6220c33c400fa13e0d5c007839f29b6008e0329148801f0f7480190a30926427c1588f6906bd00360019455001a0d5c0008034801b05fc001945501a6104c006903702d63d7a006c00302da034c027814d00460834623839f02ba51542099485069600347b98f711eae3d042cd85dd0ea616c4aaf87a90f3a1ab4327865d270e3dac97f8327033211a2006c00302da008c0bf8c47073e013c0ae80d307f25214055803d001e003408a8031038e222c6b0879f0f421d3c3fe875103e6010caaf8dfd28ce39ac2148427092a1cb471a927d237240ec9da8505207d010e8158117223100f601e816b205500f61a5820d290a02ac02c8031038e222c790955f0f3e07cc3a7874d00b6519c044809301fe0544113877b0a1e067441a8e051d764234a14403182d64102011c17f00065154ad94005864a3cea001c3570002001482290a300820014011948501a6104c8be83f9009e00c409e8277000500c685191a10bba48f40984023800a034c209917d208a52148d090a30082013c3a9879f0f4e476c3fe87870046022404a8063044e442489b81b71f02000c13c89050e46049407784648047001486d94852342034c209917d0bba466c1fc83db07b21414212918d072a032c8b39129007a467a002c3570002034c209804f290a0014011889d213a40fc09e809b000609e40ce8e5d120a047473a918701de04a43e54023800a034c209804f290a008c85d90372006410c09e809b000609dc13c820d201e241408e8e7501de04a43e5903b05ae16cc3054023800a034c20983f9009e521424880310fea23ac3cf87a50ffa220c011804322f604ec8ce40438922059c02088eb0f4e1e1c031884f0f3e1ff413082c70bfa193c021819d027a066426090fc80871e147d985388047124402088eb0f4e1e1c03187a511061e7c3fe82c30326462c75685dd07b6008c33c83d90a0e187429940318922034c20983f923ea424c2ee8031213215b428288291022212c1ed85390112010a018d09f01a647d4209804f029a12440b390930bba0d2c2cb807125fe19bc1098b210056485c44888630b8a36441938ab8800b034c262800520064274248909f00e24904018832310a22ae2002c0d308260fe4a4287f5000a06540c4819b206e425c906419b80820b1c2b58130832b1fd4821917b2332467424888950f3e1e943fe88830277059c76586790cfa078c39686af0ad6194489385350cde187415e4005a90a04ec069841307f206240c985dd0262355c1df8004832740dc1619172831345dc81f85dd008204c20c2d05b216a46d472e91aa830705b443a868500fd06060488e332b6505ee39e885282f347e4083404d809a059a0bac6f3174101be05d80d080230044037402580220092053c011014d000e008800282e3004415640c5802203120b4c011037d059e008827482cb0044148416380221e5a0b0c01108b1057e008825882b7004412b414b8022092a0a2c011046504fe0088224826f004410c412f80220842096c011247d04860088e70821b004462140fd802254a2079c011163103a60088c52815f004460240a38022028a052c0111939022e0088d7480ff04fc2fb80e880f304dc1744077814a055a03ac09b056651a202ec0c7174e01741c980d100a5007630f80db066607ecab3801d284e3bfcb6f807f10aa218403a807724d64a2c2da85df011602bc0c0807903f902be19884811bf2052c3d8407981b605f40bc88be807300e403c8c63015e569455c40af80f202bc631407980f2137462e407980f204340088c65018e2c2c62e80fd18c614b406e812d01e503f607e8ab9015f0044632803918ba01e42128027021a02bcb4380710242024420c84ef08ea0f347178c5e815f317408680c7161631640578531299205040688f9681fb00e427a80c72992050481e403998ae31740638b0b00f20044632810d01da2ae42e6803925b2318a01cc10d01fa315c0768ab900f20044632872d0b9a02ac01c8425004e03740388421079a06f207ec0fd0243031ca64880c81fb03f462b8c5d018e04340088c65091e03b455c85cd0282410207ec0fd007201c404840fd98ba031c585810d0022319403c80dd18c61ccc29693f48073315c62e80c71616043401c8c5881e71ccc9fa407980f203b40864079802231940868ab90e5a03cc62b8121188a07cc03c84eb1fb22dfc62f8151025e50a407e878b113e05d4360847f18b903f6086877d01fa02b40638b0a825f043403c883710621df442a80fd2a9202b463192f9161504b60568b7e82432ae40088c65021a175c5fb40f38022316c6228121014f18cc079822d281a481c0ad80a71ca63924910412b80220482091c0ed1571046e00881a68233034402440ed818e004c07681190aa6046c12791a682370344024863d072602b45cb4119818e0ca437180d700261ce414786fc81db004cabd40d580261b3201cc359007102de0098739048d01be03d8b19284e2c0a015c00b00370ffc009c0b70236) (q (ReplayFast.packedGroup 6 0x21743bf80c70652404c00a801709aa5bf402a8dbf1909005e007803920264fec3f5880b263a0f3400b852d022202b40ad401780f603cc9848b10802b003c01c80c720264fec3f5885d0652005498f80d6802b003c01c873709aa5bf42968c8e801f00540078107064a2c5c0f68b8d02f20cf4052935b1071005601c810705f2048a007c28b180500260048071000e108c20c809d286e073497c88ab001e05eca7d816d10ea488400f4009ad0e003c97c8141004e00640048031012200544bc8118802b00c400c80090096482400b801b002a003c97c8e43260a22ac1359058809700c400792f90282009c00c800901a202340484031803600340248019001e4be44558076802f009c00c8015073e0d64048811f06da07242b9801700d223142344027855e4be412280488037006c97c800900320344904401b801e4be40a08009002641c427884f5002a0d9c0e4846300d2158c81d4019a86e081c007801901da01f200cc00f286e081c1e94015802a00b4b4340158e7a15740e788ab03ea4be40079663001200541ff92b9297a063c1768c44802b004cb52875a8013006400a800f00121cf405f8027047604ac79a8fa9240e502c37085f501f5006639e800f017e157401380b92b4a02043798165014e502c3198e8c802b1cf4007855d03a2009c00a8013098e55ec21f4015801e02fc09591c70479003e003873d0aba073cb4388ab003200c497c80d1001e094c2778015241254ec095801b0d0a1a341e8809f095a11ba00dc24d002a1bf4a5e809f1e5a2194025810a802b5a941b681c9257252f400b904e801f5a1c00d84fd11561cf42ae81d100be006c00c92f901a20734b438031001e4ae4a5e8015029607ac02440158296042a007c31d01a21a14346946b002a09341c9805d001e022c0548d6f19d21cd42938268802b48248f183b9025605c400a818b07a20fc403f405f8036006497c80d12d0e22ac018837b00be00b402480a9001e18f492d83b91a9e211c937405f803613f4b4340198e7a22ac0389687286e106421181d1013a006400984f509e252f495583b5087e3754095401980e21064211809d286e0744b4388ab0e7a4be479d819929f6200c031805f0d0a1a3447b82390031018e018968700e2108c97c8199083213bc04e88ab0e7a0c7403186850d1a127c90f86f100da021404f813480db053ca734063915601c421192f91e76066439e805fa97a4ae437e82d102964b5202dc66f2e260b42018c73d25f222ac374855d03a200c418e92a70556034483883e502e20a52018c73d0aba07340a396870dd222ac018800720e20c741678013254e016c277802d07c248242528b6280b7001c39e855d0dd20c74953968720e2004c01881cd028e13f446284a724123d6c04f8bb6806301c4018400381223b64001824c80b33da402c805f2c9e016a02fd0030912426a02dc23b201e5c548694059a08212248c8400380063ca202bc041004600b484d8041805a46c4016803b073e015c0208059035a3b648a74059ac2e3284b278f3f0ad208ec3d290111392438a020c057005a0e7c1dd91952322457c81e80410c7d015e02b816f005a00ec3fa86cd00b22ae4191823b077641141cf812b04da40ac80787ab0c7d01660b7904080af05bc822802d0d9a2ae4168803b0fea0e7c02b80591db2409202ccab9005a00ec1cf8e65204e08ec80685b32c9e363475187ab04c209b403a901480af00b401d85a90d9a2ae416892d11a42020c11d915d10fe16bc74082b50255010e0c88312807f38ac35f9706807b058c82a810c8063001c211402d806200b41fc83bf073e00d67198090806300b41fc83bd077e0e7c048800321161b645e78035035d00b601680bf077e02440788049007e0ef41cf8d47047600c41ae87fb0f5200f4286908b006a417a01ecc81214100c61df9208805b03c41de83bf073e001c11d812b281600f4018805d05f200b201ec091009200f427a802a807b046c5b18109032e49840aa4037864a0342018c3f900623d6cb3e829280630fe4759925b013648aa016c09100921b6466f8345038100660068419013a00642c086850cc60fdca1e96ab0651006600683c5002604ac1e8868f02da0c9c37886f7031a0394042400f85f20172003c0bf0256001c05e800f240e029c03680490176096a007c0c5000e02f405c839f025602448b6800f1c6600640168003047900b620d85e90092009c05d831d0c2a3fbc02b825a803302f4037805d00920be405d80a8801f02e41fc806f010205d469540078df600ec003812b00161be4062855d03a20064007802d1baa155406f402d8256001c01d80c50176002c37c855d03a2006400785f9281604bc01683f903be0462016c12b2816009c003803b018a002c37c855d03a2006400781350eba044c5df4019825608ec9838fa90512027c013862d00bd003e005809f1baa129c2aa801902b1001e01d812b2442002c003874302561bec2f58149006e00b40b9862928160362003c12b2442052471883070df613f401b862914f5000e003800f077a422c001800d179e02441cf80310476417c01a86fb0742428201ad09f0b62237c1ae87f123b60bdc4d9400fa136003c011c16f2005003ea478002800f079484f90030046003c801823b20be001c84f908b006a123c84e403585ee14ea003c0070005) (ReplayFast.packedGroup 6 0x440038005000e000c0004007801a001c00f951c800f001c00f8009001a046c2e68bb5025a246c9254003805a00ea000c005005a035400081571bae002400c8014800300140018005010608ec09580010012003c16482cf0b52006c005400f8012020c02b82cb001608dc03c80eb0529002e5cf81530032031c58e40018002001401683572136023c0114005803a0012003c001213d001611e800f2dc60012000c001001d001600b802680030c8c0028001047a005c0104005800208f41918144800700b406a4001801e0024003817f0476001c000802d000600141cf800b0122011471989c32e0e00fcb274003804a0004016839f0026002c11d80910006320471987a7005e1fe4534952f01ea13748ae8cd4804b00040168025000d00060058013000e08ac09c8065013e021c0004025859e1b32009c3f900260e7c719802d011e001a009c007045601941fc800106ae00a2003c3230056009402083bb005a0e7c095826d281600c400980092a5e555c53480fd0e6a12549ef800702a6118413289ee8063009401583bb025609b411d802d22be434c8c8903d1dca16546d3932e80570094015802d00760e7c0488c811db238cc3d387f9005e03d402c402f9c565c04b3e9174805700941cf83f90069009600480248053027c7194025804a4f0c0128091064e0344024802b038602a4122835909be0c8c0068d84804b0c8c006812b004a01cc111829f00c2502c1c1802b023604240cb80291ba1009612f800b0845006601780ad002e002c0ce8025002204ac00c8083297a09bc024402580a6005c0ce823d00221bc4023818d02da086c02194fb012e03441948161004a0a52017c011001b00340954027828a2e7a00ec01d005a08f40a28021973e007e004802a800f001c00b90d92aee459200ec02d0031006e11b80791b763be2006c0270516006c356802f04da001c00b800d003e2b7c2e686b9006200cc01e801b0d5a001c56f85cd002e1ae4018803300420b3c7ca80cf022e0074856890321c100760038f95019e426c00b8265003900ce16581628063001c19c91a104ca02c2010c02120ed007e0068017047a00bc00f801b0d7e1aeca318030801b097c013802f075e009c01780f904be481c0068067009e09e404d8281136a39d2018c0071ad242da017c28b00361ab407040278012527400dc00900350086003912d04ca3f2a00fc00700d6337a00dc02b003500767e589091f6d00360038d0d00663d6c1d883b3012200347d7401b8032006c12f80c7003a0c74007401d809202a400382028037001c12f8f5a803308f400bc009002e09dc09583190cfd005e0058f5b003200dc00c8017004d0066003812b04ee08ec0614017802e528400b800d290a006418c855f0cfe006c11d801d2e1e041490f8a691f5d00762d3800d295a2ef200dc28b0033013c00b801d0256057c09b81450476230c11882771636013c0a685a7001a52141e3818300a206dc0608142802f08ec00e80190256057c09b8145027e08c413b8021033a06e473a801f024e005c387801b001a00bc003801f0bee16a44af8865049a013483d80a1030a22bc01c402f81920304017401b800e006a010c3dd0042003406883f90476006409f815f003a268c0c040218032051400e80210332007c01889db11ea013c02d86ed01dd00c63668cb080431b340a28c4480330074018809700320344113802080733d440b590268063001400f834106860c64145803103ce0b844788f1a806306c40688099044e009e00e8021817e106200fc2d1001d0076003823b003a22e485d88b902d600ca00ec8b9000e3d6c04e817680372084181826113310066190800e802f0cdc00740118646003e004800f00222e1a007c00f00221482007c00f00562ae2007c019001e136c00883f90d5a0cbc0088933126e03dc0078017003a2dc200cc0190d5a00446eb4019833a003c2968017002203dc138828b0201005e008811a802b031c8b44011801e007c3998011033a00541a1800b0632009c00b8019021e05f401c807d07be006c9968247006239b40108f1501565c940884039802a0c6400c810f003e00440ce800f03ee2022018c00f0016006c55c84db0221006600b800f001602dc55c84e90032003c008801f262214b4a1385ec802f005418c800f003e1ccc0088039021e01540be86db2dfa21543eb9373002d009e00a8319003e004400780310516009a01cd3110a5a4b2a013c039004e02ca01cc733007202b498880dd285a148c3bb8c4f019a300201cc10f00aa039cb7e80e3019a2152018c015063200441a1800b006202ac05680b504e602cc087801b048e0064073812126520f349c44031802a0c6400780110686002c01880b3021e006c55c801901ce038c066875e8063003c00f8011262214b4018885b0efa50b46414031801e004400f800b016e2ae400a83192b7e0a2c01386bf0205009e625936d17f9007e008800f002a0a2c05780a301b606740b481f118ea1ddc18c80cd01d100661458014802f0a2c0734011802a0044192807a8023005c00c80150686002c008801b8026091a008c015001e006c145801080372ae400784db162500661928014802f00541928015063203cc58a8b09030e0a2c5814015801e00e439b93fb0fd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35359 : (runProg 6 (evenMask 217) (s35359,get4 s35359 0) p35359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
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
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h26 h28 h40 h76 h82 h84 h86 h88 h92 h94 h104 h106 h110 h116 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7045 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),Z4536,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1932,(R Z5426 u26 26),Z1932,Z1932⟩,⟨(R Z2774 u62 62),Z6134,(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R u84 Z179 84),Z3817,(R Z7252 u82 82),(R u84 Z179 84)⟩,⟨(R u88 Z1165 88),(R Z4754 u26 26),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2147,(R Z5557 u26 26),Z2147,Z2147⟩,⟨(R u126 Z2992 126),(R Z6558 u116 116),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4132,(R (R Z7469 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1468 u30 30),(R Z5086 u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5712,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3233 63),(R (R Z6724 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4352,(R Z7815 u116 116),(R u15 Z630 15)⟩,⟨Z1789,(R (R Z5330 u26 26) u86 86),Z1789,Z1789⟩,⟨(R u113 Z2534 113),Z5832,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R Z6875 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3684,Z7132,(R u65 Z26 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4580,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1975 u110 110),Z5464,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 Z2826 63),(R Z6198 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u65 Z233 65)⟩,⟨Z1235,(R Z4799 u26 26),Z1235,Z1235⟩,⟨Z2211,(R Z5584 u26 26),Z2211,Z2211⟩,⟨(R u127 Z3056 127),Z6608,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4170,(R (R Z7613 u40 40) u104 104),(R u65 Z437 65)⟩,⟨(R u94 Z1538 94),(R Z5120 u106 106),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2350,(R Z5732 u106 106),Z2350,Z2350⟩,⟨(R u127 Z3257 127),(R Z6749 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z686,(R Z4402 u26 26),(R (R Z7832 u40 40) u104 104),Z686⟩,⟨Z1820,(R Z5352 u86 86),Z1820,Z1820⟩,⟨(R u49 Z2551 49),Z5864,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R Z6907 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R (R (R Z7155 u40 40) u104 104) u116 116),(R u1 Z43 1)⟩,⟨Z1025,Z4628,Z1025,Z1025⟩,⟨Z2029,(R Z5517 u26 26),Z2029,Z2029⟩,⟨(R (R Z2882 u24 24) u40 40),Z6314,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z282,Z3992,Z7305,Z282⟩,⟨Z1283,Z4849,Z1283,Z1283⟩,⟨Z2240,(R Z5618 u106 106),Z2240,Z2240⟩,⟨Z3092,(R (R (R Z6640 u40 40) u104 104) u110 110),Z3092,Z3092⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4268 u86 86),(R (R Z7752 u40 40) u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5150 u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5758,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z6811 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4448,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5378 u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2636 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3531,Z6941,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R Z7183 u82 82),(R u65 Z116 65)⟩,⟨Z1083,Z4676,Z1083,Z1083⟩,⟨Z2128,(R Z5537 u26 26),Z2128,Z2128⟩,⟨(R u113 Z2943 113),Z6426,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4024 u106 106),Z7390,(R u15 Z317 15)⟩,⟨Z1381,(R Z4885 u106 106),Z1381,Z1381⟩,⟨(R u12 Z2257 12),Z5660,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6674 u110 110),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4314 u26 26),(R (R (R Z7778 u40 40) u104 104) u110 110),(R Z562 u76 76)⟩,⟨Z1737,(R Z5175 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2509 49),(R Z5797 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3341,Z6857,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z752 79),Z4498,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1900,(R (R Z5399 u86 86) u106 106),Z1900,Z1900⟩,⟨(R u49 Z2717 49),Z6070,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3613,(R (R (R Z7018 u40 40) u104 104) u110 110),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3654,(R (R Z7050 u82 82) u116 116),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),Z4544,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1942,Z5432,Z1942,Z1942⟩,⟨(R Z2778 u62 62),(R (R Z6143 u40 40) u104 104),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨Z194,Z3829,(R Z7256 u82 82),Z194⟩,⟨Z1181,Z4764,Z1181,Z1181⟩,⟨Z2151,(R Z5563 u26 26),Z2151,Z2151⟩,⟨(R u126 Z3004 126),Z6568,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u88 Z385 88),Z4142,(R (R Z7473 u40 40) u104 104),(R u88 Z385 88)⟩,⟨(R u94 Z1479 94),(R Z5103 u26 26),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2304,Z5717,Z2304,Z2304⟩,⟨(R u63 Z3241 63),Z6729,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4362,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u79 Z645 79)⟩,⟨Z1798,(R (R Z5334 u26 26) u86 86),Z1798,Z1798⟩,⟨(R u113 Z2538 113),(R Z5840 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R Z6882 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,Z7136,(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z4593 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1990,Z5482,Z1990,Z1990⟩,⟨(R u127 Z2841 127),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z3881,(R (R Z7283 u82 82) u110 110),Z244⟩,⟨(R Z1259 u26 26),(R Z4815 u26 26),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2218,Z5594,Z2218,Z2218⟩,⟨(R u127 Z3063 127),Z6624,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4180,(R (R Z7617 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5129,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2357,(R Z5736 u106 106),Z2357,Z2357⟩,⟨(R u127 Z3261 127),(R Z6759 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4410 u26 26),(R Z7839 u110 110),(R Z694 u30 30)⟩,⟨Z1827,(R Z5365 u86 86),Z1827,Z1827⟩,⟨(R (R Z2593 u82 82) u116 116),Z5958,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3496,(R Z6912 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R Z7159 u110 110),(R u65 Z63 65)⟩,⟨Z1044,Z4636,Z1044,Z1044⟩,⟨Z2095,(R Z5522 u26 26),Z2095,Z2095⟩,⟨(R u88 Z2889 88),(R (R Z6324 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z291,Z4000,Z7361,Z291⟩,⟨(R u94 Z1320 94),Z4856,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2244,Z5628,Z2244,Z2244⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R (R Z6644 u40 40) u104 104) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z512,(R Z4276 u86 86),Z7757,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5157,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5769 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R (R Z6841 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4462,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5383 u86 86) u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2658,(R Z6014 u110 110),Z2658,Z2658⟩,⟨Z3542,(R (R Z6964 u40 40) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u65 Z127 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4686,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2134 u106 106),(R Z5542 u26 26),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),Z6442,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4032,(R (R Z7416 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R Z1388 u92 92),Z4898,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u12 Z2261 12),Z5678,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u127 Z3164 127),(R Z6696 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u28 (R u12 Z577 12) 28),Z4324,Z7782,(R u28 (R u12 Z577 12) 28)⟩,⟨Z1757,Z5185,Z1757,Z1757⟩,⟨(R u49 Z2515 49),Z5803,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,Z6861,Z3357,Z3357⟩⟩,⟨⟨Z758,Z4506,Z758,Z758⟩,⟨Z1907,(R Z5405 u86 86),Z1907,Z1907⟩,⟨(R u113 Z2732 113),Z6078,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,(R Z7024 u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,Z7063,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4558,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1956,Z5441,Z1956,Z1956⟩,⟨(R u126 Z2790 126),(R Z6154 u110 110),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R u1 Z211 1),Z3842,(R Z7263 u82 82),(R u1 Z211 1)⟩,⟨(R u88 Z1216 88),(R Z4786 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2155,(R (R Z5568 u26 26) u106 106),Z2155,Z2155⟩,⟨Z3018,(R (R Z6576 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z396 88),Z4150,(R Z7485 u110 110),(R u88 Z396 88)⟩,⟨Z1491,(R Z5107 u26 26),Z1491,Z1491⟩,⟨Z2339,Z5721,Z2339,Z2339⟩,⟨(R u127 Z3249 127),Z6740,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4374 u26 26),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u79 Z656 79)⟩,⟨Z1809,(R (R Z5338 u26 26) u86 86),Z1809,Z1809⟩,⟨(R u49 Z2543 49),(R Z5845 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,Z6891,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7141 u110 110),Z35⟩,⟨(R u84 Z950 84),Z4604,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2015,(R Z5492 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R (R Z6220 u82 82) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z263,Z3886,(R (R Z7288 u82 82) u110 110),Z263⟩,⟨Z1265,(R (R Z4819 u26 26) u106 106),Z1265,Z1265⟩,⟨Z2225,(R Z5601 u106 106),Z2225,Z2225⟩,⟨(R u28 Z3075 28),(R (R Z6631 u40 40) u104 104),(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨Z455,(R Z4256 u86 86),(R (R Z7734 u40 40) u104 104),Z455⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5140,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2366,Z5744,Z2366,Z2366⟩,⟨(R u63 Z3271 63),(R (R Z6772 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4426,(R Z7846 u116 116),(R u94 Z705 94)⟩,⟨Z1834,(R Z5369 u86 86),Z1834,Z1834⟩,⟨(R u49 Z2597 49),Z5970,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R Z6916 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R Z7164 u116 116),(R u65 Z70 65)⟩,⟨Z1063,(R Z4652 u106 106),Z1063,Z1063⟩,⟨Z2104,(R Z5528 u26 26),Z2104,Z2104⟩,⟨(R u49 Z2917 49),Z6344,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z297 u86 86),Z4008,(R (R Z7377 u40 40) u104 104),(R Z297 u86 86)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4861 u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u12 Z2249 12),(R Z5636 u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z6648 u40 40) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4290 u86 86),Z7761,(R u15 (R u12 Z519 12) 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5161,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2476 u40 40),Z5775,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3320,Z6846,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),Z4476,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,(R Z5387 u86 86),Z1885,Z1885⟩,⟨(R Z2670 u20 20),Z6030,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3560,(R Z6997 u110 110),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R (R Z7199 u82 82) u116 116),Z139⟩,⟨(R Z1151 u24 24),Z4700,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2139,(R Z5547 u26 26),Z2139,Z2139⟩,⟨Z2961,(R (R Z6542 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z4040,Z7448,(R u79 Z344 79)⟩,⟨Z1393,(R Z5075 u86 86),Z1393,Z1393⟩,⟨Z2274,(R Z5690 u106 106),Z2274,Z2274⟩,⟨(R u126 (R u94 Z3210 94) 126),Z6713,(R u126 (R u94 Z3210 94) 126),(R u126 (R u94 Z3210 94) 126)⟩⟩,⟨⟨(R u28 (R u12 Z582 12) 28),Z4332,(R Z7794 u116 116),(R u28 (R u12 Z582 12) 28)⟩,⟨(R Z1762 u106 106),(R (R Z5313 u26 26) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2526 113),Z5811,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R (R (R Z6866 u40 40) u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z762 15),Z4518,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R Z5413 u86 86),Z1919,Z1919⟩,⟨(R u113 Z2743 113),Z6094,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,Z7030,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7077,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4568,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5457 u106 106),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2806,Z6166,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),Z3849,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4791 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2197,(R Z5577 u26 26),Z2197,Z2197⟩,⟨(R u127 Z3045 127),Z6598,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4160,(R (R Z7598 u40 40) u104 104),(R u1 Z415 1)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5112 u26 26),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2344 u110 110),Z5727,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3253 127),(R Z6744 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4386 u26 26),(R (R (R Z7828 u40 40) u104 104) u110 110),(R u79 Z660 79)⟩,⟨Z1814,(R (R Z5345 u86 86) u106 106),Z1814,Z1814⟩,⟨(R u49 Z2547 49),Z5853,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,(R Z6898 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R Z7149 u116 116),(R u1 Z39 1)⟩,⟨Z969,Z4612,Z969,Z969⟩,⟨(R Z2024 u104 104),(R Z5511 u26 26),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,(R (R Z6266 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨Z270,Z3978,(R Z7292 u82 82),Z270⟩,⟨Z1274,(R Z4824 u26 26),Z1274,Z1274⟩,⟨Z2235,(R Z5610 u106 106),Z2235,Z2235⟩,⟨(R u28 Z3086 28),(R (R Z6636 u40 40) u104 104),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4260 u26 26) u86 86),(R (R Z7748 u40 40) u104 104),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5145,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2373 u62 62),Z5753,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z6786 u40 40) u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4440,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1846,(R Z5374 u86 86),Z1846,Z1846⟩,⟨(R u113 Z2632 113),Z5994,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,Z6933,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z7169 u110 110),(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),(R Z4660 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2109,(R Z5533 u26 26),Z2109,Z2109⟩,⟨(R u49 Z2929 49),Z6414,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4016,(R (R Z7381 u40 40) u104 104),(R u15 Z302 15)⟩,⟨(R u28 Z1349 28),Z4874,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2253,Z5653,Z2253,Z2253⟩,⟨(R u63 Z3139 63),Z6656,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4300 u86 86),(R Z7767 u116 116),(R u79 Z551 79)⟩,⟨Z1723,Z5168,Z1723,Z1723⟩,⟨(R (R Z2501 u104 104) u110 110),Z5786,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3326,Z6851,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R Z4488 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R Z5394 u86 86),Z1894,Z1894⟩,⟨Z2700,Z6050,Z2700,Z2700⟩,⟨Z3591,Z7007,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3810,(R Z7248 u82 82),(R u12 Z159 12)⟩,⟨(R u88 Z1158 88),Z4714,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2143,(R Z5553 u26 26),Z2143,Z2143⟩,⟨(R (R Z2988 u26 26) u62 62),Z6548,(R (R Z2988 u26 26) u62 62),(R (R Z2988 u26 26) u62 62)⟩⟩,⟨⟨Z364,(R Z4126 u86 86),(R Z7458 u116 116),Z364⟩,⟨(R u28 (R u12 Z1413 12) 28),(R (R Z5081 u86 86) u106 106),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5708,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u126 (R u94 Z3218 94) 126),Z6718,(R u126 (R u94 Z3218 94) 126),(R u126 (R u94 Z3218 94) 126)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4342 u106 106),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u15 Z619 15)⟩,⟨Z1783,(R Z5319 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2530 113),(R Z5819 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,(R Z6870 u110 110),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z766 15),(R Z4526 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,(R Z5421 u26 26),Z1924,Z1924⟩,⟨Z2753,Z6110,Z2753,Z2753⟩,⟨Z3639,(R Z7034 u116 116),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R (R (R Z7046 u40 40) u82 82) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4538,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1933,(R Z5427 u26 26),Z1933,Z1933⟩,⟨(R Z2775 u62 62),Z6138,(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨(R u84 Z183 84),Z3823,(R (R Z7253 u82 82) u110 110),(R u84 Z183 84)⟩,⟨Z1167,Z4758,Z1167,Z1167⟩,⟨Z2148,(R (R Z5559 u26 26) u106 106),Z2148,Z2148⟩,⟨Z2995,Z6562,Z2995,Z2995⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4134 u26 26),(R (R (R Z7470 u40 40) u104 104) u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),(R Z5088 u26 26),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z5713,Z2295,Z2295⟩,⟨(R u63 Z3234 63),Z6726,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4354,(R Z7816 u116 116),(R u15 Z631 15)⟩,⟨Z1791,(R (R Z5331 u26 26) u86 86),Z1791,Z1791⟩,⟨(R u113 Z2535 113),Z5835,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z6876,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,(R Z7133 u110 110),(R u65 Z27 65)⟩,⟨(R Z889 u26 26),Z4584,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5466 u106 106),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u127 Z2834 127),(R Z6202 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z237 65)⟩,⟨Z1247,Z4803,Z1247,Z1247⟩,⟨Z2212,Z5587,Z2212,Z2212⟩,⟨(R u127 Z3057 127),(R Z6616 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R (R (R Z7614 u40 40) u104 104) u110 110),(R u65 Z440 65)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5123,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2352,(R Z5733 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3258 127),(R Z6754 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z689,(R Z4404 u26 26),(R Z7833 u110 110),Z689⟩,⟨Z1821,(R Z5360 u86 86),Z1821,Z1821⟩,⟨(R u113 Z2572 113),Z5869,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3491,(R Z6908 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R (R Z7156 u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z1027,Z4630,Z1027,Z1027⟩,⟨Z2083,(R Z5518 u26 26),Z2083,Z2083⟩,⟨(R (R Z2883 u24 24) u40 40),Z6318,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z284,(R Z3994 u26 26),(R (R Z7325 u40 40) u104 104),Z284⟩,⟨Z1285,Z4850,Z1285,Z1285⟩,⟨Z2241,Z5619,Z2241,Z2241⟩,⟨Z3100,(R (R (R Z6641 u40 40) u104 104) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4270 u86 86),(R (R Z7753 u40 40) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5153,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5759,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),(R Z6815 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4452,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1866 u104 104),(R Z5379 u86 86),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2645 u116 116),(R (R Z6004 u40 40) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3536,(R Z6942 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R Z7189 u82 82),(R u65 Z117 65)⟩,⟨Z1086,Z4678,Z1086,Z1086⟩,⟨(R Z2130 u106 106),(R Z5538 u26 26),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6434 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4026,Z7391,(R u15 Z320 15)⟩,⟨Z1382,(R Z4886 u106 106),Z1382,Z1382⟩,⟨(R u12 Z2258 12),Z5661,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6688,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4316 u26 26),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u12 Z567 12)⟩,⟨Z1750,(R Z5176 u106 106),Z1750,Z1750⟩,⟨(R u49 Z2510 49),(R Z5798 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,Z6858,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z753 79),Z4500,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1901,(R (R Z5400 u86 86) u106 106),Z1901,Z1901⟩,⟨(R u49 Z2719 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3658,(R Z7051 u82 82),(R u1 Z8 1)⟩,⟨Z811,Z4546,Z811,Z811⟩,⟨Z1943,Z5435,Z1943,Z1943⟩,⟨(R Z2779 u62 62),(R (R Z6144 u40 40) u104 104),(R Z2779 u62 62),(R Z2779 u62 62)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4766,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2152,(R Z5564 u26 26),Z2152,Z2152⟩,⟨Z3006,Z6570,Z3006,Z3006⟩⟩,⟨⟨Z390,Z4144,(R Z7479 u110 110),Z390⟩,⟨(R u94 Z1480 94),(R Z5104 u26 26),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2318,(R Z5718 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3244 63),(R Z6731 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4364,(R (R Z7821 u40 40) u104 104),(R u79 Z646 79)⟩,⟨Z1799,(R (R Z5335 u26 26) u86 86),Z1799,Z1799⟩,⟨(R u113 Z2540 113),(R Z5841 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3436,Z6883,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R (R Z7138 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z4596 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1998 u40 40),Z5483,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2846 127),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z3882,(R (R Z7284 u82 82) u116 116),Z247⟩,⟨(R Z1260 u26 26),(R Z4816 u26 26),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2219,Z5598,Z2219,Z2219⟩,⟨Z3068,Z6626,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),Z4182,(R Z7624 u116 116),(R u65 Z449 65)⟩,⟨Z1553,(R Z5131 u106 106),Z1553,Z1553⟩,⟨Z2359,Z5739,Z2359,Z2359⟩,⟨(R u127 Z3263 127),(R (R Z6761 u82 82) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4412 u26 26),(R Z7840 u116 116),(R Z695 u30 30)⟩,⟨Z1828,(R (R Z5366 u86 86) u106 106),Z1828,Z1828⟩,⟨Z2594,Z5959,Z2594,Z2594⟩,⟨Z3498,(R (R Z6913 u82 82) u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,Z7161,(R u65 Z65 65)⟩,⟨Z1045,Z4638,Z1045,Z1045⟩,⟨Z2096,(R Z5524 u26 26),Z2096,Z2096⟩,⟨(R u88 Z2900 88),(R Z6334 u110 110),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z294 u86 86),Z4002,(R (R Z7363 u40 40) u104 104),(R Z294 u86 86)⟩,⟨(R u94 Z1321 94),Z4857,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u12 Z2246 12),Z5630,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3120 u92 92),(R (R Z6645 u40 40) u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4278 u86 86),Z7758,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5770 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),Z6842,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4470,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5384 u86 86),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2659,(R Z6018 u116 116),Z2659,Z2659⟩,⟨Z3543,Z6966,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7196 u82 82),(R u65 Z128 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4688,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2135,(R Z5543 u26 26),Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z6446,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4034,Z7421,(R u79 Z340 79)⟩,⟨(R Z1389 u92 92),Z4899,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u12 Z2262 12),Z5683,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u127 Z3165 127),(R Z6702 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4326,(R Z7787 u110 110),(R u28 (R u12 Z579 12) 28)⟩,⟨(R Z1759 u106 106),Z5187,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2518 49),Z5805,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,(R (R Z6863 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4508,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1911,(R Z5406 u86 86),Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6082,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R Z7027 u110 110),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,Z7067,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4560,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1957,Z5446,Z1957,Z1957⟩,⟨(R u126 Z2793 126),(R Z6155 u110 110),(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨(R u1 Z212 1),Z3843,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u1 Z212 1)⟩,⟨(R u88 Z1217 88),(R Z4788 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2156,(R (R Z5569 u26 26) u106 106),Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R Z6586 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4152,(R Z7486 u116 116),(R Z401 u104 104)⟩,⟨Z1499,(R (R Z5108 u26 26) u106 106),Z1499,Z1499⟩,⟨Z2340,Z5722,Z2340,Z2340⟩,⟨(R u127 Z3250 127),(R (R Z6741 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4376 u26 26),(R (R Z7825 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1810,(R Z5341 u86 86),Z1810,Z1810⟩,⟨(R u49 Z2544 49),(R Z5847 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R (R Z6894 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R Z7142 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z951 84),Z4606,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2016,Z5504,Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R (R Z6222 u82 82) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z264,Z3895,(R (R Z7289 u82 82) u110 110),Z264⟩,⟨Z1267,(R Z4821 u26 26),Z1267,Z1267⟩,⟨Z2229,Z5604,Z2229,Z2229⟩,⟨(R u28 Z3080 28),(R (R Z6632 u40 40) u104 104),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z459,(R (R Z4257 u26 26) u86 86),Z7736,Z459⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5141 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2369 u62 62),Z5747,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u63 Z3272 63),Z6780,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z708,Z4428,(R Z7847 u116 116),Z708⟩,⟨Z1838,(R Z5370 u86 86),Z1838,Z1838⟩,⟨(R u49 Z2598 49),Z5978,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,Z6917,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3756,Z7165,(R Z87 u82 82)⟩,⟨Z1065,(R Z4654 u106 106),Z1065,Z1065⟩,⟨Z2105,(R Z5529 u26 26),Z2105,Z2105⟩,⟨(R u49 Z2920 49),Z6346,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z298 u86 86),Z4010,(R (R Z7378 u40 40) u104 104),(R Z298 u86 86)⟩,⟨Z1341,Z4863,Z1341,Z1341⟩,⟨Z2250,Z5643,Z2250,Z2250⟩,⟨Z3124,(R (R Z6650 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z524 15),(R Z4294 u86 86),Z7762,(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5162,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2477,Z5777,Z2477,Z2477⟩,⟨Z3321,Z6847,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z745 79),Z4478,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,(R Z5388 u86 86),Z1886,Z1886⟩,⟨(R Z2671 u20 20),(R Z6034 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3561,Z6999,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z141,Z3797,(R Z7200 u82 82),Z141⟩,⟨(R Z1153 u24 24),Z4704,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2140,(R Z5548 u26 26),Z2140,Z2140⟩,⟨Z2965,(R (R Z6543 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z4042,(R Z7450 u116 116),(R u79 Z346 79)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5077 u86 86),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2276,Z5700,Z2276,Z2276⟩,⟨(R u126 (R u94 Z3212 94) 126),(R Z6714 u82 82),(R u126 (R u94 Z3212 94) 126),(R u126 (R u94 Z3212 94) 126)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4334,(R (R Z7797 u40 40) u104 104),(R u28 (R u12 Z585 12) 28)⟩,⟨(R Z1763 u106 106),(R Z5316 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2527 113),Z5812,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R (R Z6867 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4520,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1920,(R Z5415 u86 86),Z1920,Z1920⟩,⟨(R u113 Z2744 113),Z6096,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R (R Z7031 u110 110) u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7080,(R u65 Z23 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4572,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5460,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u63 Z2808 63),(R Z6182 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4792 u86 86) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2198,(R Z5579 u26 26),Z2198,Z2198⟩,⟨(R u127 Z3049 127),(R (R Z6602 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4162 u106 106),Z7600,(R u1 Z424 1)⟩,⟨(R u94 Z1532 94),(R Z5113 u26 26),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2345 u110 110),Z5728,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3254 127),(R Z6745 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,(R Z4392 u26 26),(R (R (R Z7829 u40 40) u104 104) u110 110),Z669⟩,⟨Z1815,(R Z5348 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2548 49),Z5855,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,Z6899,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R (R Z7152 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4616,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2025 u104 104),(R Z5512 u26 26),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2870,(R (R Z6267 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z272,(R Z3986 u86 86),Z7294,Z272⟩,⟨Z1277,Z4827,Z1277,Z1277⟩,⟨Z2236,Z5613,Z2236,Z2236⟩,⟨(R u28 Z3087 28),(R (R (R Z6637 u40 40) u104 104) u110 110),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨Z491,(R Z4262 u86 86),(R (R Z7749 u40 40) u104 104),Z491⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5146,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2401,(R Z5754 u106 106),Z2401,Z2401⟩,⟨(R u127 (R u126 Z3292 126) 127),Z6788,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4442 u106 106),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1848,(R (R Z5375 u86 86) u106 106),Z1848,Z1848⟩,⟨(R u113 Z2633 113),Z5998,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,Z6936,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R Z7170 u116 116),(R u1 Z101 1)⟩,⟨(R Z1074 u86 86),(R Z4662 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2121,(R Z5534 u26 26),Z2121,Z2121⟩,⟨(R u49 Z2930 49),Z6418,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R (R Z7382 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1355,Z4878,Z1355,Z1355⟩,⟨Z2254,Z5654,Z2254,Z2254⟩,⟨(R u63 Z3140 63),(R Z6660 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4302 u86 86),(R (R Z7769 u40 40) u104 104),(R u79 Z555 79)⟩,⟨Z1733,(R Z5172 u106 106),Z1733,Z1733⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z5789 u106 106),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3327,(R Z6852 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),Z4492,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,(R Z5395 u86 86),Z1896,Z1896⟩,⟨(R u49 Z2705 49),Z6062,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3593,(R (R Z7009 u40 40) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3811,(R Z7249 u82 82),(R Z164 u20 20)⟩,⟨(R u88 Z1159 88),Z4716,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2144,(R Z5554 u26 26),Z2144,Z2144⟩,⟨(R Z2989 u26 26),Z6550,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4127 u86 86),Z7459,(R Z374 u24 24)⟩,⟨(R u28 (R (R Z1416 u20 20) u26 26) 28),(R Z5082 u86 86),(R u28 (R (R Z1416 u20 20) u26 26) 28),(R u28 (R (R Z1416 u20 20) u26 26) 28)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5709,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u126 (R u94 Z3221 94) 126),Z6721,(R u126 (R u94 Z3221 94) 126),(R u126 (R u94 Z3221 94) 126)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4344 u106 106),(R (R Z7801 u40 40) u104 104),(R u15 Z620 15)⟩,⟨Z1786,(R Z5325 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2531 113),Z5826,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,Z6872,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z767 15),(R Z4528 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,(R Z5422 u26 26),Z1929,Z1929⟩,⟨Z2756,Z6118,Z2756,Z2756⟩,⟨Z3641,(R Z7035 u116 116),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R Z7048 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4540,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1934,(R Z5428 u26 26),Z1934,Z1934⟩,⟨Z2776,(R (R Z6141 u40 40) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u84 Z186 84),Z3826,(R (R Z7254 u82 82) u116 116),(R u84 Z186 84)⟩,⟨Z1168,Z4759,Z1168,Z1168⟩,⟨Z2149,(R Z5561 u26 26),Z2149,Z2149⟩,⟨(R u126 Z2998 126),Z6564,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z380,(R Z4136 u26 26),(R (R (R Z7471 u40 40) u104 104) u116 116),Z380⟩,⟨(R Z1471 u30 30),Z5092,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2300,Z5714,Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R Z6727 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4356,(R (R Z7818 u40 40) u104 104),(R u15 Z632 15)⟩,⟨Z1796,(R (R Z5332 u26 26) u86 86),Z1796,Z1796⟩,⟨(R u113 Z2536 113),(R Z5838 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R Z6880 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3688,(R Z7134 u116 116),(R u65 Z28 65)⟩,⟨Z917,Z4590,Z917,Z917⟩,⟨Z1977,Z5471,Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R Z6204 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R (R Z7279 u82 82) u110 110),(R u65 Z238 65)⟩,⟨(R Z1256 u26 26),(R Z4813 u26 26),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2214,Z5588,Z2214,Z2214⟩,⟨(R u127 Z3061 127),(R Z6618 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4174,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u65 Z441 65)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5125,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2353,(R Z5734 u106 106),Z2353,Z2353⟩,⟨(R u127 Z3259 127),(R Z6755 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4406 u26 26),Z7835,(R Z692 u30 30)⟩,⟨Z1822,(R Z5363 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2573 113),(R (R Z5927 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R (R Z7157 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z1032,Z4632,Z1032,Z1032⟩,⟨Z2084,(R Z5519 u26 26),Z2084,Z2084⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6322 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z286,(R Z3996 u26 26),(R (R Z7355 u40 40) u104 104),Z286⟩,⟨Z1286,Z4851,Z1286,Z1286⟩,⟨Z2242,Z5621,Z2242,Z2242⟩,⟨Z3109,(R (R (R Z6642 u40 40) u104 104) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z510 u106 106),(R Z4272 u86 86),Z7754,(R Z510 u106 106)⟩,⟨Z1659,Z5154,Z1659,Z1659⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5766,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),Z6816,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4456,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5380 u86 86),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2652,Z6006,Z2652,Z2652⟩,⟨Z3538,(R Z6943 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R Z7192 u82 82),(R u65 Z118 65)⟩,⟨Z1095,Z4680,Z1095,Z1095⟩,⟨(R Z2131 u106 106),(R Z5539 u26 26),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),(R Z6438 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4028,Z7413,(R u79 Z328 79)⟩,⟨Z1383,Z4894,Z1383,Z1383⟩,⟨Z2259,Z5670,Z2259,Z2259⟩,⟨(R u127 Z3162 127),(R (R Z6690 u110 110) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4320,(R (R Z7780 u40 40) u104 104),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1751,Z5180,Z1751,Z1751⟩,⟨(R u49 Z2511 49),(R Z5799 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z6859 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),Z4502,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1905,(R (R Z5401 u86 86) u106 106),Z1905,Z1905⟩,⟨(R u113 Z2727 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,(R (R Z7020 u40 40) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,Z7058,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4548,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1944,(R Z5436 u106 106),Z1944,Z1944⟩,⟨(R u126 Z2781 126),Z6146,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u1 Z201 1),Z3831,(R Z7260 u82 82),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4784 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2153,(R (R Z5566 u26 26) u106 106),Z2153,Z2153⟩,⟨(R u126 Z3009 126),(R (R Z6574 u40 40) u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u88 Z391 88),Z4146,Z7481,(R u88 Z391 88)⟩,⟨(R u94 Z1481 94),(R Z5105 u26 26),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2319,Z5719,Z2319,Z2319⟩,⟨(R u63 Z3247 63),Z6733,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4370 u26 26),(R (R Z7822 u40 40) u104 104),(R u79 Z647 79)⟩,⟨Z1800,(R (R Z5336 u26 26) u86 86),Z1800,Z1800⟩,⟨Z2541,(R Z5843 u106 106),Z2541,Z2541⟩,⟨Z3452,(R Z6884 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,Z7139,(R u65 Z32 65)⟩,⟨(R u84 Z948 84),Z4600,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2001 u40 40),(R Z5489 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),(R Z6210 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z261,Z3884,(R Z7285 u82 82),Z261⟩,⟨Z1262,(R Z4817 u26 26),Z1262,Z1262⟩,⟨Z2223,Z5599,Z2223,Z2223⟩,⟨Z3071,(R (R Z6629 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),Z4184,Z7625,(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5138,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2361,Z5740,Z2361,Z2361⟩,⟨(R u63 Z3269 63),(R Z6762 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,Z4422,(R (R Z7843 u110 110) u116 116),Z702⟩,⟨Z1832,(R Z5367 u86 86),Z1832,Z1832⟩,⟨(R u49 Z2595 49),(R Z5962 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3500,(R (R Z6914 u82 82) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,Z7162,(R u65 Z66 65)⟩,⟨Z1046,Z4640,Z1046,Z1046⟩,⟨Z2099,(R (R Z5525 u26 26) u106 106),Z2099,Z2099⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6338 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z295,Z4004,Z7365,Z295⟩,⟨Z1324,Z4859,Z1324,Z1324⟩,⟨Z2247,(R Z5632 u106 106),Z2247,Z2247⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z6646 u40 40) u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4280 u86 86),(R Z7759 u110 110),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5159,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2454,(R Z5771 u106 106),Z2454,Z2454⟩,⟨Z3317,Z6843,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4472,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z5385 u86 86),Z1871,Z1871⟩,⟨Z2664,Z6022,Z2664,Z2664⟩,⟨Z3553,(R (R Z6994 u40 40) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R Z7197 u82 82),(R u65 Z129 65)⟩,⟨Z1129,Z4694,Z1129,Z1129⟩,⟨Z2137,(R (R Z5544 u26 26) u106 106),Z2137,Z2137⟩,⟨(R u113 Z2956 113),Z6534,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4036,Z7444,(R u79 Z341 79)⟩,⟨(R Z1390 u92 92),(R Z5073 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2263,(R Z5688 u106 106),Z2263,Z2263⟩,⟨(R u127 Z3166 127),(R Z6706 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u12 Z580 12),Z4328,(R Z7788 u116 116),(R u12 Z580 12)⟩,⟨(R Z1760 u106 106),Z5188,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2524 49),Z5807,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R (R Z6864 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z760 15),Z4514,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R Z5409 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2738 113),(R Z6086 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,(R Z7028 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,Z7072,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4561 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1960,Z5454,Z1960,Z1960⟩,⟨(R u126 Z2796 126),(R Z6158 u116 116),(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨(R u1 Z213 1),Z3847,(R (R Z7268 u82 82) u110 110),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R Z4789 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,(R (R Z5570 u26 26) u106 106),Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z6588 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4154,(R (R Z7590 u40 40) u104 104),Z406⟩,⟨(R u94 Z1527 94),(R Z5110 u26 26),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2342 u110 110),Z5723,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3251 127),Z6742,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4378 u26 26),(R (R Z7826 u40 40) u104 104),(R u79 Z658 79)⟩,⟨Z1812,(R Z5342 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2545 49),(R Z5848 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,Z6896,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,Z7143,(R u1 Z37 1)⟩,⟨(R u84 Z952 84),Z4608,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2019,Z5506,Z2019,Z2019⟩,⟨Z2855,(R Z6230 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z267,Z3915,(R (R Z7290 u82 82) u116 116),Z267⟩,⟨Z1268,(R Z4822 u26 26),Z1268,Z1268⟩,⟨Z2230,Z5605,Z2230,Z2230⟩,⟨(R u28 Z3084 28),(R (R Z6634 u40 40) u104 104),(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4258 u26 26) u86 86),(R (R Z7741 u40 40) u104 104),(R u12 Z472 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5143,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2370,Z5748,Z2370,Z2370⟩,⟨(R u63 Z3273 63),Z6783,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4432,(R Z7852 u116 116),(R u94 Z709 94)⟩,⟨(R Z1840 u40 40),(R Z5371 u86 86),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2609 49),Z5979,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,(R (R Z6925 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7166,Z88⟩,⟨(R Z1070 u86 86),(R Z4656 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2107,(R Z5530 u26 26),Z2107,Z2107⟩,⟨(R u49 Z2921 49),Z6410,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z299 u86 86),Z4012,(R (R (R Z7379 u40 40) u104 104) u110 110),(R Z299 u86 86)⟩,⟨(R u28 Z1343 28),Z4866,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u12 Z2251 12),Z5648,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 Z3136 63),(R (R Z6651 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4296 u86 86),(R Z7765 u110 110),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5163,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2478 u40 40),Z5783,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3324,Z6848,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4482,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,(R Z5392 u86 86),Z1892,Z1892⟩,⟨(R Z2672 u20 20),Z6042,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3585,(R (R Z7002 u40 40) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3799,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u12 Z146 12)⟩,⟨(R Z1154 u24 24),Z4710,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2141,(R Z5549 u26 26),Z2141,Z2141⟩,⟨(R Z2986 u62 62),(R (R Z6544 u40 40) u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z349,Z4044,Z7451,Z349⟩,⟨(R u28 Z1401 28),(R Z5078 u86 86),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2285,Z5703,Z2285,Z2285⟩,⟨(R u126 Z3214 126),Z6715,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u12 Z587 12),Z4336,(R (R Z7798 u40 40) u104 104),(R u12 Z587 12)⟩,⟨Z1765,(R Z5317 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2528 113),Z5814,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R (R Z6868 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4522,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1922,(R Z5418 u26 26),Z1922,Z1922⟩,⟨(R u113 Z2745 113),Z6098,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,(R Z7032 u110 110),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R (R Z7130 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4576,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z1973 u104 104),Z5461,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6194 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R u65 Z227 65)⟩,⟨(R u88 Z1228 88),(R Z4796 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2203,(R Z5581 u26 26),Z2203,Z2203⟩,⟨(R u127 Z3050 127),(R (R Z6603 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4164 u106 106),(R (R Z7605 u40 40) u104 104),(R u1 Z426 1)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5116,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2347,Z5729,Z2347,Z2347⟩,⟨(R u127 Z3255 127),Z6746,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,(R (R Z4396 u26 26) u106 106),(R (R (R Z7830 u40 40) u104 104) u116 116),Z671⟩,⟨Z1817,(R Z5349 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2549 49),Z5858,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,(R Z6902 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R (R Z7153 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R Z4622 u106 106),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨(R Z2027 u104 104),(R (R Z5514 u26 26) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2880 u40 40),Z6298,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z275,(R Z3988 u86 86),Z7297,Z275⟩,⟨Z1280,Z4836,Z1280,Z1280⟩,⟨Z2237,Z5614,Z2237,Z2237⟩,⟨(R u28 Z3089 28),(R (R (R Z6638 u40 40) u104 104) u110 110),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4264 u86 86),(R (R (R Z7750 u40 40) u104 104) u110 110),(R Z506 u76 76)⟩,⟨Z1606,Z5148,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5755,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6790 u116 116),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4444 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1853,(R Z5376 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2634 113),(R (R Z6001 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3527,Z6937,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z7173 u82 82),(R u1 Z104 1)⟩,⟨Z1075,(R Z4664 u106 106),Z1075,Z1075⟩,⟨Z2122,(R (R Z5535 u26 26) u106 106),Z2122,Z2122⟩,⟨(R u49 Z2932 49),(R (R Z6422 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4020,Z7383,(R u15 Z309 15)⟩,⟨Z1356,Z4879,Z1356,Z1356⟩,⟨(R u12 Z2255 12),(R Z5656 u106 106),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6670,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4306 u86 86),(R (R Z7776 u40 40) u104 104),(R u79 Z556 79)⟩,⟨Z1735,(R Z5173 u106 106),Z1735,Z1735⟩,⟨(R (R Z2504 u104 104) u110 110),Z5792,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3328,(R Z6853 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),Z4494,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,(R (R Z5397 u86 86) u106 106),Z1897,Z1897⟩,⟨(R u49 Z2706 49),Z6064,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3594,(R (R Z7016 u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3813,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u84 Z173 84)⟩,⟨(R u88 Z1161 88),Z4724,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2145,(R Z5555 u26 26),Z2145,Z2145⟩,⟨(R (R Z2990 u26 26) u62 62),(R Z6555 u110 110),(R (R Z2990 u26 26) u62 62),(R (R Z2990 u26 26) u62 62)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4128 u86 86),(R (R Z7461 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1447,(R Z5084 u86 86),Z1447,Z1447⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5710 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u126 (R Z3224 u110 110) 126),Z6722,(R u126 (R Z3224 u110 110) 126),(R u126 (R Z3224 u110 110) 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4348,(R (R Z7802 u40 40) u104 104),(R u15 Z621 15)⟩,⟨Z1787,(R (R Z5327 u26 26) u86 86),Z1787,Z1787⟩,⟨(R u113 Z2532 113),Z5828,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z6873,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z768 15),Z4532,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,(R Z5423 u26 26),Z1930,Z1930⟩,⟨Z2757,Z6130,Z2757,Z2757⟩,⟨Z3642,(R Z7038 u82 82),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R (R Z7049 u82 82) u110 110),(R u1 Z6 1)⟩,⟨(R u79 Z794 79),Z4542,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1941,(R Z5429 u26 26),Z1941,Z1941⟩,⟨(R Z2777 u62 62),(R (R Z6142 u40 40) u104 104),(R Z2777 u62 62),(R Z2777 u62 62)⟩⟩,⟨⟨(R Z189 u76 76),Z3828,(R Z7255 u82 82),(R Z189 u76 76)⟩,⟨Z1171,(R Z4761 u106 106),Z1171,Z1171⟩,⟨Z2150,(R Z5562 u26 26),Z2150,Z2150⟩,⟨(R u126 Z3002 126),Z6566,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u88 Z382 88),Z4140,(R (R Z7472 u40 40) u104 104),(R u88 Z382 88)⟩,⟨(R u94 Z1478 94),Z5093,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2303,Z5715,Z2303,Z2303⟩,⟨(R u63 Z3238 63),(R Z6728 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4360,(R (R (R Z7819 u40 40) u104 104) u110 110),(R u15 Z634 15)⟩,⟨Z1797,(R (R (R Z5333 u26 26) u86 86) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2537 113),(R Z5839 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z6881 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,Z7135,(R u65 Z29 65)⟩,⟨(R Z939 u20 20),Z4592,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1989,Z5477,Z1989,Z1989⟩,⟨(R u127 Z2840 127),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R Z7282 u82 82),(R u65 Z239 65)⟩,⟨(R Z1257 u26 26),(R Z4814 u26 26),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2217,(R Z5591 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3062 127),Z6622,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4178,(R (R Z7616 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5128,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2355,(R Z5735 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3260 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z693,(R Z4408 u26 26),Z7836,Z693⟩,⟨Z1826,(R Z5364 u86 86),Z1826,Z1826⟩,⟨(R u113 Z2575 113),Z5954,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,(R Z6911 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7158,(R u65 Z62 65)⟩,⟨Z1038,Z4634,Z1038,Z1038⟩,⟨Z2087,(R Z5521 u26 26),Z2087,Z2087⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6323 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z288,Z3998,Z7357,Z288⟩,⟨Z1287,Z4855,Z1287,Z1287⟩,⟨Z2243,Z5623,Z2243,Z2243⟩,⟨(R Z3118 u116 116),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4274 u86 86),(R Z7755 u110 110),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5155,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5768 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z6839,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4460,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1868 u116 116),(R Z5382 u86 86),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2653,Z6010,Z2653,Z2653⟩,⟨Z3540,Z6944,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R Z7193 u82 82),(R u65 Z126 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4684,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2133 u106 106),(R Z5540 u26 26),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),(R Z6439 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4030,Z7414,(R u79 Z331 79)⟩,⟨Z1387,Z4895,Z1387,Z1387⟩,⟨(R u12 Z2260 12),(R Z5673 u106 106),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u127 Z3163 127),(R Z6694 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4322,(R (R Z7781 u40 40) u104 104),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1754,Z5183,Z1754,Z1754⟩,⟨(R u49 Z2514 49),(R Z5800 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,(R Z6860 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z757 79),Z4504,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1906,(R Z5404 u86 86),Z1906,Z1906⟩,⟨(R u113 Z2731 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,(R (R Z7021 u40 40) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R (R Z7061 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4554,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1947 u40 40),Z5439,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u126 Z2787 126),Z6150,(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨(R u1 Z207 1),Z3832,(R (R Z7262 u82 82) u116 116),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4785 u26 26) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2154,(R (R Z5567 u26 26) u106 106),Z2154,Z2154⟩,⟨(R Z3015 u106 106),(R (R Z6575 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z393 88),Z4148,(R Z7484 u110 110),(R u88 Z393 88)⟩,⟨(R u94 Z1482 94),(R Z5106 u26 26),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2338,Z5720,Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z6739,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4372 u26 26),(R (R (R Z7823 u40 40) u104 104) u110 110),(R u79 Z648 79)⟩,⟨Z1808,(R (R Z5337 u26 26) u86 86),Z1808,Z1808⟩,⟨(R u49 Z2542 49),(R Z5844 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3455,Z6886,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,Z7140,(R u65 Z34 65)⟩,⟨(R u84 Z949 84),Z4602,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2002 u40 40),(R Z5490 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z6218 u82 82) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z262,Z3885,(R Z7286 u82 82),Z262⟩,⟨Z1264,(R Z4818 u26 26),Z1264,Z1264⟩,⟨Z2224,Z5600,Z2224,Z2224⟩,⟨Z3073,(R (R Z6630 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z452 65),(R Z4254 u86 86),Z7733,(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5139,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2363,Z5743,Z2363,Z2363⟩,⟨(R u63 Z3270 63),Z6764,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4424,(R Z7845 u110 110),(R u94 Z703 94)⟩,⟨Z1833,(R Z5368 u86 86),Z1833,Z1833⟩,⟨(R u49 Z2596 49),Z5967,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3501,(R Z6915 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3747,(R Z7163 u110 110),(R u65 Z68 65)⟩,⟨Z1048,Z4644,Z1048,Z1048⟩,⟨Z2102,(R Z5527 u26 26),Z2102,Z2102⟩,⟨Z2912,Z6342,Z2912,Z2912⟩⟩,⟨⟨(R Z296 u86 86),Z4006,(R (R Z7370 u40 40) u104 104),(R Z296 u86 86)⟩,⟨(R u94 Z1333 94),Z4860,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2248,(R Z5635 u106 106),Z2248,Z2248⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z6647 u40 40) u104 104),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4282 u86 86),(R Z7760 u116 116),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2475 u40 40),(R Z5772 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3318,(R Z6844 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),Z4474,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,(R Z5386 u86 86),Z1873,Z1873⟩,⟨(R Z2669 u20 20),Z6026,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3555,Z6996,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R (R Z7198 u82 82) u110 110),(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),Z4696,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2138,(R Z5546 u26 26),Z2138,Z2138⟩,⟨(R u113 Z2958 113),Z6540,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4038,(R (R Z7446 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R Z1392 u92 92),(R (R Z5074 u26 26) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2273,(R Z5689 u106 106),Z2273,Z2273⟩,⟨(R u126 Z3208 126),Z6710,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4330,Z7789,(R u28 (R u12 Z581 12) 28)⟩,⟨Z1761,Z5190,Z1761,Z1761⟩,⟨(R u113 Z2525 113),Z5809,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,(R (R (R Z6865 u40 40) u104 104) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z761 15),Z4516,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,(R Z5412 u86 86),Z1918,Z1918⟩,⟨(R u113 Z2739 113),(R Z6090 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,Z7029,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R (R Z7075 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4564 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1969,Z5455,Z1969,Z1969⟩,⟨(R Z2802 u86 86),(R Z6159 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R Z7270 u82 82),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4790 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2191,(R Z5573 u26 26),Z2191,Z2191⟩,⟨(R u63 Z3037 63),(R Z6590 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4158,Z7592,(R u1 Z414 1)⟩,⟨(R u94 Z1529 94),(R Z5111 u26 26),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2343 u110 110),(R Z5725 u106 106),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3252 127),Z6743,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4384 u26 26),(R (R (R (R Z7827 u40 40) u104 104) u110 110) u116 116),(R u79 Z659 79)⟩,⟨Z1813,(R Z5343 u86 86),Z1813,Z1813⟩,⟨(R u49 Z2546 49),(R Z5850 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,(R Z6897 u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R (R Z7145 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z961,Z4610,Z961,Z961⟩,⟨Z2022,(R Z5510 u26 26),Z2022,Z2022⟩,⟨Z2859,Z6235,Z2859,Z2859⟩⟩,⟨⟨Z269,Z3954,(R (R Z7291 u82 82) u116 116),Z269⟩,⟨Z1273,(R Z4823 u26 26),Z1273,Z1273⟩,⟨Z2231,Z5608,Z2231,Z2231⟩,⟨Z3085,(R (R Z6635 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4259 u26 26) u86 86),Z7742,(R u12 Z474 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5144,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2372 u62 62),Z5750,(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨(R u63 Z3274 63),Z6784,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4436,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1843 u40 40),(R Z5373 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2610 49),Z5990,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,Z6927,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R (R Z7167 u110 110) u116 116),(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),(R Z4658 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2108,(R Z5532 u26 26),Z2108,Z2108⟩,⟨(R u49 Z2927 49),Z6411,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z300,Z4014,(R (R (R Z7380 u40 40) u104 104) u116 116),Z300⟩,⟨(R u28 Z1344 28),(R Z4869 u106 106),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u12 Z2252 12),Z5650,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u63 Z3137 63),(R (R Z6652 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4298 u86 86),(R Z7766 u116 116),(R u79 Z550 79)⟩,⟨Z1712,(R Z5165 u106 106),Z1712,Z1712⟩,⟨(R Z2479 u40 40),Z5784,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3325,(R (R Z6849 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),Z4484,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R Z5393 u86 86),Z1893,Z1893⟩,⟨(R Z2673 u20 20),Z6043,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3589,Z7004,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3800,(R Z7222 u82 82),(R u12 Z152 12)⟩,⟨(R u88 Z1156 88),Z4712,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2142,(R (R Z5552 u26 26) u106 106),Z2142,Z2142⟩,⟨(R (R Z2987 u26 26) u62 62),Z6546,(R (R Z2987 u26 26) u62 62),(R (R Z2987 u26 26) u62 62)⟩⟩,⟨⟨Z353,(R Z4125 u86 86),(R (R Z7454 u40 40) u104 104),Z353⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5080 u86 86),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R Z2289 u106 106),Z5705,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 (R u94 Z3216 94) 126),Z6716,(R u126 (R u94 Z3216 94) 126),(R u126 (R u94 Z3216 94) 126)⟩⟩,⟨⟨Z618,Z4340,(R (R (R Z7799 u40 40) u104 104) u110 110),Z618⟩,⟨Z1770,(R Z5318 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2529 113),(R Z5818 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,Z6869,Z3392,Z3392⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4524,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1923,(R Z5420 u26 26),Z1923,Z1923⟩,⟨Z2750,(R Z6102 u82 82),Z2750,Z2750⟩,⟨Z3637,(R Z7033 u110 110),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,Z7131,(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z4578,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5462,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u63 Z2815 63),(R Z6196 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u65 Z232 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4797 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2204,(R Z5582 u26 26),Z2204,Z2204⟩,⟨(R u127 Z3051 127),(R (R Z6604 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R (R Z7612 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5118,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2349,Z5730,Z2349,Z2349⟩,⟨(R u127 Z3256 127),Z6747,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z680,(R Z4400 u26 26),(R (R (R Z7831 u40 40) u104 104) u116 116),Z680⟩,⟨Z1818,(R Z5350 u86 86),Z1818,Z1818⟩,⟨(R u49 Z2550 49),Z5863,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R Z6904 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R (R (R Z7154 u40 40) u104 104) u110 110),(R u1 Z42 1)⟩,⟨Z1023,(R Z4624 u106 106),Z1023,Z1023⟩,⟨(R Z2028 u104 104),(R Z5515 u26 26),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2881 u24 24),Z6299,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z277,Z3990,Z7298,Z277⟩,⟨Z1282,Z4839,Z1282,Z1282⟩,⟨Z2238,Z5615,Z2238,Z2238⟩,⟨(R u28 Z3091 28),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4266 u86 86),(R (R (R Z7751 u40 40) u104 104) u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5149,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5757,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6791,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4446,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1859,(R Z5377 u86 86),Z1859,Z1859⟩,⟨(R u113 Z2635 113),(R (R Z6002 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3528,(R (R Z6939 u40 40) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u65 Z115 65)⟩,⟨Z1082,(R Z4668 u106 106),Z1082,Z1082⟩,⟨Z2125,(R Z5536 u26 26),Z2125,Z2125⟩,⟨(R u113 Z2940 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4022 u106 106),(R Z7389 u116 116),(R u15 Z314 15)⟩,⟨Z1361,(R Z4884 u106 106),Z1361,Z1361⟩,⟨Z2256,Z5659,Z2256,Z2256⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6672,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4308 u86 86),(R (R Z7777 u40 40) u104 104),(R u79 Z557 79)⟩,⟨Z1736,(R Z5174 u106 106),Z1736,Z1736⟩,⟨(R Z2505 u104 104),(R Z5796 u106 106),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3335,(R (R Z6856 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z751 79),Z4496,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1899,(R (R Z5398 u86 86) u106 106),Z1899,Z1899⟩,⟨(R u49 Z2707 49),Z6066,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R (R Z7017 u40 40) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3816,(R Z7251 u82 82),(R u84 Z177 84)⟩,⟨(R u88 Z1162 88),(R Z4752 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2146,(R Z5556 u26 26),Z2146,Z2146⟩,⟨(R (R Z2991 u26 26) u62 62),(R Z6556 u110 110),(R (R Z2991 u26 26) u62 62),(R (R Z2991 u26 26) u62 62)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4130,(R (R Z7468 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1466,(R Z5085 u86 86),Z1466,Z1466⟩,⟨(R Z2293 u76 76),Z5711,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3232 63),Z6723,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4350,(R Z7805 u116 116),(R u15 Z622 15)⟩,⟨Z1788,(R (R Z5329 u26 26) u86 86),Z1788,Z1788⟩,⟨(R u113 Z2533 113),Z5829,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R Z6874 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z786 79),Z4534,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1931,(R (R Z5424 u26 26) u106 106),Z1931,Z1931⟩,⟨Z2769,Z6131,Z2769,Z2769⟩,⟨Z3644,(R Z7044 u82 82),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35359 ok35359)
