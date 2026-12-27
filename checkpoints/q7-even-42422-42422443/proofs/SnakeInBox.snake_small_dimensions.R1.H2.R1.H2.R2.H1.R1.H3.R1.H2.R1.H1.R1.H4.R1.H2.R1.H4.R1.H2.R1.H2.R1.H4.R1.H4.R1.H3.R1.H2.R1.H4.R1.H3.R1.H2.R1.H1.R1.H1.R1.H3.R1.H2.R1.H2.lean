import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s24774 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 131948911853592) (lf 1351717) (lf 1351717)) (node (lf 131956429406408) (lf 15571083368) (lf 131956429406408) (lf 131956429406408)) (lf 16846332147)) (node (node (lf 1812045835) (lf 107212852920344) (lf 1812045835) (lf 1812045835)) (node (lf 16040452267) (lf 8043591149838238384156) (lf 16040452267) (lf 16040452267)) (node (lf 121510733439131) (lf 9395732492) (lf 121510733439131) (lf 121510733439131)) (lf 2056315)) (node (node (lf 5570256915) (lf 963877534318641198) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 1080973869248479272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 8707908128071660404772) (lf 1892515) (lf 1892515)) (lf 8658034785)) (node (node (lf 33537050976269) (lf 1135030264486920288) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 9150666042126304673878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 14764703832) (lf 7181262891) (lf 7181262891)) (lf 3326251))) (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 1135006070465789976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16309248211) (lf 8707493781512778776584) (lf 16309248211) (lf 16309248211)) (lf 13724936101522781798452)) (node (node (lf 15944059559947) (lf 123156241842200) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 8043708243428550230044) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389402717) (lf 90169885884436) (lf 8389402717) (lf 8389402717)) (lf 70926889558077)) (node (node (lf 10182728842672787832836) (lf 1116999922186387510) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3557105689) (lf 1117024657037197352) (lf 3557105689) (lf 3557105689)) (node (lf 15638241445) (lf 97867943788586) (lf 15638241445) (lf 15638241445)) (lf 3260675)) (node (node (lf 720662262378037388) (lf 1116971880478343184) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57730333745223) (lf 1099000913752653832) (lf 57730333745223) (lf 57730333745223)) (lf 16980484331) (lf 3408193))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 32438747488267) (lf 1117002666804314136) (lf 32438747488267) (lf 32438747488267)) (node (lf 48934106488855) (lf 8117315064743311228936) (lf 48934106488855) (lf 48934106488855)) (lf 16980549813)) (node (node (lf 5301723143) (lf 927848736091652124) (lf 5301723143) (lf 5301723143)) (node (lf 3557187621) (lf 837765192095219752) (lf 3557187621) (lf 3557187621)) (node (lf 794719) (lf 134150351650836) (lf 794719) (lf 794719)) (lf 139104664527069)) (node (node (lf 12282159251) (lf 1080973874818842696) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 9298059832039456702516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040911015) (lf 13556596796) (lf 16040911015) (lf 16040911015)) (lf 3375377)) (node (node (lf 1826977) (lf 8855247882485865283600) (lf 1826977) (lf 1826977)) (node (lf 129207314768011) (lf 1044925280483532836) (lf 129207314768011) (lf 129207314768011)) (lf 16040911055) (lf 3408207))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 1122313) (lf 1122313)) (node (lf 1941675) (lf 783712100156768284) (lf 1941675) (lf 1941675)) (node (lf 48934106505241) (lf 120955406614536) (lf 48934106505241) (lf 48934106505241)) (lf 9150697582724241866934)) (node (node (lf 1224996691971768328) (lf 113260637044776) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325524299813) (lf 837769590141796392) (lf 64325524299813) (lf 64325524299813)) (node (lf 1153045214564941984) (lf 90165859549220) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105535)) (node (node (lf 3959644179) (lf 1117010366271782998) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 9150548940839411433544) (lf 1564847) (lf 1564847)) (node (lf 132506789404873) (lf 1099005860212703292) (lf 132506789404873) (lf 132506789404873)) (lf 3490079)) (node (node (lf 270353) (lf 837755296490422296) (lf 270353) (lf 270353)) (node (lf 12322920488879339913230) (lf 13289119814) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16175177961) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3342691) (lf 286739) (lf 286739)) (node (lf 88255274414891845003001860) (lf 927837185984806936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131956429357200) (lf 16376127604) (lf 131956429357200) (lf 131956429357200)) (lf 16577880243)) (node (node (lf 5033517067) (lf 107214061027352) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 8264979100320919928860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675210) (lf 115458116829196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16980599027)) (node (node (lf 10403094675) (lf 819754099167117364) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 1080977167783411752) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990851) (lf 11140562982) (lf 1990851) (lf 1990851)) (lf 1056865)) (node (node (lf 85837127537679366701088780) (lf 702640708586242064) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007486189767) (lf 9150666047623862812768) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726059) (lf 127558113624156) (lf 15906726059) (lf 15906726059)) (lf 3162419))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1080963973643681816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443482323) (lf 6125057697579801018376) (lf 16443482323) (lf 16443482323)) (lf 136905641320629)) (node (node (lf 9731940491) (lf 136352529055768) (lf 9731940491) (lf 9731940491)) (node (lf 133602945179827) (lf 8043744272225569259548) (lf 133602945179827) (lf 133602945179827)) (node (lf 12839492374438441861148) (lf 97866467393556) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 68726792364093)) (node (node (lf 10182836931263069331460) (lf 963877535123947578) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 991273) (lf 9150404811357684154414) (lf 991273) (lf 991273)) (node (lf 1892455) (lf 97862440943666) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 990878240020267148) (lf 6862891436130552741904) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638012103) (lf 1004392886789505044) (lf 15638012103) (lf 15638012103)) (lf 1957999) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 1008919572671741976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211661586583) (lf 97865662087176) (lf 118211661586583) (lf 118211661586583)) (lf 8121147479)) (node (node (lf 13892722831) (lf 1008913529384468508) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834773) (lf 1080959575597105192) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843423) (lf 7305658340891777351716) (lf 1843423) (lf 1843423)) (lf 1153060609606910172)) (node (node (lf 14429905047) (lf 963883583041880142) (lf 14429905047) (lf 14429905047)) (node (lf 4094124085) (lf 8855446060660679245876) (lf 4094124085) (lf 4094124085)) (node (lf 9076870068535266164902) (lf 15570108476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424531)) (node (node (lf 1826971) (lf 7896107262643771342864) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 14966636582) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1974385) (lf 3539279))) (node (node (node (lf 40134926082057) (lf 927848735286345744) (lf 40134926082057) (lf 40134926082057)) (node (lf 1941645) (lf 900805692213231644) (lf 1941645) (lf 1941645)) (node (lf 66526963769369) (lf 8560199052099731406856) (lf 66526963769369) (lf 66526963769369)) (lf 8121131113)) (node (node (lf 9731940489) (lf 119857706909736) (lf 9731940489) (lf 9731940489)) (node (lf 134702322573477) (lf 1008906378532012072) (lf 134702322573477) (lf 134702322573477)) (node (lf 942183) (lf 108862657576996) (lf 942183) (lf 942183)) (lf 2023663)) (node (node (lf 12550643867) (lf 1008926174237950042) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 8043744299713359953998) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 127556637229126) (lf 136904835899593) (lf 136904835899593)) (lf 3227941)) (node (node (lf 15100813469) (lf 1080949679992307736) (lf 15100813469) (lf 15100813469)) (node (lf 16040714439) (lf 13556768842) (lf 16040714439) (lf 16040714439)) (lf 17248952553) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 1026919682161262724) (lf 1135002771930857496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 63228026183699) (lf 1062964968028889170) (lf 63228026183699) (lf 63228026183699)) (lf 9224480056519836713138)) (node (node (lf 13624254603) (lf 107214597963800) (lf 13624254603) (lf 13624254603)) (node (lf 1974417) (lf 7600959364060951412764) (lf 1974417) (lf 1974417)) (node (lf 9224371956382669815962) (lf 129751768203276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16846315739)) (node (node (lf 14161207443) (lf 1135006073083625524) (lf 14161207443) (lf 14161207443)) (node (lf 450613) (lf 1117010363385823272) (lf 450613) (lf 450613)) (node (lf 7315726437) (lf 108862791794726) (lf 7315726437) (lf 7315726437)) (lf 17249018097)) (node (node (lf 85837127663781805736230924) (lf 819734300642705424) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 738665112055087112) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 134156257230956) (lf 16846250155) (lf 16846250155)) (lf 3211577))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 2751782921) (lf 1008908577555300376) (lf 2751782921) (lf 2751782921)) (node (lf 16376365266) (lf 738665111585325064) (lf 16376365266) (lf 16376365266)) (lf 139104933028069)) (node (node (lf 10537279629) (lf 107212853018652) (lf 10537279629) (lf 10537279629)) (node (lf 133603213631667) (lf 9298140883638609985564) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980353243) (lf 81369766526996) (lf 16980353243) (lf 16980353243)) (lf 114852675792889672121417788)) (node (node (lf 99516339626117) (lf 1116994973108994106) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 9150548926545760272430) (lf 1531963) (lf 1531963)) (node (lf 7449927751) (lf 115460666966066) (lf 7449927751) (lf 7449927751)) (lf 3260681)) (node (node (lf 778273) (lf 927820693310341136) (lf 778273) (lf 778273)) (node (lf 127556839325832) (lf 9932890132) (lf 127556839325832) (lf 127556839325832)) (lf 7584210991) (lf 3260743))) (node (node (node (lf 11208302727) (lf 123156241842243) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 1117010363385823256) (lf 12550758539) (lf 12550758539)) (node (lf 999917328870719638) (lf 74772696760328) (lf 999917328870719638) (lf 999917328870719638)) (lf 16712130791)) (node (node (lf 13892706439) (lf 1116999920441557020) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 837768490630152232) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843297) (lf 8707610890496253411364) (lf 1843297) (lf 1843297)) (lf 1007727)) (node (node (lf 48929945329673) (lf 1080977173353726030) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570860061) (lf 9298167921729048674362) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129453998121) (lf 1062960569982206012) (lf 62129453998121) (lf 62129453998121)) (lf 3293461)) (node (node (lf 1318945) (lf 8265105194513416765456) (lf 1318945) (lf 1318945)) (node (lf 7315480589) (lf 122607492366386) (lf 7315480589) (lf 7315480589)) (lf 1657395039200723052) (lf 3293523))) (node (node (node (lf 79791760605869319544422404) (lf 1008895936393117712) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 25841409253391) (lf 1008892084880736284) (lf 25841409253391) (lf 25841409253391)) (node (lf 12691900407449987498008) (lf 8707908112678497615880) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 136905775554793)) (node (node (lf 1319057) (lf 123158389325864) (lf 1319057) (lf 1319057)) (node (lf 134152566751396) (lf 900822184887795752) (lf 134152566751396) (lf 134152566751396)) (node (lf 1892581) (lf 120957285662756) (lf 1892581) (lf 1892581)) (lf 1958079)) (node (node (lf 12550627467) (lf 1135026963804553306) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 8855419053356566134862) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461640) (lf 13556711498) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162407)) (node (node (lf 303139) (lf 98959536488472) (lf 303139) (lf 303139)) (node (lf 16174932169) (lf 14966997074) (lf 16174932169) (lf 16174932169)) (lf 7986913395) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 963869282075574296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470512453668770955282) (lf 6124949611188743929864) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 68727329300533)) (node (node (lf 13624369291) (lf 113262784528408) (lf 13624369291) (lf 13624369291)) (node (lf 32439284424723) (lf 8855337961075482624028) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332555816989) (lf 990868890010189836) (lf 53332555816989) (lf 53332555816989)) (lf 16846119099)) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120623129) (lf 1135026961187029032) (lf 8120623129) (lf 8120623129)) (node (lf 7315693605) (lf 891803991590617126) (lf 7315693605) (lf 7315693605)) (lf 3162371)) (node (node (lf 88521223348365) (lf 963849490866044944) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 14966390792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389533805) (lf 1044956066809086040) (lf 8389533805) (lf 8389533805)) (lf 3178813))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 7046766629) (lf 963880277192015896) (lf 7046766629) (lf 7046766629)) (node (lf 1761367) (lf 747672308961034248) (lf 1761367) (lf 1761367)) (lf 136905641205941)) (node (node (lf 3154255887) (lf 837759151358033948) (lf 3154255887) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 9298239962830412316700) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101304989) (lf 115458653700116) (lf 15101304989) (lf 15101304989)) (lf 139105067180253)) (node (node (lf 810733704834072708) (lf 963880284506996808) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11585104750433446281242) (lf 9297996781644673400884) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16577798375) (lf 129754318340146) (lf 16577798375) (lf 16577798375)) (lf 3195149)) (node (node (lf 1319067) (lf 1116971880478474256) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 122606552842276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175194343) (lf 3195211))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 11208417415) (lf 11208417415)) (node (lf 129204361715851) (lf 1135030259721961496) (lf 129204361715851) (lf 129204361715851)) (node (lf 53332287348809) (lf 108860778528776) (lf 53332287348809) (lf 53332287348809)) (lf 16577880247)) (node (node (lf 18143082815497) (lf 100066497314856) (lf 18143082815497) (lf 18143082815497)) (node (lf 3557072917) (lf 1008905279020367912) (lf 3557072917) (lf 3557072917)) (node (lf 12987084341976450662432) (lf 801730899531415588) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 2105595)) (node (node (lf 84628054144109948558278664) (lf 981902379597906006) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570810909) (lf 8043708267617806041160) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807751456828358694338600) (lf 134148203937852) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490077)) (node (node (lf 6509830173) (lf 85764591550488) (lf 6509830173) (lf 6509830173)) (node (lf 43435743043599) (lf 1564732) (lf 43435743043599) (lf 43435743043599)) (lf 16175194349) (lf 3211609))) (node (node (node (lf 900799099506311300) (lf 1116999919636250640) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1360147563759878158) (lf 7600842270470639566876) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 104575551798932480008470554) (lf 8560036924712169029644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 140754200477940)) (node (node (lf 5570207763) (lf 138549404860456) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 1135009369000722472) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 990882084149723172) (lf 1876131) (lf 1876131)) (lf 8658067569)) (node (node (lf 1286173) (lf 1117015860944044067) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 9298140915524447191126) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 134153975529546) (lf 1925227) (lf 1925227)) (lf 3195179)) (node (node (lf 1351843) (lf 113254932480024) (lf 1351843) (lf 1351843)) (node (lf 16175079625) (lf 14764728412) (lf 16175079625) (lf 16175079625)) (lf 7986896947) (lf 3473761))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (node (lf 10773132748219717271556) (lf 136347495235608) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 123159128375440) (lf 15839256684) (lf 123159128375440) (lf 123159128375440)) (lf 16443662547)) (node (node (lf 2885787659) (lf 10939072536) (lf 2885787659) (lf 2885787659)) (node (lf 11745419407) (lf 8264952078723155656732) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139083) (lf 909804095509331980) (lf 138003542139083) (lf 138003542139083)) (lf 8389615707)) (node (node (lf 5570453523) (lf 1008913530592428078) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 1117002666804314152) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 765703200144965670) (lf 1990891) (lf 1990891)) (lf 1056889)) (node (node (lf 51129237020685) (lf 1117024662070427760) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 8855446081551400173658) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 15570108504) (lf 16040960235) (lf 16040960235)) (lf 3359023))) (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652258) (lf 837769590141796376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698569875) (lf 6051198663690790535176) (lf 14698569875) (lf 14698569875)) (lf 13724936103172250566708)) (node (node (lf 1946296333) (lf 123158389325848) (lf 1946296333) (lf 1946296333)) (node (lf 92487031319405306755432466) (lf 8265069172313467502620) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510321693) (lf 738671708655091732) (lf 6510321693) (lf 6510321693)) (lf 68727329366109)) (node (node (lf 10182836931263069331474) (lf 1135007172595253302) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8120606761) (lf 1135039055815114792) (lf 8120606761) (lf 8120606761)) (node (lf 16443613413) (lf 127554758180906) (lf 16443613413) (lf 16443613413)) (lf 3285391)) (node (node (lf 8117288054694580748428) (lf 1134986279256260624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 48933166964745) (lf 12818939916) (lf 48933166964745) (lf 48933166964745)) (lf 16980517101) (lf 3473729))) (node (node (node (lf 738671712145571973) (lf 3506557) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 58827831894059) (lf 1135017065582231576) (lf 58827831894059) (lf 58827831894059)) (node (lf 47834326425623) (lf 8560036922513145774088) (lf 47834326425623) (lf 47834326425623)) (lf 16443547829)) (node (node (lf 5301985295) (lf 963877533110681628) (lf 5301985295) (lf 5301985295)) (node (lf 3557187605) (lf 927837185984806952) (lf 3557187605) (lf 3557187605)) (node (lf 778331) (lf 8707908119275567382548) (lf 778331) (lf 778331)) (lf 9445872513900345131228)) (node (node (lf 14429642899) (lf 1117002671837872200) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078634) (lf 8265105214304626065460) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577781959) (lf 14093533244) (lf 16577781959) (lf 16577781959)) (lf 3457297)) (node (node (lf 1269911) (lf 9297969740255699828752) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 1099000915631702052) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16040911023) (lf 3440975))) (node (node (node (lf 22541666230281) (lf 837759150552727568) (lf 22541666230281) (lf 22541666230281)) (node (lf 11476967565) (lf 810733698323644444) (lf 11476967565) (lf 11476967565)) (node (lf 66526426882073) (lf 127552476479496) (lf 66526426882073) (lf 66526426882073)) (lf 2039929)) (node (node (lf 9731956877) (lf 113262784528424) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299797) (lf 900819985864507432) (lf 64325524299797) (lf 64325524299797)) (node (lf 843877) (lf 990882084149493796) (lf 843877) (lf 843877)) (lf 2056439)) (node (node (lf 6107389979) (lf 1117010368419266646) (lf 6107389979) (lf 6107389979)) (node (lf 499745) (lf 8265123239698251857992) (lf 499745) (lf 499745)) (node (lf 136904835915977) (lf 111063962566726) (lf 136904835915977) (lf 136904835915977)) (lf 3522847)) (node (node (lf 6509830161) (lf 900805692213133336) (lf 6509830161) (lf 6509830161)) (node (lf 13893198023) (lf 13288333382) (lf 13893198023) (lf 13893198023)) (lf 17248952557) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 963865983540641816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728595) (lf 16375513183) (lf 1728595) (lf 1728595)) (lf 16846315731)) (node (node (lf 9597722763) (lf 98966985670680) (lf 9597722763) (lf 9597722763)) (node (lf 1433745) (lf 8855274910680699322396) (lf 1433745) (lf 1433745)) (node (lf 8191345281055680184474) (lf 9395961868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980599019)) (node (node (lf 12013707411) (lf 837768497676632116) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 1117005965339246632) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990819) (lf 909818389160493094) (lf 1990819) (lf 1990819)) (lf 17249050873)) (node (node (lf 85837127663781805736280084) (lf 79167521751056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113812943986823) (lf 1564767) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943819) (lf 129757136912476) (lf 16040943819) (lf 16040943819)) (lf 3227955))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 1116992771199516696) (lf 2751782949) (lf 2751782949)) (node (lf 14832787605) (lf 738665109706276872) (lf 14832787605) (lf 14832787605)) (lf 16980549875)) (node (node (lf 10537246859) (lf 138549404860440) (lf 10537246859) (lf 10537246859)) (node (lf 102816485367955) (lf 8265105201110486532124) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101305051) (lf 801722103438393364) (lf 15101305051) (lf 15101305051)) (lf 114852675792889672658419804)) (node (node (lf 99516339626131) (lf 1008908582051905594) (lf 99516339626131) (lf 99516339626131)) (node (lf 991257) (lf 9150512897748741242926) (lf 991257) (lf 991257)) (node (lf 7449944167) (lf 1098976173398392882) (lf 7449944167) (lf 7449944167)) (lf 3178761)) (node (node (lf 990879889489035404) (lf 9297861653864642740240) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13490512009) (lf 1004400583371014164) (lf 13490512009) (lf 13490512009)) (lf 7584211051) (lf 3162439))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 12550791339) (lf 1117005965339246616) (lf 12550791339) (lf 12550791339)) (node (lf 135804116164759) (lf 8707664918298619166728) (lf 135804116164759) (lf 135804116164759)) (lf 8121147447)) (node (node (lf 11745222795) (lf 1080953531236483100) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299827) (lf 1116988373152940072) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827035) (lf 747687704002871332) (lf 1827035) (lf 1827035)) (lf 1139548161054703836)) (node (node (lf 963870385950048390) (lf 1008919577168183374) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124061) (lf 9298167918430513791028) (lf 4094124061) (lf 4094124061)) (node (lf 1908841) (lf 15838576700) (lf 1908841) (lf 1908841)) (lf 3178773)) (node (node (lf 1237135) (lf 8043681215233716191248) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 12819185706) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13577380161132323242088) (lf 3162451))) (node (node (node (lf 79790579942186610048679940) (lf 963877532305375248) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906152589) (lf 927827290380107804) (lf 15906152589) (lf 15906152589)) (node (lf 66526426767385) (lf 990866690986934280) (lf 66526426767385) (lf 66526426767385)) (lf 8121131097)) (node (node (lf 10805715085) (lf 123151745089571) (lf 10805715085) (lf 10805715085)) (node (lf 134702322573461) (lf 1080963973643681832) (lf 134702322573461) (lf 134702322573461)) (node (lf 942187) (lf 111061680865316) (lf 942187) (lf 942187)) (lf 2023647)) (node (node (lf 14698127515) (lf 1008926176385433690) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 8265105228598277226574) (lf 581699) (lf 581699)) (node (lf 136905372803273) (lf 129755660517446) (lf 136905372803273) (lf 136905372803273)) (lf 3260709)) (node (node (lf 15100813457) (lf 1116978477548142616) (lf 15100813457) (lf 15100813457)) (node (lf 13893165199) (lf 14966931530) (lf 13893165199) (lf 13893165199)) (lf 1974505) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 819754091852234776) (lf 1368103) (lf 1368103)) (node (lf 12470512453668972421186) (lf 1098993770618060882) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2007157)) (node (node (lf 11476787339) (lf 102265520603160) (lf 11476787339) (lf 11476787339)) (node (lf 16107552912) (lf 7896107269240841109532) (lf 16107552912) (lf 16107552912)) (node (lf 1810525) (lf 134149814779916) (lf 1810525) (lf 1810525)) (lf 16846315707)) (node (node (lf 12013756563) (lf 837769597188259894) (lf 12013756563) (lf 12013756563)) (node (lf 450601) (lf 1008926169741606952) (lf 450601) (lf 450601)) (node (lf 7852597349) (lf 11140792358) (lf 7852597349) (lf 7852597349)) (lf 17249018081)) (node (node (lf 86322065875085) (lf 837748699420622864) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 122604673794056) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 8707773038774536716358) (lf 15772246187) (lf 15772246187)) (lf 3359035))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 7046766631) (lf 1116994970222805016) (lf 7046766631) (lf 7046766631)) (node (lf 14765670548) (lf 8117306057544056471560) (lf 14765670548) (lf 14765670548)) (lf 16980582645)) (node (node (lf 10537246853) (lf 810737553593761820) (lf 10537246853) (lf 10537246853)) (node (lf 6863008549520194945170) (lf 8855446047466539712540) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832853149) (lf 1098959680723976212) (lf 14832853149) (lf 14832853149)) (lf 114852675792886373586534460)) (node (node (lf 10537312389) (lf 1116999922454822970) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 9150593962542034059310) (lf 33539064487979) (lf 33539064487979)) (node (lf 6912794663) (lf 11946098738) (lf 6912794663) (lf 6912794663)) (lf 3293449)) (node (node (lf 221199) (lf 981863889644093456) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 14966489108) (lf 1663051) (lf 1663051)) (lf 7449927727) (lf 3293511))) (node (node (node (lf 13355786375) (lf 89619861536784) (lf 13355786375) (lf 13355786375)) (node (lf 15772115115) (lf 1008926169741606936) (lf 15772115115) (lf 15772115115)) (node (lf 1108007568553951382) (lf 990866690986704904) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712130775)) (node (node (lf 13892968591) (lf 1134996726765027356) (lf 13892968591) (lf 13892968591)) (node (lf 4094074917) (lf 900818886352863272) (lf 4094074917) (lf 4094074917)) (node (lf 12987084341976450695256) (lf 765702100633337892) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 974959)) (node (node (lf 5972893717) (lf 1117005970372755534) (lf 5972893717) (lf 5972893717)) (node (lf 4094074909) (lf 9298239979323086733370) (lf 4094074909) (lf 4094074909)) (node (lf 66527500509225) (lf 120952453791804) (lf 66527500509225) (lf 66527500509225)) (lf 3326229)) (node (node (lf 2214830105) (lf 9150548910053085855760) (lf 2214830105) (lf 2214830105)) (node (lf 7315628045) (lf 12819251250) (lf 7315628045) (lf 7315628045)) (lf 1657395039200723048) (lf 3342675))) (node (node (node (lf 110510650499207) (lf 1008913528579162128) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049810471) (lf 1080949679992406044) (lf 61026049810471) (lf 61026049810471)) (node (lf 12691900403601495359512) (lf 81373255860236) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141303956283625)) (node (node (lf 1204243) (lf 131952334995496) (lf 1204243) (lf 1204243)) (node (lf 134152566751380) (lf 1008908577555300392) (lf 134152566751380) (lf 134152566751380)) (node (lf 1925349) (lf 127554355527716) (lf 1925349) (lf 1925349)) (lf 9445859000902036996286)) (node (node (lf 14698111115) (lf 1135026965952036954) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 9298140911126400680014) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425608) (lf 120959835799626) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309863)) (node (node (lf 319523) (lf 100059182333976) (lf 319523) (lf 319523)) (node (lf 13893181585) (lf 1564760) (lf 13893181585) (lf 13893181585)) (lf 8255348851) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1008905279020367896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698602707) (lf 76974940848136) (lf 14698602707) (lf 14698602707)) (lf 112434676557187077582389300)) (node (node (lf 13624500363) (lf 117658683621400) (lf 13624500363) (lf 13624500363)) (node (lf 63225878470707) (lf 9150485866255372320796) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369947) (lf 8707908114877520871436) (lf 8389369947) (lf 8389369947)) (lf 9298289549712696230074)) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 434217) (lf 1080987063388209192) (lf 434217) (lf 434217)) (node (lf 7852564517) (lf 1044926379995103270) (lf 7852564517) (lf 7852564517)) (lf 3187075)) (node (node (lf 121506840682645) (lf 981863889643962384) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466154191170060422) (lf 122604674023432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 1098999263142838360) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277117))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 981894675969933336) (lf 57727112224777) (lf 57727112224777)) (node (lf 48934106587207) (lf 91268592222216) (lf 48934106587207) (lf 48934106587207)) (lf 16712114357)) (node (node (lf 5301739535) (lf 900809546141335580) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 9298275991627431346204) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103322218653) (lf 9932832788) (lf 139103322218653) (lf 139103322218653)) (lf 141304224719085)) (node (node (lf 1237015) (lf 981894683016511560) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 7896107282434980642868) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 134152364916786) (lf 15638257863) (lf 15638257863)) (lf 3244301)) (node (node (lf 1319063) (lf 1134986279256391696) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 12819136548) (lf 129207314800843) (lf 129207314800843)) (lf 16175194287) (lf 3244363))) (node (node (node (lf 13355901063) (lf 89619861667856) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 1117024657037197336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526963769431) (lf 111059801817096) (lf 66526963769431) (lf 66526963769431)) (lf 16577781975)) (node (node (lf 1224988445433233416) (lf 107214597963816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7852171301) (lf 1080962874132037672) (lf 7852171301) (lf 7852171301)) (node (lf 17248821469) (lf 9002812838871671652388) (lf 17248821469) (lf 17248821469)) (lf 2105591)) (node (node (lf 1269787) (lf 1008923975214694486) (lf 1269787) (lf 1269787)) (node (lf 11658900734477227950108) (lf 8265069196502723313736) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 108807751488355205487591464) (lf 1062970465587003452) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522845)) (node (node (lf 2214797329) (lf 783712100156669976) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339946054) (lf 778300) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16175194345) (lf 3277145))) (node (node (node (lf 109960827576454) (lf 1134996725959720976) (lf 109960827576454) (lf 109960827576454)) (node (lf 1360147563759845390) (lf 6862999529118679597084) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 104576584825608357357961242) (lf 765688906493804556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905708437736)) (node (node (lf 3422740499) (lf 819750800632234030) (lf 3422740499) (lf 3422740499)) (node (lf 3691405351) (lf 927851479636181032) (lf 3691405351) (lf 3691405351)) (node (lf 1925351) (lf 1044925280483475492) (lf 1925351) (lf 1925351)) (lf 8658067553)) (node (node (lf 33537051025421) (lf 1117015863829921888) (lf 33537051025421) (lf 33537051025421)) (node (lf 56630687948871) (lf 8855446079352376918102) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 127557442535506) (lf 7315742795) (lf 7315742795)) (lf 3244331)) (node (node (lf 1368227) (lf 117653515862040) (lf 1368227) (lf 1368227)) (node (lf 15101141137) (lf 14967079004) (lf 15101141137) (lf 15101141137)) (lf 8255332403) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3260771) (lf 155655) (lf 155655)) (node (lf 10773348927599102173218) (lf 138546786926616) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 131955221397648) (lf 15838576735) (lf 131955221397648) (lf 131955221397648)) (lf 16443662515)) (node (node (lf 5033271307) (lf 13086556184) (lf 5033271307) (lf 5033271307)) (node (lf 16040452263) (lf 9297969746852769595420) (lf 16040452263) (lf 16040452263)) (node (lf 121510733373595) (lf 108861046964236) (lf 121510733373595) (lf 121510733373595)) (lf 8389615675)) (node (node (lf 82814444134824463330082835) (lf 1116988376039227438) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 1135017065582231592) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925315) (lf 801731997163995174) (lf 1925315) (lf 1925315)) (lf 8657969249)) (node (node (lf 51131384569877) (lf 1135039058432458864) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768159698950) (lf 9150593986731289870426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 15838576728) (lf 16846266603) (lf 16846266603)) (lf 3506479))) (node (node (node (lf 1597587) (lf 3178869) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 900819985864507416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133605092909203) (lf 666607515668217864) (lf 133605092909203) (lf 133605092909203)) (lf 139104933028083)) (node (node (lf 9887580933094851559428) (lf 131954482479128) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619602099) (lf 8855364982673246896156) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725987057693) (lf 9002749779680795328532) (lf 68725987057693) (lf 68725987057693)) (lf 68727329366077)) (node (node (lf 10182836929063844724740) (lf 1135014320695902262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120606745) (lf 1135043453861691432) (lf 8120606745) (lf 8120606745)) (node (lf 16443547813) (lf 8707908131370195288106) (lf 16443547813) (lf 16443547813)) (lf 3293443)) (node (node (lf 990879889489084564) (lf 702640709391581200) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259986953) (lf 9396019212) (lf 57729259986953) (lf 57729259986953)) (lf 16980484325) (lf 3506497))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 10994520702000933650442) (lf 963883575726948376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 103367511432038939215052822) (lf 8707610875103090622472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9298276040563618513076)) (node (node (lf 9731956875) (lf 981891931620196380) (lf 9731956875) (lf 9731956875)) (node (lf 7852171315) (lf 963865983540641832) (lf 7852171315) (lf 7852171315)) (node (lf 778327) (lf 747687702123823140) (lf 778327) (lf 778327)) (lf 1153060609606975724)) (node (node (lf 12282159239) (lf 1135017068199903304) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078618) (lf 8855401024664405458996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577781927) (lf 720956) (lf 16577781927) (lf 16577781927)) (lf 3490065)) (node (node (lf 1269903) (lf 9150404794865009737744) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 12819152934) (lf 981897982089117834) (lf 981897982089117834)) (lf 16040714415) (lf 3457359))) (node (node (node (lf 40133852274697) (lf 900827137522073616) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351821) (lf 819740897712603164) (lf 1351821) (lf 1351821)) (node (lf 66526963769417) (lf 129751499767816) (lf 66526963769417) (lf 66526963769417)) (lf 70926621122649)) (node (node (lf 1187983) (lf 117658683621416) (lf 1187983) (lf 1187983)) (node (lf 64324987297813) (lf 927841584031383592) (lf 64324987297813) (lf 64324987297813)) (node (lf 876645) (lf 1044925280483246116) (lf 876645) (lf 876645)) (lf 2056431)) (node (node (lf 10537361555) (lf 1135024766928781398) (lf 10537361555) (lf 10537361555)) (node (lf 1056829) (lf 9298140907827865796680) (lf 1056829) (lf 1056829)) (node (lf 136905372803301) (lf 115462009143366) (lf 136905372803301) (lf 136905372803301)) (lf 3178789)) (node (node (lf 794657) (lf 963856087935844376) (lf 794657) (lf 794657)) (node (lf 16040714443) (lf 14966898758) (lf 16040714443) (lf 16040714443)) (lf 17248952557) (lf 3473755)))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 1008901980485435416) (lf 12148056197) (lf 12148056197)) (node (lf 50033618214931) (lf 16376389748) (lf 50033618214931) (lf 50033618214931)) (lf 16846315699)) (node (node (lf 10403029131) (lf 107214463729688) (lf 10403029131) (lf 10403029131)) (node (lf 1974447) (lf 9150422815860589019164) (lf 1974447) (lf 1974447)) (node (lf 9224371956933029675162) (lf 120955675049996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599003)) (node (node (lf 14161191059) (lf 963877534721294388) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220062870) (lf 1008923970718318632) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1597603) (lf 1044926379994873894) (lf 1597603) (lf 1597603)) (lf 17249050865)) (node (node (lf 85837127663781805736280076) (lf 783705503086870544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 1004379691844468744) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 129757942218856) (lf 16040943787) (lf 16040943787)) (lf 3277107))) (node (node (node (lf 1409359877) (lf 3342709) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 1135007169977434136) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443400341) (lf 90169080578056) (lf 16443400341) (lf 16443400341)) (lf 139104664576181)) (node (node (lf 86321394720901) (lf 138551552344088) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213615283) (lf 8265123215508996046876) (lf 133603213615283) (lf 133603213615283)) (node (lf 139103322218715) (lf 9932603412) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672658419772)) (node (node (lf 10537312403) (lf 1008913531397734458) (lf 10537312403) (lf 10537312403)) (node (lf 8120508441) (lf 9298086850338686091310) (lf 8120508441) (lf 8120508441)) (node (lf 7047274567) (lf 108863597101106) (lf 7047274567) (lf 7047274567)) (lf 3211529)) (node (node (lf 270363) (lf 810727101253877776) (lf 270363) (lf 270363)) (node (lf 128106595147913) (lf 122605479100436) (lf 128106595147913) (lf 128106595147913)) (lf 7584211047) (lf 3211591))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 1008923970718318616) (lf 11745452171) (lf 11745452171)) (node (lf 135804116066455) (lf 9127297032) (lf 135804116066455) (lf 135804116066455)) (lf 7986798647)) (node (node (lf 13892706443) (lf 1080971123422527516) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 1135002771930857512) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827031) (lf 8117315080136474017828) (lf 1827031) (lf 1827031)) (lf 1153060609204256988)) (node (node (lf 48929945346069) (lf 1008919579315667022) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107771) (lf 8265123229802647207990) (lf 8389107771) (lf 8389107771)) (node (lf 66528037642313) (lf 909835981346619452) (lf 66528037642313) (lf 66528037642313)) (lf 3195157)) (node (node (lf 1826967) (lf 7896134284241535614992) (lf 1826967) (lf 1826967)) (node (lf 7315628107) (lf 11409285162) (lf 7315628107) (lf 7315628107)) (lf 13577380161132323242088) (lf 3195219))) (node (node (node (lf 79791760533807327459983364) (lf 981874338628845584) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129753781928076) (lf 963856087935942684) (lf 129753781928076) (lf 129753781928076)) (node (lf 12691900407449987498056) (lf 1044909887320686600) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 8121032793)) (node (node (lf 1187981) (lf 123156241842216) (lf 1187981) (lf 1187981)) (node (lf 134702322458773) (lf 1116992771199516712) (lf 134702322458773) (lf 134702322458773)) (node (lf 942115) (lf 115459727441956) (lf 942115) (lf 942115)) (lf 2023615)) (node (node (lf 12550627475) (lf 1080983770423492698) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 9150548944137946316878) (lf 614467) (lf 614467)) (node (lf 9150666052579048063176) (lf 134153707094086) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309861)) (node (node (lf 123156108116112) (lf 1134992876326060056) (lf 123156108116112) (lf 123156108116112)) (node (lf 8781650092016033906830) (lf 14094426194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2105585) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 837768490630152216) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470404365078690807826) (lf 129749620613208) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 68727329415221)) (node (node (lf 13624270987) (lf 107214866432024) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 8043681221830785957916) (lf 1466419) (lf 1466419)) (node (lf 6510321755) (lf 7453376395475658784780) (lf 6510321755) (lf 6510321755)) (lf 16846250203)) (node (node (lf 14161240211) (lf 900827140072210486) (lf 14161240211) (lf 14161240211)) (node (lf 450585) (lf 1080983764853276712) (lf 450585) (lf 450585)) (node (lf 7047258149) (lf 127554489745446) (lf 7047258149) (lf 7047258149)) (lf 17248952545)) (node (node (lf 121506572230805) (lf 900799095143333904) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 12818907144) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9224444023324234301610) (lf 990900775847395398) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391803))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 1135009369000722456) (lf 57727112241161) (lf 57727112241161)) (node (lf 16376283284) (lf 8560027915313891016712) (lf 16376283284) (lf 16376283284)) (lf 139104933028021)) (node (node (lf 702640716170477700) (lf 819744752848519196) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273753084066) (lf 9298167905236374257692) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 139103053766813) (lf 108861583835156) (lf 139103053766813) (lf 139103053766813)) (lf 139105067245805)) (node (node (lf 12147990677) (lf 1135009371618508858) (lf 12147990677) (lf 12147990677)) (node (lf 32439015923739) (lf 9150404814656219037748) (lf 32439015923739) (lf 32439015923739)) (node (lf 108203214782563847118569510) (lf 120958225186866) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3326217)) (node (node (lf 188431) (lf 1008885487810969616) (lf 188431) (lf 188431)) (node (lf 6107553867) (lf 1062930883168428052) (lf 6107553867) (lf 6107553867)) (lf 7449731119) (lf 3342663))) (node (node (node (lf 11208351879) (lf 107212047581200) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 1080987063388209176) (lf 15771984011) (lf 15771984011)) (node (lf 1108007568553853078) (lf 1044909887320457224) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712130743)) (node (node (lf 1187857) (lf 1135014318951071772) (lf 1187857) (lf 1187857)) (node (lf 4094074901) (lf 927840484519739432) (lf 4094074901) (lf 4094074901)) (node (lf 106390194929471084095537184) (lf 801730897652367396) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 909407)) (node (node (lf 48930482233353) (lf 1135020366734786638) (lf 48930482233353) (lf 48930482233353)) (node (lf 8389107765) (lf 9298276008120105762874) (lf 8389107765) (lf 8389107765)) (node (lf 108807751488355205487820872) (lf 127550328864828) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424537)) (node (node (lf 2214830097) (lf 8855419019271705673744) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 11946156082) (lf 1695823) (lf 1695823)) (lf 1657395039200706664) (lf 3424599))) (node (node (node (lf 79174032212100) (lf 1080953530431176720) (lf 79174032212100) (lf 79174032212100)) (node (lf 1360112928808026126) (lf 1116978477548240924) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1794139) (lf 90169349013516) (lf 1794139) (lf 1794139)) (lf 1153058410315284712)) (node (node (lf 1543675923) (lf 131954482479144) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 1080966172666970152) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990885) (lf 129753378816036) (lf 1990885) (lf 1990885)) (lf 2105473)) (node (node (lf 14698373275) (lf 1080987066810892384) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 9150593980134220103758) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465800) (lf 127556905664586) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3326247)) (node (node (lf 352291) (lf 102258474024984) (lf 352291) (lf 352291)) (node (lf 16175079631) (lf 778328) (lf 16175079631) (lf 16175079631)) (lf 7852679251) (lf 3408225)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 1080962874132037656) (lf 100617059360903) (lf 100617059360903)) (node (lf 16309215443) (lf 8117197971152999383048) (lf 16309215443) (lf 16309215443)) (lf 13724936103172250681396)) (node (node (lf 7453250302387237781643) (lf 117660831105048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92484965266054652776169490) (lf 9298059818845317169180) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241869853) (lf 6567779561946705330196) (lf 6241869853) (lf 6241869853)) (lf 2072701)) (node (node (lf 15944596496403) (lf 1080963977066709046) (lf 15944596496403) (lf 15944596496403)) (node (lf 434201) (lf 1117015860944044072) (lf 434201) (lf 434201)) (node (lf 15906709733) (lf 8560280133385698639910) (lf 15906709733) (lf 15906709733)) (lf 3195139)) (node (node (lf 121506840682637) (lf 1008885487810838544) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 1044909887320743944) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 9003056064037875679324) (lf 139104396091627) (lf 139104396091627)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 7046766601) (lf 1008916274136809496) (lf 7046766601) (lf 7046766601)) (node (lf 48934106587159) (lf 7453232278088559411208) (lf 48934106587159) (lf 48934106587159)) (lf 16980549861)) (node (node (lf 5301723147) (lf 900827138327379996) (lf 5301723147) (lf 5301723147)) (node (lf 1482805) (lf 810743593928343592) (lf 1482805) (lf 1482805)) (node (lf 16980353181) (lf 127553281785876) (lf 16980353181) (lf 16980353181)) (lf 141304224719069)) (node (node (lf 3691192343) (lf 1008916278633300040) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 8265042163909842763828) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 8707908135768241799218) (lf 15638257831) (lf 15638257831)) (lf 3293453)) (node (node (lf 1319055) (lf 7379508356586416799760) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 11006631972) (lf 120410416439435) (lf 120410416439435)) (lf 16040943823) (lf 3260747))) (node (node (node (lf 13356032135) (lf 107212047712272) (lf 13356032135) (lf 13356032135)) (node (lf 1400997) (lf 1135039055815114776) (lf 1400997) (lf 1400997)) (node (lf 53332287348761) (lf 115457848393736) (lf 53332287348761) (lf 53332287348761)) (lf 16577781943)) (node (node (lf 1224996691971784716) (lf 102265520603176) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 7852171285) (lf 1116991671687872552) (lf 7852171285) (lf 7852171285)) (node (lf 15101304993) (lf 11006345252) (lf 15101304993) (lf 15101304993)) (lf 2105583)) (node (node (lf 3959660571) (lf 1008923977362178134) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 8043744296414825070664) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205353373736) (lf 1098999263142838332) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359007)) (node (node (lf 270361) (lf 810733698323546136) (lf 270361) (lf 270361)) (node (lf 12322848423038629232654) (lf 1826876) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1974511) (lf 3293529))) (node (node (node (lf 109960827576452) (lf 1135014318145765392) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745452199) (lf 7379508363183486566428) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357895706) (lf 801717703512834060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140754200477928)) (node (node (lf 5570224147) (lf 900827139535339566) (lf 5570224147) (lf 5570224147)) (node (lf 3691307031) (lf 963880277192015912) (lf 3691307031) (lf 3691307031)) (node (lf 1990887) (lf 8560280132286187012132) (lf 1990887) (lf 1990887)) (lf 1056893)) (node (node (lf 18143888187405) (lf 1117015865977405536) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848834) (lf 9150593984532266614870) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 129756465823826) (lf 7315742763) (lf 7315742763)) (lf 3260715)) (node (node (lf 1400995) (lf 119852807553048) (lf 1400995) (lf 1400995)) (node (lf 16174882961) (lf 15570821224) (lf 16174882961) (lf 16174882961)) (lf 7718199347) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3309923) (lf 155659) (lf 155659)) (node (lf 10773348921001831055364) (lf 819750793317302296) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131956429406352) (lf 15839518828) (lf 131956429406352) (lf 131956429406352)) (lf 16577880275)) (node (node (lf 2885902347) (lf 95668450738200) (lf 2885902347) (lf 2885902347)) (node (lf 16040452239) (lf 9150404801462079504412) (lf 16040452239) (lf 16040452239)) (node (lf 120410684874907) (lf 111060070252556) (lf 120410684874907) (lf 120410684874907)) (lf 8255135803)) (node (node (lf 10134659219) (lf 1116999921649516590) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 1008919572671741992) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925283) (lf 97867675353126) (lf 1925283) (lf 1925283)) (lf 1056881)) (node (node (lf 51131384569869) (lf 1135043458626453624) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 9298167939321234718810) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726091) (lf 16375513176) (lf 15906726091) (lf 15906726091)) (lf 3522863))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1008906378532012056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 81372987424776) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712114419)) (node (node (lf 86321394720907) (lf 136350381572120) (lf 86321394720907) (lf 86321394720907)) (node (lf 100617462112403) (lf 9298086840443081441308) (lf 100617462112403) (lf 100617462112403)) (node (lf 8389369885) (lf 801722101559345172) (lf 8389369885) (lf 8389369885)) (lf 68727329235005)) (node (node (lf 10182836931262867980292) (lf 900822190994817082) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 335897) (lf 6863008546213539004462) (lf 335897) (lf 335897)) (node (lf 1099008067021611172) (lf 11945869362) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3326211)) (node (node (lf 990879889489084556) (lf 6641530507245635469328) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57730333745161) (lf 14966423564) (lf 57730333745161) (lf 57730333745161)) (lf 1135039063399416036) (lf 3522881))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 981897974504865816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116164807) (lf 8707628889501600137224) (lf 135804116164807) (lf 135804116164807)) (lf 2023543)) (node (node (lf 9731956871) (lf 1008895937198424092) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834789) (lf 1008901980485435432) (lf 33538661834789) (lf 33538661834789)) (node (lf 778319) (lf 91270471270436) (lf 778319) (lf 778319)) (lf 1153060609606975708)) (node (node (lf 14429642887) (lf 1135017070347386952) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998013082) (lf 8265123228703135580212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15503777959) (lf 14764703804) (lf 15503777959) (lf 15503777959)) (lf 3522833)) (node (node (lf 1564827) (lf 9297996761853464100880) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 11140849702) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8855513644349823500462) (lf 3490127))) (node (node (node (lf 40134926016521) (lf 927831143100301328) (lf 40134926016521) (lf 40134926016521)) (node (lf 1941669) (lf 837755296490520604) (lf 1941669) (lf 1941669)) (node (lf 53332287234073) (lf 134149546344456) (lf 53332287234073) (lf 53332287234073)) (lf 66528306077785)) (node (node (lf 9731940489) (lf 117660831105064) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 981884780365135912) (lf 99517816152213) (lf 99517816152213)) (node (lf 942181) (lf 1098968476816998436) (lf 942181) (lf 942181)) (lf 2056415)) (node (node (lf 10537361547) (lf 1008926169741606947) (lf 10537361547) (lf 10537361547)) (node (lf 175930450870304) (lf 9150593976835685220424) (lf 175930450870304) (lf 175930450870304)) (node (lf 132506789388489) (lf 13288276038) (lf 132506789388489) (lf 132506789388489)) (lf 3195173)) (node (node (lf 10805813393) (lf 1008892084880637976) (lf 10805813393) (lf 10805813393)) (node (lf 13893197967) (lf 13557555274) (lf 13893197967) (lf 13893197967)) (lf 1974509) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 1116988373152940056) (lf 15369412773) (lf 15369412773)) (node (lf 63227757748243) (lf 1062960575552520266) (lf 63227757748243) (lf 63227757748243)) (lf 16309182643)) (node (node (lf 11476770955) (lf 100066497314840) (lf 11476770955) (lf 11476770955)) (node (lf 16174669969) (lf 9297996768450533867548) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956933029609626) (lf 127552744914956) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16980598971)) (node (node (lf 12013723795) (lf 1008913530995081268) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1080981565829988392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 1062940778772791334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249050849)) (node (node (lf 85837127663780156267462668) (lf 810727101253746704) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118210990497927) (lf 1004384089891045384) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 134155988795496) (lf 16846250187) (lf 16846250187)) (lf 3326259))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 900822184887795736) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443482261) (lf 7453223270889304653832) (lf 16443482261) (lf 16443482261)) (lf 16443662517)) (node (node (lf 9731940485) (lf 89620666974236) (lf 9731940485) (lf 9731940485)) (node (lf 102816619585683) (lf 8855419025868775440412) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709890977949) (lf 909808493555843092) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672658288700)) (node (node (lf 12147925139) (lf 1080966176089964602) (lf 12147925139) (lf 12147925139)) (node (lf 11511308763640348606488) (lf 8265105211006091182126) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 7047274535) (lf 111062620389426) (lf 7047274535) (lf 7047274535)) (lf 3227913)) (node (node (lf 270351) (lf 819734300642836496) (lf 270351) (lf 270351)) (node (lf 15638012041) (lf 12819005460) (lf 15638012041) (lf 15638012041)) (lf 7584211023) (lf 3227975))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 1080981565829988376) (lf 15772016811) (lf 15772016811)) (node (lf 1108007568553951430) (lf 909801896486076424) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16712130803)) (node (node (lf 11745222791) (lf 1116982328255512604) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 819754091852234792) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827023) (lf 8560036937906308562980) (lf 1827023) (lf 1827023)) (lf 1056879)) (node (node (lf 1677893641) (lf 1080977171206242382) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860085) (lf 9150666024534118629430) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642281) (lf 945866977925742652) (lf 66528037642281) (lf 66528037642281)) (lf 3277077)) (node (node (lf 8191210140627507527822) (lf 8265069165716397735952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241738765) (lf 14966669354) (lf 6241738765) (lf 6241738765)) (lf 1657386792662171752) (lf 3277139))) (node (node (node (lf 79791760605864921497911300) (lf 981891930814890000) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 981870486713860124) (lf 1433647) (lf 1433647)) (node (lf 12691792317210438467608) (lf 8560280116893024223240) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 113643749955258445950943320)) (node (node (lf 1187977) (lf 123151745310760) (lf 1187977) (lf 1187977)) (node (lf 99517749035156) (lf 1135007169977434152) (lf 99517749035156) (lf 99517749035156)) (node (lf 106994141370981130044981282) (lf 11006574628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1958111)) (node (node (lf 14698111123) (lf 1117012567442522202) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 8265123242996786741326) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 115462277578826) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326245)) (node (node (lf 1335331) (lf 95660598951960) (lf 1335331) (lf 1335331)) (node (lf 15101190345) (lf 14093639762) (lf 15101190345) (lf 15101190345)) (lf 1990771) (lf 3342685)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 30239724199943) (lf 900818886352863256) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470512451469747699730) (lf 134155384815704) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 68727597867061)) (node (node (lf 11476885643) (lf 109964249595928) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 8265042150715703230492) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057755) (lf 7748542315054057996300) (lf 68725987057755) (lf 68725987057755)) (lf 16846250171)) (node (node (lf 14161436819) (lf 963877534855512118) (lf 14161436819) (lf 14161436819)) (node (lf 991287) (lf 1117012562409111592) (lf 991287) (lf 991287)) (node (lf 7852630117) (lf 129753513033766) (lf 7852630117) (lf 7852630117)) (lf 1157563659344281824)) (node (node (lf 121506572230797) (lf 927820693310210064) (lf 121506572230797) (lf 121506572230797)) (node (lf 7896134315035445444742) (lf 9127583752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 8707809069770579001418) (lf 1941613) (lf 1941613)) (lf 3506491))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 2751766537) (lf 927851479636181016) (lf 2751766537) (lf 2751766537)) (node (lf 16376365204) (lf 8707601867903835865096) (lf 16376365204) (lf 16376365204)) (lf 16712114405)) (node (node (lf 1171471) (lf 878301993364799516) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 9150666010240467468316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980386013) (lf 111060607123476) (lf 16980386013) (lf 16980386013)) (lf 139105067245789)) (node (node (lf 12147925125) (lf 927851487487967304) (lf 12147925125) (lf 12147925125)) (node (lf 67623924949035) (lf 8264979113515059462196) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040927463) (lf 127555295051826) (lf 16040927463) (lf 16040927463)) (lf 3178765)) (node (node (lf 10551960966120767406094) (lf 1080943082922639376) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 58829979639883) (lf 1099000914557960212) (lf 58829979639883) (lf 58829979639883)) (lf 16175194347) (lf 3162443))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 1117015860944044056) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798001593970114710) (lf 1062924286098374664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577880279)) (node (node (lf 9346855575561) (lf 98966985670696) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852236853) (lf 981883680853491752) (lf 7852236853) (lf 7852236853)) (node (lf 12987084341976450695200) (lf 97867541135396) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 14093889000144529899614)) (node (node (lf 5972893705) (lf 1135020368882270286) (lf 5972893705) (lf 5972893705)) (node (lf 8389107741) (lf 7896134315027861192776) (lf 8389107741) (lf 8389107741)) (node (lf 108807456308923179341512744) (lf 129749620555836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391773)) (node (node (lf 270365) (lf 9150593946049359642640) (lf 270365) (lf 270365)) (node (lf 61028197556295) (lf 14966734898) (lf 61028197556295) (lf 61028197556295)) (lf 132507192107241) (lf 3178841))) (node (node (node (lf 900799099506311300) (lf 1080971122617221136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1360147563759878182) (lf 1134992876326158364) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 51133398278219) (lf 747674507984289804) (lf 51133398278219) (lf 51133398278219)) (lf 1153058410315284712)) (node (node (lf 3422724115) (lf 136350381572136) (lf 3422724115) (lf 3422724115)) (node (lf 134152566636692) (lf 1116994970222805032) (lf 134152566636692) (lf 134152566636692)) (node (lf 1876163) (lf 134151425392676) (lf 1876163) (lf 1876163)) (lf 8658067577)) (node (node (lf 8043618171440365453450) (lf 1080987068958376032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 8265123247394833252438) (lf 1630279) (lf 1630279)) (node (lf 1117024664621449416) (lf 129755928952906) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162411)) (node (node (lf 417827) (lf 109955994943512) (lf 417827) (lf 417827)) (node (lf 15101190289) (lf 1826904) (lf 15101190289) (lf 15101190289)) (lf 7852679219) (lf 3440993)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 1116991671687872536) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134419) (lf 8559919828922833928200) (lf 14430134419) (lf 14430134419)) (lf 13724918087124272316468)) (node (node (lf 1155085) (lf 119859854393368) (lf 1155085) (lf 1155085)) (node (lf 92487031319406406334308386) (lf 7896134290838605381660) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 68725718605853) (lf 738671706776043540) (lf 68725718605853) (lf 68725718605853)) (lf 68727732084797)) (node (node (lf 29139004497941) (lf 1080971125167358006) (lf 29139004497941) (lf 29139004497941)) (node (lf 991285) (lf 1135030259721961512) (lf 991285) (lf 991285)) (node (lf 16443580645) (lf 8707908129171172032550) (lf 16443580645) (lf 16443580645)) (lf 3219847)) (node (node (lf 121506572181645) (lf 1080943082922508304) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 1062924286098661384) (lf 1646665) (lf 1646665)) (node (lf 16175177963) (lf 9003074085033454960744) (lf 16175177963) (lf 16175177963)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1080973869248479256) (lf 1400875) (lf 1400875)) (node (lf 65426915254343) (lf 747672310840082440) (lf 65426915254343) (lf 65426915254343)) (lf 139104664461493)) (node (node (lf 3154239495) (lf 927831143905607708) (lf 3154239495) (lf 3154239495)) (node (lf 4094074931) (lf 819750793317302312) (lf 4094074931) (lf 4094074931)) (node (lf 1135030266232520860) (lf 129752305074196) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224653533)) (node (node (lf 5838675991) (lf 1008916280780783688) (lf 5838675991) (lf 5838675991)) (node (lf 138001260044443) (lf 8855337974269622157364) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911047) (lf 13288128572) (lf 16040911047) (lf 16040911047)) (lf 3326221)) (node (node (lf 1564833) (lf 8264952072126085890064) (lf 1564833) (lf 1564833)) (node (lf 129206509461643) (lf 14966620196) (lf 129206509461643) (lf 129206509461643)) (lf 16040943791) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 878297594512916496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400973) (lf 1135043453861691416) (lf 1400973) (lf 1400973)) (node (lf 66526426882121) (lf 9127526408) (lf 66526426882121) (lf 66526426882121)) (lf 16577650871)) (node (node (lf 1224996691971784712) (lf 109964249595944) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 1135006070465789992) (lf 33538661720085) (lf 33538661720085)) (node (lf 17248821409) (lf 909817289648865316) (lf 17248821409) (lf 17248821409)) (lf 2105567)) (node (node (lf 6107144219) (lf 1080981571400237142) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 8265105225299742343240) (lf 1564855) (lf 1564855)) (node (lf 136905372803303) (lf 1062977062656868412) (lf 136905372803303) (lf 136905372803303)) (lf 3473695)) (node (node (lf 6509830169) (lf 819740897712504856) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339945998) (lf 134155384815676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16175177961) (lf 3342681))) (node (node (node (lf 1138699) (lf 89620666875928) (lf 1138699) (lf 1138699)) (node (lf 11745452175) (lf 7896017197248293535772) (lf 11745452175) (lf 11745452175)) (node (lf 121510733439179) (lf 97865930522636) (lf 121510733439179) (lf 121510733439179)) (lf 140754200461544)) (node (node (lf 3422773267) (lf 927848737299611694) (lf 3422773267) (lf 3422773267)) (node (lf 7986405415) (lf 1008916274136809512) (lf 7986405415) (lf 7986405415)) (node (lf 1892547) (lf 9003001990056021557284) (lf 1892547) (lf 1892547)) (lf 8658034801)) (node (node (lf 33537319477261) (lf 1135030262339436640) (lf 33537319477261) (lf 33537319477261)) (node (lf 98530627489893313900199942) (lf 9298167937122211463254) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255266859) (lf 134154512400466) (lf 8255266859) (lf 8255266859)) (lf 3309867)) (node (node (lf 1466531) (lf 123151745089560) (lf 1466531) (lf 1466531)) (node (lf 16175079569) (lf 15570108511) (lf 16175079569) (lf 16175079569)) (lf 16577896691) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p24774 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5a29ac80b0a6913be40284ee8ec7200c2774761900213ba3afc80709dd06de3b081b68ebb1d7c0db47498ec606da393c75d036d04163a4810480171c9c00547258e4a002a390c72100151c7638e800a8e331c64005475783b2130426b87f5107a1d5c0ae818b10761a1435787f310921e4c16883389bbb07c428b8ddc88f7130c23d4445898a11121eec4c707b90f6e26383da87c3131c1f0441986de1062269c4c109a501f6265807c8b730d742dc4e5583fa395271fc35d1c7d39de0f18e129c4b16047124e0786e6381a704c3731c1138363078e0c9beb0dcc6fa4df183d237c26e8c1ff1ba137ae1b58dea8843132c2104dbd86ba36f26d8c4b51b610a261b08288842307e410843ed899e0fb2244c4cb09110f2e1b983ca878b0dcc1e243c386e60f0a184c35f06110c361af830c861f0d7c187434386ba0d0a1a0c35d0681089e0fd8226844707ec111422983f608a2159c1ff05650ade0ff82b6884f0dd4213422183f608821cdc3710735115e266845688ab133422a4453899a114a183c35f060d0c2e1af830a857707fc15d42b583fe0ad215cc1ff0571096e0fe825a873b0dc41ce439986e20e621cac37107290e5e1b88396878f0dcc1e343c986e60f22227c4cd089d1146266845089c31324270449189961242246c4cb0919122e265848a891f132c2474da386e6368a729c3711ced14362868e5285db14941764dcb899a372a0d5c1ff0355375e1af8dd69d0b147c322475590661d52741cdad044e14f41d84e818a3e15bc27e86449cff092c1a04e7d82d2068273dc751105501f60b9807c9cf3014402e83b09cef01742a3839c9ceb07fc3478689057539ce06780cb004d007627f801d04491356260870909a9369625b84e095c705c46d24a25944a27dc18a8ae2944b0c9c5124e71864e0c4c4ef4e6f8d1a12d43634e6d8a3a15ca3adc7a90eb5395e0f28e568b731a3c1a144d9898213622dbc5b90b6e143a418c833106139ae194832b062e27ca734c0b10351399e29e856e9ccb014401c80749c9f1b6c37186c29c9b393c7264e6386ea10d2730c1670156068272fc70d0b461b1272ec4cd0cb60e3422a4e45899a36b4722865b08a9396e1d883e3073939661a58a329caf130438484d51be60d9a72ac3730b26143a729c4ff003a089a1a2c35d0689394601d805100e920262be808309de091c40487818f3a1e02727c327062a2bb2726ca2b0626280a725c015003a01d2724c01900e9095e15d802704ae391e0b883469c8b01441134e438a8a15043794e4184960d0a150c1f7054138fe3478344944b0c4c5124e3d8a5a01242ac807110221cce3f8873291c7238c19388989c7707ec29e82229c7302e413d434786ba0d1a71bc35d0d1e0d1a71ac169034d38ce2e185bf0a1d38c621d84729c5f07d404182489acf360c1d28d66992311ac5af4b6788c611742308b66991b323464883cd190d2cd66d58e2f062a0cac59a4e2f9b56287c18b8a129c5b010409c4e2b8dc61b6433e4e29879e362a713c35d0c0218141a14e2583ea02241244e238a4a19126e2c0f9006a0b946e68dc502491d463f887508ea71e743a94e2189f613f434d4dad8a8e36b240dc6f90d06166424d86b10ba220ec41e881a9c27130438284d68d9b02c405586cd00aa009a176c1f905da384a70fc517005e377a70ec7770ec9386e700870b0de538661b884cf099a0e7270bc1510249385604482468f1320d43c44e1380820842708c2370462331a707c50f0c4a169a706c117084d382e1b8805701a60e72704c0910789381e0b5816707891e0e42487828313130426b81891c0b1fd4701c83d0ead380634586890a1d08960fd82249b5b07ec6d64dff8a3e18cc2b74dfd836603726fdc68d096a1b226fcc15f08f937de2d8821504f537d604883c888431a44210848c9be71e943fdc7fd0ff537c626484b909c137be265835d0d321bca6f6c6330d8d06ae3078117056d06a60d481b9035537ae299804b070537a60378de78ece1cb641b872c9bcb0ebc03c467f81d202d233dc67f0db619ea6f1c23b040d08160f882049bc307c4019820a9bbf07c46eec2e10415205641788149bb70b846ecc6a50c41375e32f81490615375607780788f6f1edc41a87649ba703a403b4dd18c1a1a6415c4dcf81f2049a6e6c51b05ca082a6e5c65f0292114a6e4c36f0bea03e420c4dc7824e37163b5874f902e1d3a6e1c6710ce61bca03ec68d091901ee03e800d00f536fe1b98dbe9b8336ec09c4dbf8b26026c1e34dbd8d2e0d0a6ddc109020e073a6d0c4cf0b8a0fb2366c193033202ac0e781071b411b2e36586d90d9936860fd80b5004e064c0cc8da09b5307fc1758da88eeb20342ac47298e521dd23b9c7730f671fc43d94db98dae174c423884910311eae41a87b68e371c6c3d547cf8f5620d44064777906a1dda391c7230f9d203e29683808e3f1c7c407478d8e461e323d6c71f0f591e2e2f585708ee320d43b8477b8f1620bc3bd4db78ff21d0e40f87429b6b050c0a380269b6705140a080269b631a340b5848c9b5f02e406f4dad80ba089a6d5c31f06220c745154da98216181415b4da78376070c0d34da382ce05ac1e44cdb837a07140d3420783e2081a160ccdb1b46339c1608d2a9b4b1b8436c8251068d336e16b82bf05a6336a6d1c2c505b633526d0c059039d) (q (ReplayFast.packedGroup 6 0x3e061ae835f1eff045c30782ba9efb161c2d340018002000c124877b05453dee30282b496730d2c59c4f79866638be2be8e2e94f729ec1a68a849eef0e94296804907053dd629d839a9ee717f408184169ee3054c0924f6f900e1daa7b6c01104213dae092874f0ed6082a7b4c51b0bee20b630f882d0ede082a7b3c313062a27c27b2c03b1ec714941084f6186be0d847afc05104413a762d885d08c1b1c1c0f08e9c88af109422b46098c1a18227aec6850d613d6e01a82029eb318ac31e8e329eaf138436d84548b1316242d34eeb81863baa7aac7fb0f3a135c0d6847c9ea700bc11b851b05b63d460388de704113d3e0ba869909193d3638586330cf13d2e3898678818b031406380269e9312e47a3c7131d153d160ae83398d0a0ce27a1c6fb092e135a7a0c7091e7f078c26c4eb9894a06326cfc3511d7132466d98027054e0c2a5bec5af0ba12d9e336866b1b3d2d865b08a57147a117c5264b6196ce32445be4a5194a22d8279ec54d164929462338a509e77052422b4b619e722d842348a389e73116c22e8a4094a3119422c8a509ae705940d04115991a20d46b94111822a04440e74f3788b62792558c4a1094612545584f358942128c4f64f33826a0682798c3af0ae93cbe37e868309363b52796c169068d3b8615e8f1d05811e563ca87a09d37079474d4edb894e166437c81d91db63714722481983aa1be40518ee08aef200440c45758aea13c42bb4dfd83aa1d143ac8dfc9e5736dc06e4f2984960d1a3aec75d01b905360f184c101be1d043a187270ff2053426c4f278836114a792c5230c893c8e023821a9e43076476d4f1f8d061ac23cbc79703153c7608582b29e37052422a4e458df6391278cc16903493c5e00c81389e2b1d243e4475b8eb606323cbc7590f2d3ae60ae86851d7206326e2c7f90da237123abc4a50ead3c4e38f87629e23106c6e54f0f8d2e094c1a34ee986ba3ba2786ce1500e909de3c182769e1705ac25781a69d1f1c3c7474f0184a23c02784c4d71b6e3b72783c7e30fe93c161b3818d0eb21e92770c5991dc13c0e02082109e030abc0134eff849638da77ec16502ce009a3aec7430eb93bee3f187c0903320642e84ef982ca04b40d24ef78db61b8c3644ef58e1e1a3c3644ef38dfa0d3474e4ef18b4637ea777c6570de53bb61da8eeb8b6a0f7a774c693068a182630486f284f316d413c4ee780a601da772c697068d2b7634684ad0d91287e50f8adc9dc712dc36448378e1e20da770c0b90b6237b276fc15d06960632757c3571d5d3b7605c80dc9db7129437d84d69db30d5c75b4ed78dfa3b561b386b110161e82769c06501bd3b460f28e3c9d1b3a342e84ebd8e0e3af2767c1b31d393b36032846701c236dc26c4ecb8f061d02764c687076a11f2763c24f0b293b166d9830c87c3030c1f04eb783ae3ada057c699092102a605780a9004d3b0e05c8e9c9d8300f405a4e9d86ce3a7406e4ebf8b623af67508e930ba13aee2cc86f9094e057c34183b50d621b3c23e4eb98d621d6e3ad88449d6f129471e4eb582c611f250fc327143d3ace02882249c8b391426b4dfd9bfa0632758c53d04493abe37e83669d5b05ac2474eab8b5e0f7a754c54707353a9e0af849f1d4b1a0c23e46cf8f3a210a2eac1750d32123a2e7c5d50d9e173a751c1d909ad3a860eb8e9f8e0e0d9a74ec7450f493a6e38483669d3300ec1084e3d8e1238f274bc8170ba53a56346848e9d271e9c4114e9183d61382747c1eb106d3a3674184d89d1707a42704e899c2a01e2743c4d71d071fec4104e7f81de01ea72dc5b504f5393606f8ddf0ba511ee341847a9c8b1ac440587f49c8339dc6db80de9c7b0d9c3d287fb09ad38a60208e178a42084270ac04d009e073a707c51d0add37e60db88029bdb03742e88ddf8e8e208a6edc01700e937361c384549b8b205c2e84daf822e183c15c425783fe095a366c03d0d9936961b98e5a901307d4404484f8a46383a426c1fb1d05212e1d28e3c831307640c4484983f63912423c02d1c2d20f628d8dda90770d7473f48378992369241ac3d11c5120ce1b08e40905f39ac726482983e2371240fc5811c2920762618df8901f0dac40747fd806a37323f8c51b1bbd1f9e3858dec853b07dc14e420383e2080a124c1f50491091e0fa824687730db41dc47a983c236ba26bc4c109ad0df61b5837c87070dac1c1421b83e6086a10cc1f3043108260f88208848b07d4122420b83e2082a151c1f705450a7e0fb829e882f0dbc20b437f86d60dfa1c0c36b07010e161b5838488270dbc209441586de105223cc4c308f111f6261847c87bf131c1ef47498f521d223d3c7a90f4d1e1e3d487868e8f1ea43a341b78ffa06da3acc7fd0eb11f1e3fe87c68f3b1ff43f347458ffa1d12005c79d00151dbe3ce876e8e7f1e7439f47358f3a1cd23c7c79d0f1d1c963f887248fbb1fc43ee473d8fe21cf23e8c7f10fa1205e40f881c8f8b207c3e24105906604123eac8330fa9202e41e883a8fc720f43f14795907a1e52400c84910011c9e42487268fc321243f047bf90921efa3c9c8490f25201e40b88288fdb205c3f647db902e1f6a3cdc8170f351eee41787ba8e7720bc39d47d9906e1f623c8c8370f211d8641a87608e3320d438c47cb906a1f2a36bc84f0dad201642586d69007213436b4801908e) (ReplayFast.packedGroup 6 0x10ec7b9436d8c06109a08cd00f202e0ddc26484cd0996152c5fb836d02322e641d88151147228ec51e843b1e722fc431984291486125c5fd4119899a132c08c8bf10c06109c0089013179104661b6811b179203e408c8bbf0a2a00d423b8dc717b911de40f8ba7179e2f221b6cbf7201e405c5e483770a960db45d98ba7085a2fc421d842f17f611dc81383b088ef13342658b5d08ee400c5f54e1d8c0a19125e7c0511ffd207e01b8ba68a1b07c43fe8e1d103d04660fc840b039a0724375803b00a2407c7b28bdd06162f5c08c82bd0a1a08842fe8027049a09941338bcf174e3f74603502b8f661db2807c4cd099e403a6f1c02f1bc540a60778e508cff00dc047867e9ee303e47b8502780a24002812c4270869408e72983b0a0431cb43a64125806a049280fc52505d23a6280ec7350f693d460238f50a03713242668feda0363fb450d501b88b611a450c501984d22e9a7fdc2651ff5405e1d08bf69ff70db45d34f9b83ea14447cd4e1982160b9c15c84f504210db61b68fe917663004603851106da3fec26584cf202e10ac5fb9019179e40445f881f50afa0dbc3b188090f5a09bc1e283c3002e13ec70c8be5074210ec6f58225179140662158bf10bea10bc606501787a62fea80ac01f0271404e0288feea00f1e2414f436d86da301c1e88bea9fbb0ccc7ee4de38a2a378a6f0c515040d0db68038bb306da099c5df436d885610bc6068c010a2a07c48098beb17e240445eb836d0bfa0b3c6f087650ec216041308bcea02730047fc842f04ce09845df81f10a2a404c3b28beb181a2fc48088bcf06da17d42c08760a02700cc28a8239040d305e334866d182d3c5678a83dea0231334267852f0a5a403e5e48e5317c9403608582b8a0173a0c2e840d981b21d22804c4630ab1378628a8de0a00f2fec1e78beaa00b181408582eb0571400e26584cf1c11400601b8fff81d201d273dc04b0a660e026e7c5f51cf6373a5b6c46916d91c8639187209ffb140c2134ffb8996133c04d859307950f6630282b887af0f641eb8df89ff313342658e0c9fef19043634e7b9cf6188213cc0c304f13fd60ec8ff389ae3a0c2e94e979d2e1e8a7f8c05100723fbe07780749fdb118c5a14feb861620ba706c3751c193fa626584cf1fcf161c1e14f0580a60e5a359c6fb0d6512ee38784bb1d153b3e25380a303aa1be41ab8ecf1e093f9634c8175068d3b5637e86831da93aa602e8ea89fc71c4433e4fe18cda08cc2ac49d793ae274a10cc04b04313f7e13e82249fbb0a8c3bd8e2e9fb714ec1cc4f979f2e104a7ecc2e30302373a7ebc68d09113f5627e82269b8f0b7c0c08dc704153f4e2c383c69fa3199c2aa4fcf8b260f227e6c4eb077102061b7810101021c627e5c52d074a01241c04dd985c637640c0882b0ea2373a791c52f1e453f2629683a50ab13f1e7cb84149f8b1b8c36d863f0d893cee32f8f3a9f8713cc27883e307323f0600b83c69f7f00cc0178c1a9f7b09440b883408003000427382050eca1ddc3c48fbc80030a7c000878d0ed6080a7dec29f053a13ac00382489f77075c7824fb982a201c27dbc00705451e663c487989f6b11fc1e24fb381723bce0f08ef29f630ea42b64f5b86ba0d7c30282e90569203e1ae835f05ce3c72035c06b177609945d1406b852a06fc035851b1ef6302415e82eb175e08ac01a880f1eb61db43a8812502a62fca7d0c011003e02d27c0c83d1ede3772407c0f3101d2e56262841680d73e8414a8ba3175e3ec47c080d5052a3ec401a81bf045608243b6873300d6039c5ca406b808e053c0354fb1857a0b947bd4f8184d2300c5ec80351f022fb41ae835f04161db43b58751100e376460486050576004400f8dcf02f202d26ecc5f51bb13e860df835d06be36a47d68f1d0bde0af45d1822b040a1dac4038bd9181209a441e8c029f3f0a442b84a07862e0cac5034f9d8bd615b27b0c011003e39ae07680b49ba700dc6e94c1386c20a4a5fec52904452f862968556978b0ccc5e541bf978a3e3c0df480f81f20d741af8f8105761814609426b810602145e58f9d17cd06fe5e28f9f17fa3d845ca823d04522f841d280490a5a06fc1ae835f06c208841118fa1002e13ec5e9825b03ee2f2c7d88e6b0ab2212c406802d00562ebc5d182ed04d630242fb880e9cd70d7c7354fb18dc20d7c376814f105e2ebc1768676837f2ff47b0835d037e071c1af83610a22144c6018c09172a088411182ed1f4209ac00b84fb175e2f4c5d181a104b62f640a7818117960ccc4f04f9f9f3e2ff428a8bba9f5f13ec2d34f9f9f3e2f127d6c35d06be3eae08582ba9ecf3d9c5674fa9809201c27d3c66316693e9628186449f470b1c5ec4fa186ba0d7c1b0822100320aec27e82229ef70d741af8c091ef62f4a7cfcbfd1f3e3d845ca4f9f9f3e08ec5dd4f9f84522f845dd852d074a012401782070eca1db43b3871b0e661c7c1c180710ab2118c5f94f9d86ba0d84607c5930136096a407c52d06d61c6c3b0880f0b0215f41ea83c7181d3c4e78985589f3715f43b04f9989f60f1a7cbc7230f61275e231846913a1274e4e989a108ba275a7cac31713213e4e038872d0ece081a7c8c7d10ed908a61af83610a8e01741144f8f86be0d8471d4f8d802e02d27c5c15700e13e262f584009f0f0f8c6df4f858a5a0df27c1c47f1be9))) (q (q (ReplayFast.packedGroup 6 0x8c46684cc99992347c680822d18e133266648c37045e3112664c23b1991444e1f48400a223099c61450fd8a7e0fa42e350df95fe2c044fb910321f93a4e8598d4498df31bc74f4de78aa6154452d4c6f9d2643e2620c07d1fa530ce6208c33045e31ba666ccfd046a3332667cde70405332666882351a01310e0238049199130d61d883f321bd30a66678c43186a08cc6144c43847208ac6214ccf847a08c411b8ccea21f145428c8d8ca21b1504112510b8bee1882884c5f50c4134366868c55185608bc61c4d0d9a1a339411a8cc49a1b08b411d8d0ca20f14dc882c51d0ae143061a590c09fe71c147f9510396062bfc23489f688cb440c23284671405440e4ff846b1639440631a8bcea1ff1b7437490f09947053c65142098a32082231fc63f0a4d3a5e3838e971d4143060ae8fba950f430454350fd8e0a077c74650c18656430287dc1e5217f07744504abba17e2aea325c91b129a2324496896b0c96127440250bf865642fa87cc7070ba13a0e74185ce82b307740ac50f7826a0bda87ac7051d1937ce0f2870909b237cc74d50f38dba1ba431a8676a1e318d433c45cd8e0e1734877ce931d3d43b60f281dd03ae279a544d0ed069a0d5c54450ed96a20d2c55a50eb822e10d285ec24b1e5942ee24d90ea950f2a1c18a89ea96ab05bc85d4abba17a22a2546cabb069a0d5c5464abb95760d2c5aa4d778a463872646c4a109ad1bc62c583e507851bbe37886ef0b1a096c5c08093039d20d625886c2822b323408a883507a635da875c6fd069a3b243678f5ca1d311ac6b3421b8096086a873c135035143962cc8f5ca1c706ec27050e1896e1b1a86fc53f0b8d437601b80b493530d341ab89a8a1b71b9436e84b71fed43662c185a6a1af079426c50d58b4a143a869c80b0d554286850831d063e2682850ca1f0656263a82bc2a521420d127cac04b20ad27164e2832b1f2927164d0831513894346868835506ae269a868c9ab06a6270a867c39300bd43366d78dca966311745984b2f88d2118c59750cb821a10c2864cdaf200a10ca863c013004202d27c6c00d1f1943161548610a18704ac0d050c1862e277a85fc317112141e60199078a17b0c544904fbd854a3ef2858cdaf08692e0604b90b0949f2e0485e8a4f14a942f6234846316f5293e22d8a4ea177108c24850b98b32391285bc605056d031e063805ea16b0c5c5144d198092011c68c441f883e114a859cd49074e3132858c58d04b542ae29f839496c313c48554a5194a22d8283bd07f20ed2a3e1a4835306aa2a3a857c01704b5426e302909aa15b42bc85690b108b624e2857d0af12f942c623290aca15f258c22c8942a15b257422f893ea15713cc2e350a986a60d5455d50a78b160f1a852c6051c45428e046808b039d38fe1528e3f2143070c185509f886610dc3018644a13b41f4218509ba0fa10d26cdc6691b3541061569040a1331904362509790c20c6442a504b8a7e412a84ac5370ae1424e00d8398a12313f428185c6900b131c76486871009423e18e8a1e8f331e641ad508d86160c240a28224a1170e1c2275089807a04e2843c2a5068942160fd81ff061120163f188048f2f14dc2b745c19e8a0d440ae87968b7b17042de5083855a0d12840c453089e051c1cc507f86ea0dc4227507d83fe0dd4307850ea0f70aa418550798a32081a83bcdb508a941d620e8dca9df73b2477d8eec9d5b12d4756507382920c3a838c701164141be22e8b10a0db06e42464b4f86560c545a7506b896e10da834c6490889419e38284d8a0cb1c142694d679ace317a831c3a519d141866dd814aa0bf0cec0e7505d8c86149a82dc113039d41666388c6907a2307a82bc533070937a60178de3074a01246f44f2182920c3210cc533043138163f187a08eb7057c3ad8f1e832331946b583a31b09063e0c781ad03212e262528f211c0a06421a7c6fb069d2e065c48a5b08ba2e0282ac059044d414e500831515d541465008b2108c62c3a827c05d044941366778c2d074633a2825c3e900ba0e6203bc00f00ed412608582b6a08f0e946b550458222109a1d6c3ad00a63f6a821c3af00f541060b48344a07f1fe440b85ca9a7b0ccc69e503d99d60f4463a4077802e01da81dc1e7034140e60298398a06317dc07b82a28d9b07ec3664ecd83b63b32761c6572061376628b8dd89d73076475c4ebf8e0e3afa3abc1e11d850d3e1a7875699b314dc66c4dc783c6371a81bc033040d3f660188fd89ddb030c7764ec982c63b2276ec1e11db938f60f18e3c9e4708d479144578cae115a7a2c3511e893abe0eb8eae9e1707a478547fd83e21ff26d8c4cb1b6140d681a89350696234a81ac34d06ae22e2123c0830afa091a819c47f079140c628585091b6a009c1c784549e37197c78d502f8a6e14e43794fdf8a7a3f7a809c4b3202540b61258fe4a027106c801c16b09193f7627f84f70ad93d9602d83969e73070c0dd81a28797162c1e54cd98b0614742874cab8a7e0e621eec057039d0b2605d83dc858f0b2465582c719450b2616f82c919b13cae30482b8913b133c06481ce9137226c44e850e9dbf075c0f081dd131125864b0845d12f5373e6a383cd1a8116f62de850e9b8f02e47958e7697bb026424283c8979f1c2c33a4bc98c7619ea0c5c1d9031528ee0eb8ede903f00d41728dce88ef) (ReplayFast.packedGroup 6 0x2f6630482ba97a713d42d34bcb886e40cc21a4bc5850608925ddc44d073906be5a78a5a81c300e48b040db81b606bc0704baf827a1d225d1c3d11b092e2e0e18344964f1bf40af849f1f752b3e05d860c88fb135c783847c901f1a4c841479b8df243923c6ce831ced1cf631a867a8d43195433e44d988ce13622fdc4fb0a060ae484645f9a0c2073a2bfc1fd03f209b2272cd3b059a33021b2c51d05fa169a1adc32714b50bfe1938a5e85fb13ec279856e853f13fc27b856e853b140427c856e84d7141c27c85a6848b141427b85a6842f07f489942039b9636b20bfcf1b209e3c8207fc35f0282416c07dc655061501ae153830680073bf40d0400197b20d741b080011796303c130825f17ce300c1e88ba2800303fc15e80fb177606fc1ae835f00020ccc5e98f7f00d62fb40198003181240145d7822b04061db43a88f7117e5000e07d800106662f4c0358bbb00660d7c1ae8f7f17da03fc15e87f10eda1d447ec8baf02163eb45f9400186be0d740008bd31efe2fb41b780fb177601ac019826b01fe0af40df81f3171608ac10187650eda1dac3bb873d0f360914124827304e215fc001821705fe0bf4392808101e60aec3028c09053a05fc0db836510050a761ad80a50d4207846fc400381f62eec0df822b06ba0d7c570400181fe0af407d8bbb037e000c11582fb040a1394000400381fe0af407d8bbb037e1d943c482fb200e000c14e40ff81fe03ec5dd8fa301fe03ec5dd81bf06be08ac17d8ace81ff03ec5dd835d06be2f4c7bd806b1e3a0ad40198baf0bde0b947d3882c81f7203c5e98b27171606fc17d82651746099c12e8bc517b2300c5e582bf1ef20d8c1b2827304e21df43c6829d053e03fc07d85fb0bf237e2593cb27101e2f4c5e2c25d178a2f62407c06b04ce300c4078bd8964f0d741af8361164e0c4c560480f86ba0d7c7bf8f5b101e2fb46048dd9175d3eb61ae835f05660bac7d68c090bde45c28c6c1dd03c226728c5d0d50d8946262fa8418a30f413c0698546a30b05ac0f484af0349460e329844e8c6f18dc313850ea303079c05881a6a2d314ec1ca416f82e605ba422c03722d11ab642286aca2ff148c2d350038d22143c1dd848e8c0318043019002a2fb05d434c8344908b21143d38366a2eb194c6e6513f86e6148c8ba416f82de009a34ad13f0a1d02be0ba80ae8d231a4434a850e9f233e44105517b96f60a444e851798b3230128bbc28b209d12262c28587091145d62c3850e8b0300cc3f84089898e130c0448581077145ce70f8bdaa2e319ac416516fa0563e128b6c5f5082545ae2fa84c3098a104a8b4c091004d1f5e26284c102a211bc8b187cb0fad459e3ed87b09f0b131c2628f84a2cb1f6c23751638986131407c8414a2c30434013515f837611420b0c04906fd021e3bb80870492058438c515d805601ba8adc6a50a2e166a094c0c30251401e11582fb040600043b284eb200d3f3e31286310b7922761af86550de5159604d8fce8893112444e454780ba151a2afc5650abe143a8acc2e5059e32a2831cc2d20c633ca8abc9ad00ca27c24deca1700c626f22a3c547073145560348067131d454e32d8454905b146c416460b8c16181c37951518a7a089a8a7c6010bfe1bca8a6c12b026239ca72dc0c31cb5452e28e856ca2931944327850ea1ab168486a4e4d83c202ec38385af1c99451e2b58fe2a0d304fc2319068a287158c8a15145877a0fb28a1c5691c01450638586c29dcf0eac773513f80420f2289ec65308a944ee2a186f2a27340bc2b651378e26138289ac54d15b544ce0fd8288a2630784637436d886e0db4219405780ae0e5a897c1e106cd04a62da8eeb025209ea849c501212544b62d78c6ea25706f40e280b12076430c09880c4a253163c1e151278db21b8c33c51258c66159e25e86ca8ac315842b38e00a19b43346eb51238c821b2a890c6350d95447e3198bcea23b15942af8e0082531f1c3c2411982323002091c1290006048a7fac7051fe9172e1da85af0df2166424d86830b9620843ce87c708fa446e0d983dea23303e407b8d30a22f0d34533511587ca36fa888c3270626289a55cc34d1571441e2a885ce903f146c40f4dd980623762723c2511c8d429617490a4a0f7196483d43e18b6a0f82820c69320813ab63468eac9e43197c790504f8a8e413a22bc14308ad3c562638f14a207190417b4cab87d232aa86fc5d7220d25862248426914322844b088a691434264450846312b54266234845b1135171e58e8b0d08c627fa29bc5370b8d41961c38f1a803b03bc00e500b9ede188a68ec1c3091933366848cdd045e3522232c46522050076148801c986b0ca452b401da1b60072619c705201641922a0cc33199a08ec1168d1c803b1b9436e9099186a437c88384010b8a150400e91108a83169488885c50dd207ec88685410b7a016483d511384ce0bda61acc350dca1b7484c45418a82088a743c7051d0e174287fc2670d89437e37286dd21be4262879cb03065627da86fcc35220e43cc2cb85a92226437c2328d66a0df41bc501845b13f541be234906e986b160c87f85a50f2e0a2c61a503f854a16e268fc705207e135a680c537183f14842b84c19983e08cc60c4c459a0231c41198c449a0308f41188d1e99a314843cb4c379a02334461b4d0199a208ac6224cd1846e)) (q (ReplayFast.packedGroup 6 0xf4c69a84dd01020e7c1e88d2f03e6101c1ea83e31a5a0124201800f0022105c68382931bb21dfc3d9837f087234cc21d8d3108fe3ff4819441787a234bc07883d31a6a137420383e31a5a0f941ea8061037a02041cf809f042639ec3da876f082e010c226840f84ba0a22201c3d11a5e03c41e98d3509ba07cc20383e31a5a0f941ea81bd01020e7c2018e7b0f6a1ca4207844d81e20a4a208c2311f15103e109826f05120864116871c88070f4469780f107a634d426e81f3080e0f8c696804907aa02041cf8d07080608841138dd90a521dfc3d9838088070f4469780f107a634d426e81f3080e0f8c6968d07009206ec201829303f60f4469783e31a5a01241b583d5005602041cf837304fa3764690877f03ea020c3d9872506fe03cc01383bd1a6610ec69884270c0e0c2a201c3d11a5e03c41e98d3509ba101c1f18d2d07aa02041cf843906fe1ed414987811bb107ce015806101020e7c0008bd707a634d41e88d2f0b9217ac2ee83f10bda34dc28880951a5a34cc0aa8d071ca6213432f8dcb0de611fc89441558a5e011c11a88110aad02562f5808100c20ddc1d8408187a634d41e88d2f010214447838d33012a13740aa8d2d074203c4201840907aa17240f98c491f961c6c406823d0aad07ce04a80f100ee103a0aac4dd07c603c4201409587a234bc20780950132005c0008bd707a634d40e781551a5a0f8c6558f1d0732113427d83c309061bcc26d85ed080105560f98d071d1231241e88d2f081e026404a800117ae073c09d8d330136348404083d31a6a0ddc0aa86671a7610a4698843b1d0505561b58235008e00ac2be81f50a22212c7e48155101a1ddc38d8087048e3f2c13882731e2907ce0408e89189208f47448c4907a234bc0f98d2d009234cc04083a700563c1c28884110efe1de43d987330e3e3ddc8048070882302041e88d2f081e026c6908d331d1231240f98d2d00920dac10983a70056026404a800117ae073c783857d03ea007c00b807f0a2203d46ec87531f962bec11084fd0f6a1eb41de8149084e002c20887629d130f44697840f013200045eb800f01de3a2278ec3e31ec93c1e297852d1a0e07cc696440f8102103c6838e7f189208d429785111a660e9c783866d0ab13c1e73f8c49010234cc1d3840f1a0e08d4023802b102320443998f8a9ddf100c14884009d070e9c11a802b0a2234b47bb87b50e361ca439a880d1e463ea418c8fc89bf308bc38ec25d19ad103e1e88d2f03e634b41e98d350a6202040008bd7081e13ec72183c709b617b41ea840901aa03bc62483a500923f2c3da8735047a4572207c08107a234bc0f98d2d04261c743bf840f1cfe3122207c7b30a5a0dac28883d31a6a0f44697802b00923f2c7bb83d5025236fc1e28d2108fe07d404188091a62103c392471d84260f4469783d31a6a14c46ec822504463acc0228019189203d438e8d210b262f7439b471d87a234bc0f98d2d01023f2c3da876f0f5a00ac1d2852d06d607ec28883d31a6a07d4041857d1bc61c743b18cd70bde37e474184111e36109a208cd311e76103c2088b5c9d0717bc1b9847f077634c428785f50a4a34ea6fcc3c508fe34c479d840f16ad03d61e88d2f07aa04a46df80f49bb309bc13e80f5848e3482040c3d31a6a0f446978d37010232a407a8d070a7a17ac2b884f30a42302466b87fd0eca1ddc3e58753079240cc23a9119231234c23a9c3d11a5e005c04d82251a4209bc12345318b1e120c1e441f387c6151a07ac3d11a5e03d41f3875301ca101207ac08119520f4c69a83d11a5e14c46968533009603d41ea81f31a42164c04d8565206611d488c8d311a6610ec7e383848e6f0d1460741f39a6e17ac1e98d35010232a401885311a5a03d41ea808307a234bc39b804b0a660dac0f9871d0f5a0e0473f8dd918911cde1f2911908fe39fc88c80f307aa012c299800117ae312439b840909a2136c699860b02a20e8c2138381087228e68b287b08e6f31241ea804b0a6600c406a8a39014a1cdc38d83811bb30e8c6994a398302349a07ac5311a5a012c299836b03e60204654803107a234bc6df8d21010615f46998753080a03540778c4902a20e8c036872b0e5e1ddc38d80870e321cec123838101ea0294138827302fa3c523a9c5eb1a6d14c669b800117ae0f4c69a83d11a5e0f8c7ed801700b60f1424281cf09ba3e22276c09507ce0f1220bc0410072335c62481f1845a41e2040c0811a6d03f6241912881af17ac2ba408180022f5c1e98d3507a234bc0408c49007203f43c584f301ad03f61e88d2f00022f5c1e98d3509f6035e5ee80ef0bd6102426e8e8881030f4c69a842b085e34ec1e88d2f0102035c69683e30a760e5484086531f39035e1e98d35085610bc69d8d311a660ddc21d83a31a66055c3358a3923062902040cd310bea34cc1e88d2f0a423f0c66b8d2d074608dc21d8049006607c41e890790eca1db438d87cb01021ccc1c1837f082e3ea4037853101fa055406b8f14824317d441640a182a203e41b7803100920e8c21d8dd909da13a41c187b50ea61cd40058121014201b26ecc15101f200c4024843b082e37643e94de987c60e626ecc7530e6a0484051806c9813147c69d475b86963a8224fc49f0eb5300e11d8de894f72a3c53d4bf38a3a177c2d34bed812239aa5f3c4cd1ddd) (ReplayFast.packedGroup 6 0x3a1a043c65f20e502060ab8fa88063011c208400981e60364040800918920eac6968d33006234c421d80871a6e14b41cf83d11a5e0f1c1ea837d0f6a1dbc0508d07012a00ec66b822f20f10286040800918920f4469780d9078e0fcc1e98d350b2e027c0508e5104d90366040839f0012312469980871a6e0eac69680311a6210ec29683d11a5e13ec2c98d2101b211d407a8d071d6609bc123877f0f661f441c18005082903d61e88d2f01b20f041dd8081073e00246248d33010e34dc1d58d2d07a634d407784ab080503661e88d2f01b20f14079c00f012b000404a800918922f5c0798e151fdd03661e88d2f0b26000404a800918922f5c0798e150102165c04f83f301b103ce040839f0012312469980871a6e14441d58d2d006234c421d852d07a634d41e88d2f090a02645ee8565078a13ec69083d506fa1ed438d8781101a091c1378eb31fc2341a018c0871a6e02040048c49075634b4296836b1a66144404a839f00022f5c1e98d3507a234bc23f856509da348408881f5010610a469d866701e6056c0e1809917ba0f1428183d50856109c65484391e3600c41be88490f6a1ec438d8d070f021cfc3ed880d0096091c23684730aaa002c1388705023a053405240f3800202540048c4917ae38541e88d2f07a634d423f85650b2e027c07780d980ea00ec1364009810e0254040800117ae0f4c69a83d11a5e01840048d3108fe13b408883b107c60f141e180990a0625840e740a18b26026c13e8bdd0a621cda004c08700c202041d880091a760dbc205802b010e34dc040839f07a634d41e88d2f1f0e0f8c6998d2100de07d40418d07046a011c0508719223210bc65440a18e561d940388de302a2335c1768ca880130dbc20580871a6e1444040839f07a234bc2fa80091a5a3e1c1f18d331a42199c0378d070a5e08d47cd877480df080c72940098bea021c69b8009009214b41b7802b0a220f4469784750aca34840fa80830afa1d8c3af87ad0e4a10347bb4009810e34dc024852d0bea0dbc015851101020e7c5ea83d11a5e028422180091f960f546df8d2103ea020c2be8f9b10121d7c395812904e23bac39282350f92040406c806e801317d41b785110f6a1ec43d9876f0e461064004875f0afa378c38e8d2081433e5c7bb408781020e7c1e98d3507a234bc1d783a9189234cc6968049010e164c04d8dbf0aca40cc1ea84751a6210ec1bf87b10e4645b404083af189234cc1d48d2d07a234bc1e98d35010e164c04d90331a6202846548dbf07aa0e7c024843b06fe1ed43b783f10a62445469d821905da341c0f88cd6810f0f4c69a83d11a5e34842f5808701aa03cc07a847f0de213b4082c289052503d604083a91a5a34840798d070a660ebc6248049005634cc1cf8d3108760e0c3da8735082103ce04380d50bd6020c0fa8081075234b41b583af189201240158d33012a00045eb83d31a6a0f4469780f50efe1df43d987d10e661c9440380f302aa0a14082847508fe120c6988219087645b2082c53d0bd60ea469683af18920124699839f020a213482a8017078a0f241ea850305fa0dfc89e843b084e34c2082cbd7000217ac0aa8285050614f40fd83a91a5a0ebc62480491a660e7c1b9821d1e360414182815700e208dc66b85210ade198c0be800f04220af469381f30d2a17bc3148d3b0a2e1a9430d41f38b1e0efc37984db080d05f61b985310792009c6e18503008240920aac53d1c76089402c8055020b073c5ee80fb05f903d604380d50bd61132043c57d010607d404083a91a5a0dac1d78c49009200ac699839f07a634d41e88d2f02aa1cac39787770e36021c38c873b048e03cc052826f020a341c07a853d1c760dfc78d908d0876196420b8d30820b39ec6f5827104e63bac220843b1e2a1f0c0be810482ab02041d48d2d075e3124024802b1a660e7c0ab806c812b0f4469780f107a634d426e81f302aa341c02e8d2d00a2312404a840707ca005c29880810762086429483810d4a349a294c1f302aa341c028805d01e234b462480950eee11366ec8292882f11fc213438187a234bc1e98d3503e6005c29881551a0e017469680511892025407884dd080e0f9410c85170c2600ac0068765104a349c3f88cd70a42399c1088663057a0bcc30d85f5085634c210cc00117ae34ec6048dc31ccd055607883d31a6a1374040839f07a234bc10c8d2d07560ea41f18c491a6634dc203802b0a2217240aa4219842607cc00b80f107a634d426e81bd037602041cf83d11a5e0ddc02f83af1a6634dc1c087b50e52100c1f283f1052609bc1448df90431100e20383c50b9211fc20b8d30870337ac73d843b07aa3ed469841f3810207cc62483ab1a5a100c683804b075e34dc29680f1073e11341ea83f107021ed43948075052600ec1378cd7045e0862226c4031a0e02040f98c49075e34dc1d58d2d1a6603c41e98d3509ba0e7c1e88d2f080e172420b8d3108fe0f140078074882f144421d8deb0e3620341198be0880703c4040800117ae0f4c69a83d11a5e100c149822507e217b427d8e4309060f0a201c1f3189202041d58d2d075e34dc296851106d634cc07883d31a6a13741cf83d11a5e09bc13e8dd91a421dfc3bc88090f661c7c2f7840307aa101c2e4866d0aa9100e296837d087210ec698847f084e004403a41f381e2)))) (q (q (ReplayFast.packedGroup 6 0x24b246dc1bb03863cca430c37120fe1ba41b9837508a2072c1f681c30dc612442e3849312fa23444b7895310c21fcc3f08ec9068a24ca45ec5c707f220b4424846b116f12e4440484989722342416c4b911791a7e2cc895e888311042e0c9630a1213dc28284ff0656226a220c17b052a142427b850509fe1a7c31d82f082f7142427b850509fe22c40bd85c1118612e44ae873f0882258a39fc50909ee141427f88390d3f212448645c182f61a7c39f871d105a1704435845d115220b40bd869f0e7e1c7441c888d06aa22b2435c97d130220e41aa890e907304d431d8e62905b05ec34f87e3897a1c7638e88c8887b0dc41b9837508791a7e1b8837306ea12e425b84ab118a23544408461117a0fe41f788cd048a23042cc83b5087b365c21d8d9282f705ec21e846308be225c34f817b087a118c1eb80a307f6215234fc17b087a170622d84eb88c6228a21ec17b1162142427b850509fe10f44ae844188d2226a21ec43d096e259221ec6630d3a10f443583ff12be09142cc83fb12723f742a68d8c887b0d5c0518c8082f722c41b9817b087a12dc255896512b20d5c21f8949076a3aec641895f01460ffc435443f8b060fdc1fa890110d620644af443d8e7e05ec25b8357116e11844a383d707f6028c43e417b9162124c1b98375087a05ec4ae895903b202bc258892912ca1a147a286fb06a217043c9811b1072398c30986ae82f710f43f1817b07af0dd41eb843b19110f5e1b88c8482f70dc41b983750e7e05ec1accd6f0876358a0bdc18106e205ec21d8359085e32d21acc43b06e233a46b682e1024105ee1b8837511b610bc6b2817b03b2131421f844111c61bec1ac808506ea33b46bf80330d3e1fc4416876509d61eac1eb83b891c70dd46768d7f05c200cc28d900b0fe1236e0c0837519711cfe1b883750e7d1f8e1b8837306ea25ac05784b1125a26041a8873f9a8610ec69f443d9162130c0af87e3087a25744a687378b06240c451813f08c2074c49f83f310e602e439387410e7d10f63f188b10926076421e89631292160c4808ed106ae0d2c4b289290c661c2c3478e5f0d8a257c2cb8736887b22c43f1845d11b610f444c88df8b06222221ec45d087a237c45b889911c6032442a48e386e20dcc1f686e91e99237e2498ed0887b02e438481d902be130c21e87270fe6028221ec37106ea10f42208d6491b71c240ec8493215a254c1f9858310f2241c0518f08916f0d5c45647e388ea05e44588493097e06244be895d0c6611f61da847d02be075c1a5892d0d1e228c72f813f12ee16bc3e08f15120602ec145887288fb0dc41b983751a9a10ec6a7418982be07640c483db8a1213dc28284ff11360ed438484d708fa1fcc36887bf0fc20f6c21d84788f830ed477685b501861f0478a87e3087a11e20c4c37508ba258c319843502360ed40ec815f0e12135c0c487f301461efc4358eeb05162402458c37106ea224679d85c7157521860ef84bd1e86261a42fc37106ea41fc36d85c71e762244490846b08d2245448d83f907f637c425b891f10c222dc767892490bb0a2c481484d913e11744b5484b8a1213dc28284ff10930c7444d412180660482408c6551e951e563ca8f4490130724379477b8caa0c22151c10306660a8c3bd8e248fa305a41a047c3885e32ea226c5e70b4d110e22684428f6736146b883d119151dfe6c08d71079e322a322cf490c891df621791808eeb039c725429f8eea03bc14f47759c960a7e14f84f709fe0dc43ba878b1acd1de61528309060e1b8c5c54775853e317c46f823d1b0613dc27f8f9f10ca018c44b4763804a005409c453389ee005410843df8e1643c214fc37107620a7c3b187070a660fec1f7854b0bd6141447185af0ba620843a287c718be1dd442e888503c202ec18a80dd07be236c1e880a30caa36144588f4b097645fa3bac327046e215467781e10176099c06e8ba307bd0a7e1b883b10bd60a7a3b1c53307f60dc41d885eb10ee317c452806311e914ce1b883b10bd614cc47a8327114914ce29988f1064e228a299c70521ae1c141b883b10a9617ac3fc8743102e174c2e785a90b6216bc29983f3051623fa299c37106e6101c2c183ed10be02dc0f180dd07a235c210dc53304351d7e37186c48ea7125477d473f8146037239dc1e301b91cde2d88e868e6b179c122472f88d211744a985c712911cae26388988e531ca44be870513051ca637f870112ed150666485410d5234322f7c50909ee0dd421985ef08611c96012801506ea10cc218863b02711c7622e88808c6316bc87a461b8bce0452303c2a505e117be09a86448b8f194c83f45938e8a036a2c1c5c506e20dcc06983ec8aab070c0dd81a48a53034c6d04499854a03ea239c5991d0d114e81e8cf4889b0d5c53d444394f62a3c59c44258d7e1ae4379441f87c63f4a20cc34d1eb9105e6758033190d10462c185850de5103657b834d1649100e180905e87ab19547a6438387062a2c1ab8b5287070d2c55c438189e63e921bec653083d0c1637486dd0cf908668878cf50a2233ca101c6250c62143a0fad06f0b8d07ce25f847f086907c65aa84be82fb0dc41c690750a1d055601d8074829b0dc41c6814308a61094287411d82920e72080c603227d03d61998fb7049103ce360917e81b3194c22940a183b2126426b40958946) (q (ReplayFast.packedGroup 6 0x7da011c00b00461c94011800b06ea0f5c0608431086619043b140c18182118c2308943130e23441fc83fb13063b3c43c40c1915222b4440845f112e0fe41fd88a51d9e2152011c00b00460f5c25d85ee80473d2441c88a3063a243a00ac00b06ea10c400a845d019218ec446831b1109005600583750862142427b850509fe226c23489630c7604e2005c8b1023e002c1ac800b054622c41b4811e8017062415188b1023e002c00a845d00460fcc1bc88b1023e1174452849303ca384c3fa8e030546002c04f837306ea02c438e8a3b112a02bc426815f07b5008e452809f092621546e388df080d0056458811f054606240058023002a228c4bb846302f6030405a84bd096621ac4c0881b1099030615188b1023e228c0c489770016124c1f9837901621c740e980c10b322604258884d02be1f0442e40c18546228c458811f001602c438e81d3013e124c1b98375018202bc258892d13021be46cf40c1854622c408f884d076a03020c4c2a31162047c0c483d70193116c0644379929a1cbc44c418980160dc42b58188854712e4151431986ae2c9a151c00b0046005473541898eea0ec208fc5c10e7e047a09cc84b1219047e08f8965027212dc4ae4139823e259446185c10cc6141427f84f70a12226c00584930046005423384b1127202d44ac83f30312252208fc8c30b82141427f84f70a12226c0ee800b013e0dd41ab831d121a047c4ae863b086a046c5c4411f91860d5c37e850509fe13dc284889b03ba002c461809f0046005425580b512b20ffc34f849e804b17f4151400b8a1213dc28284ff004a22c484c88b1004a002c4b180c988ba22a2005c0c9116200942688493107218ec08f813908ba002c456824586ae3b42005c00b224e1c2c87f41399162142427b850509fe226c19388e6823f1c7446140c98a66002a05ec4010812028606483ec804b0094050895d0016099c05e40a1804a171c42f897d0632228a012c0a1095612dc25c800b0a12009427b850509fe00541b982450272398c71185c71136230c4b28959121a10fc1ab811f12920ed465742458142142427b850509fe0de412285c70e2619e444d8655062a245a1bcc63b048b02841b883750b823cec55d41f78656258a005c379001607dc12283d789d625f2122c41706f2002c0fb8493048a12f4258896b1192057c262873708fa2532122c3d7001602f41b882450ad60ec41fe8e4a882f002c05e86c10e6a02f21ebc379001607dc1b443798016117422c8897001602f40fb84f70a0a0de42d387e3001602f427b850506f2169c22e845b0872124c258841710aa028c1eb441787e622640c4889e86f3002c2f380bc86d324fc23088a286b3116422e8896868b0de41f0428f8e0e174a0bdc5af0b6225342c18902817b0dc41ba80bd01820f440bd8c8883ef0284005417b88763212060c37106e60dd41ac40bd86e20dd46be843b1ad502861b8837301420fd41ff84b9095602f42308881113e226442a8379076a028c64a40bd81420fe425583ff07ea24ec416893710ca0ed405180bc8143028425c84b70956091406084611276251c4a0882d0b3210f41da89370b060fdc47e881910c903064528881115a227c2cc843d076a22642c183f71112206442a40a187f60fbc25c84b70956091405088c112a21c844ab40a1814221bc43b887d076a166421e40a181420ed421e80bd014623342cc88d4817b0dc41b98375192a10ec64b40a1918a25cc767896c80170dc4220907f0dd20dcc1ba845103960fb40e186e3092204ec2e38f3b02f6124c1b480bd01821ca4430870103a607dc4be896f12a602841da87f3082e1f8400541f782f20dcc1ba8491052a11a44a689770b5e0d1432540c1817a110406084b7116e41fc36d837106ea1144374837303960fb40e186e30922191c2e3884908d620b41fd8df1118a230446688d510b2130c1da86f90b5e1a0c05d88030f8e3aaa060c4b7088205ec14a80bd018241fc1b8837508a2070c1b986e30922217c2e381f708f225cc147896d07f63b3c43741f786e241fc374837306ea11440e583ed12a2255c0fb83fb0e433b3c43444798632261c4c183571d7503061b8907f0dd20dcc1ba845103960fb40e186e30922191c2e384931152227c44c88a50dfe16bc4028345112902f61b8844120fe1ba41b9837508a2072c1f681c30dc6124409d85c71e7605ec24988bd017a0ffc23c889f113221540ea80c088f311041b8837508a202f41fc83ff02f622f409d85c71e76124c0e981f701820a3e1b8837508a2070c1b9907f0dc612442e3896f08d624ea060c373076a105c06041f786e241fc374837306ea11440e583ed0b8e24dc23589528183057c261836900161fa43a480bb212e21e205ec17b088222f41b8907f0dd20dcc1ba845103960fb40e186e3092204ec2e3849306d21c040e980bd12fa25bc4a983b5082e002c3f087f30e12135a05ec13b06e611a44b5894d076a105c0af84c303a60da400587e50fd21f143a48eeb0176240c14788728017057c0fb881d08f21b440818f731e2a1f4c05e80c100151c060fb836906e6228c454889f11321cac38081d902be0ed405084170fe61f843938479017a030408187211ee522f645e886190be171c4308317115121861b8837508a2070c83f86e310be0a5443084691192236c4878297068a) (ReplayFast.packedGroup 6 0xd3427543d7831e02dc137829303f207ec359847c831f0a441ed4079889a02dc0fc81fd07b6179c03c88f911ba0a44136885b013e3eca03cc3db0bd6179c0c581f903f607f423e83ff07f201e4136818f1992431c1eb84af079a318223ec44d0bce07e40fe829104da15044bf86af08f9150604f86b1094211f62bf8ed087b702dc13781f909f2141c0fe82930b4e0bd6076826c831f07e401081fb03fa004c1ff80790bce17ac1368e6b095e15020c5c44d0316063c17a90350d3e02dc13780210a0e0a4c1ed83f5078d0f6e03c827b07f217ac23e83db069a0f5a23ec1f903f630bc61e822f18d10bd639086fd0c96237445c82f5001602dc137850b03f213e428381fb0a020a4c03c847d0d2a342c66f822d189d1c8605b826f03f207ec47c88d30d3e0a4c359c0790bd6343234fc1f909f2141c0fe80b105221a7a325c6b305eb07e427c850703fa0a4417a82910c9622ba359c0b704de0a4c359872f115d1ace00580790d0a1bf428581f909f2141c0fd850108fa1a546858cdf189e08b4474885b225e126c3d2879d1d6911f603c80b703f207ec785809f0bd61d5c686885a831f11340c7847d12fe0d34495447d84f611f4357c4a1064e22aa23ec1f903fa11f414883a50aff1c240f280b7013e15fc1a68f0910c515fe05b8f0910f511f605b826f052640d40fc84f90a0e07f417ac0b10d3d09ee47c834d11b9063e0c5844d031e24d4469897f1da23a6c3d188170f3e1c2447c80b703f207f4249827b013e09b423e859705223a744c2427b8e12130405b81ff03f607f413d8da718ee31ec63e821504e60cdc491857f100109ee38480b701621d5c43d418f8316113437e827b0f42202c0c782f5013e1abc05884a10d6302dc39b892a8d5f128446342f583f207f413686fd04f61e84405818f05ea13e4283847d0522169a24fc3270626223a23ec1f903fa09b405b826f003607ec00982930bc2127a17ac4a111d909ee1b38e9b217d063e37e818b089a02dc0fc81fd031e1ac42cb826d013e3b4449588c701621cda0c7c6851da224aa0c5c44d016e05e481a87250e6a062c0d9815d11ba24ac75784a51cae1e943cf87a10eb21e0c405818f0da209ec10a85ef1225063e37e81ff03f207f439086af0b2e184c136809f031e046c17a418b8e4a062c3d28eae831711340bc90350e4a1cd43ac81ff03f207f475787a110161cac49584a51d72062c04f811b04da165c359861305eb0bd4485915908fa335239bcfb310e11cd6392844d02f240d439a864b0e562372325c1f909f207ec28081fd0c9609ac13680e71a1a0fec2b8473582f240d439588dd05221cbe0fc81fb03fa01e48638d0d0bc209b2395c4a70e533abc3d0880b0dfa05740fc81fd08321c747dd4725889a05e481a80210a0e24d43928ed112fe1ca41fa83f907fe01e41e383d7189d1ca60ae81f909f2141c0fe89850e0e3eec04f869e8e4b057439289230e52128c4bf472982f21ca44aa83f507ee192a394c1d7016e030c2da81ff03f63c5409d83068e4b0c4c47c444d83fa07e4226826d03fe07f41a081690042004c735444d89f2141c226472183ae3b5a38ec597013e09b2380c7c707c101e600d801300f11a7e2d3826c8c9707e427c850703fa169c27bd0c704d902de27b828b016d19161188cca8c3717ac2b745ef83fe07ec043850b09f2141c280877b1141171e3bd88a68b83235c18989088ad707fc0fc82f10c6a20ba05bc0b709ee15ac203828d09ed15fe323830e89ff231c1a5892a89d70c9c449444190c60d2c42b441783ca3a1a05bc4f7051a0a2c2b581ff09f2141c0fd81fd082e165c2d385b9097602dc22084eb115e0ca418988cf0ef622d2275c0a310ea218c2d7834b1d79110643380a3117d02de2cb81ff03fa13e428385a70b7202dc27c85070b4e07fc0fe85b90b2e006c009807503fe07e427c81fb0a0230a42a5856f0ef61104189891c8883173c41187a70626110205bc8f310b622bc46e834b016d105e145856b0afe027c86384eb0976105c43a894f125e261405d8ef2882f431c0ff81f909fe105a2d4c1cb0511105e86381ff03f2105c2d482c10a1613e432245a992220d3448544178ad6105c863801b03f207ec009849f09f214047a4856e882f238442d8417042f078489640b783c2183405b8c6f0b52085a2c1c34d225d15ae06985c5042d01e61fc80788a67168c1368291218d14263428ed68a0b1a34363447d82360b4423e44f783fe07ec443832b062a13dc48244ff826a0bba27bc77b11f513ae0ff81fd0fa113962518ed0893f01d4686447d83fe07e42728ce688f307fc0fe85b88883244c3ad88b4887f16fc144436986d23d0221ec00b0c661b8c8a18bce88730244760441791e6166447c43fd80f200dc30d43db91ba218c033892687af23e443d806712890e962f3826c86f314742d34373989a0e946a4432f86e60cba1bac7a91d9638e21b9c7910ecd0dc637286c686d336dc3d443598b3230ca190c65506190a8e1098778853f1a3c72f41f78dc61b1a0e9cd89191e0f3c6ba41899b2235e41e88c9282f71f3c7e4413983960fb208fc7cb104a4422064c321065a287a060c7c70f3a0ed488d8ea480470a941794015a1a61fd2005c29f06e20dd4448800b002a008c4ae80c109763d1c2f740c180160054011850509fe13dc284889b0e4a))) (q (q (ReplayFast.packedGroup 6 0x5d434c90868b7b128470945b981a2009a2dbc43d0fcd16ce056903a8b3715841298fc504e5160e05980ab04ed15fe0f18e408aef113c78d8657056d15ae280853d0a76017c01340c1893616bc060455d895613840dd8f2688e71284239455b8a7a07ec12044e38aba138c2ad453f805a3ee2101c53f2275002e00582028ac3002c86a40e1801603822afc00b0c6d150600588448a6b002c8c5450f8016400a283c00b0d2105be005816e8007002c00144ff80163bf227bc00b225513ae005914289b3002c88e449f8016452223ec00b229911260058ec48883002c7e74419801615821ffc00b0abd0ff60058f0087b7002c2de43d7801633621e3c00b1eb1031600580c4866f002c6484335801638ca054c00b01510c3e00585b684af002c12b429b80161b3214cc00b1c350a5e005884e851f002c700427b801636ca13bc00b1b69009e005802684e7002c2874271893616bc2cc86f90d06030442186aa84873fb450f42418016370c2c88636847700d47b5421588923f6a0f7c1c7101101e627a8078836f1bf42c1418f8dfa10620c6c5b1051d062e0ef84d882c71a3441a415d8e12435a09ec543177502fe0f2918c80d705040354087801609bc05b8e7280f313f484d401b82ca430a009c079002612f4005815d010e01e400980bf07ea23b4285850109f2141c38685a31bf61a540fc8291027a006c0fd85eb07e20ff4686415d80f2021c38680130b4637ec0fc81fd04da027c148813d02b902fe043813d002601e40fc80210a0e07f41e38ead0522168c136809f017e05760ae813d092a3b420aec0b710da1c243ab40bf83f2021c03c85a30522004c2838021078e3ab409e81fb02ba02fc47486b312d10576043813d03f207ec47086b3129502fe0098079076a12f409e8dcf1aa1021e05f815d002601e405b81ff03f207ec0fe8163016206341368ead0b2e063c47988d911d216c43838087036e130c34388e5031623da0c7c18f017d06de009807903fe07ec32a830f097a369a0b1c013017e02c40fc81fd04da0be418881630b81062e3248576801334e40048c7e827b04f40c5818f802602c40fc81fd04da0c9c18d81631115063600580790026142c27c85070a02368c34a84b52301062e009813d016201e40fc81fd04da07fc2dc88dd0692235c0b1c01300f207fc0fc81fb05e21b042b58da7060d04f603c80b703f207f405f815d031602e40c681e1031e130c0b185a304da027c3ae888303fe07ec09e813f11b2021c472418f831a01e405f870d00263bc4474418d83fe07ec19383290b8e127a0c5c85b064e214a0aec1ff03fa01e42dc815d126201e40ff81fd0b7223740ff81fb06261dec489415d83fe07f403c85b90656224a009c0b704de0f5c03c8e8f002502fe05b826f052502563878adc80270f6c05f801303fe07f403c85b903f213fc0f2815d04da165c04a831510fd025605b834b012a24ba0aec013017e05741a581ff03fa01e42dc831311b90576076801303fe07f403c85b911720d2445980b707b6232c27f809f017e11041348dc7062e124c89088ce817f07fc0fd80bf116a22bc194877b119d02fe0fe8079002607fc2dc834b122609dc46e4013817e07e401081fd002613dc03c85970b4613941ff40bf82ba24640c780b703fe07f403c85b912560904463818b031a090c428869d003607e40fd801304d223b410a8d05198a343c14d8299052e02fc7ff8c38817f146405b821503de08ec017820b0eca1da438c8761102a02fc02485b30c9a166c6fb87870a69063605b81fb18ee0854476418b80f202dc0fc81fd013e09b42cb85a31d7e25d20aec18f03fe07f403c85b9016e07e413d892b118e075c0c58871052225d42d887070eb61e943d3815d013e09b42cb88ed0b9a152c2a7897b0caa447a0aec1ff03f6021c4ad84c503ae07f403c85b91256057405b90c1092612744b4868d0fce25ec32486d7066e341463e827104d206320c5c27b118e07fc0fe80790b7224ac0c780b703f207ec06a80a3218e31dc13682730b4625d40c5875a831b01e40ff81fb0eb206dc0c6813b08f909ee13d818f03fe07e40fd84eb02ba0cd466a8d05045622ba275c1ff03fa01e42dc84e5117109ee05b827b017207e401081fd0026139442b82910a820ffe0f2857f016d09ee03c80b704de07e40fe83ff09d609ec14944eb816e0a44275859703ca3b44251857f919614ce2d88c6e89d70a4426081ff03f213e40fd850103fa09b40738d0d0ade195487d830f02761c9c3cf8e9a88fb0c3c2498ef6831f07f403c81f90a66063c23e834b115e07e401081fd0026232c27585418b2e13de735826c89d702dc2d888c70e12079474683130bde22d223ec1f903f607f46818cd308fa08ac476447d83fa07e466981fb1a0608ac1ff444d859e3da21ffc4e5115d0f6e0fe81f90a6601e204ac5b10129063e0ff81fd00f216e449581ff03fa01e42dc88b9031e02dc13783d7852607f403c81f904f7168c27b427783fe07ec194877b1261063e0ff81fd00f216e405b8291125e23742d881d90946384c7fa87f3046609da0c5c7a3102e1e943a280b703f207f487c871d1db901e60c5844d016e01e40c788f911ba23a413d86fd09361ca4457869f10b6078479783d10ead063e226818f016e09bc149807903160f5c1ed8971076a25541fa847c87b7) (ReplayFast.packedGroup 6 0x9e456a435d86ba073a43bc01300161b1243ac633228121ce1db8111086921ae4358c8090e32bfc4fb845d15f921be6f98b1e90db381c81d486b87a23502434c17f14a1219e4f8831f1405219667d823d1861218e29c866090c31a7c4f6465380be13fa0a5c6530295217e404830a88b327fc22c89fa90bb26e40328b0288af1654139414d9d86053422b485b8d2e1a4c2f74859941a2cbc599485781220fb242ac6e90dba19e2429c12f004d214637185951011213e3108f24909b00c41cd484b83ce068a424c98b062a26ba422c31515dd15de2658226835706ac2bb48398b0a1a4c139483597ce196c139438d871a15220bdc66902f50e6610183989013197432c82728ec7275c3b1448f8a0e05bc247458f8b1e0eb2400c013051e2002402c80902ae2012416c82d1ac219ac6aa482d8cd219b46ac482b96520c54507482787c6381a411cd8d208e319233bc49f0ced0dce1b98d3e903b20043719100903702647e948199b7e1eca404cc2502a63142402c14f1961200e10981bf0afe0c0c2088272900318d43f4c70b0d891f960e281bd03491f8e37186d90ced1f860ce8197039d1f66155802684af183c08b82568f9f127c14c47c58d7618823e0c2dd19cd1e867f1867b0a46127a075c10b004d038e07580e3039d1d6e1ec82b502821d6a361c28f0d851e4600e82988f130274013476184a616522eac5d51efd06be5a790b5035d1d6e190830d0a7215b2376d16708d9157e2af836a88b3116422e89f686770cec13646e18dc21bb433c47598a0e123a19fc33f04b517562ea8e0c8e9f05c43a6c16d004d1d2e28e8f7c8d9f3c7c367847a8e630cd4393c08705111bce02c8055039d1bae04b81ce8dcf194c33e43dd87ba055c0a98c2287bb328c618403180620f7236fc0311e19156e018855a840700c4101424180620902208c031082110960188424880700c420145f9806217e2366c03117b103fe01880fe8d6700c479546b1806244e233ac0312145182e018860a8c4300c48a7461f80622272304c031205d15fe0188608822300c408844cf80623ba2266c0311c29132e0188e42853700c414d429980620a62264c0311b8510ee0188dc0876f00c46dd43ad80621bca0e7c031039d0dee018860b20890dae24f8678845b00c40c98dc0839b00c41ee8398823317ac798403180622fda040c45908ce2862018c08100620e7c73f408181021b7c26484cd0dd6046433c8a50838313f427a85708233046404086df0992133437584cf03822dac52484630cf22dd20e0c1190102303435980310dce1b7c26486eb0996133c1d783ab180219d45f285130cce25e40e08b850af20edc1e18bea83830dac30f882510561d843ee837b08d9046604080310dbe1bac08c83af0ce9046601883af0102303435986e7099a133c60085130cce187c413871f0e4e04643108a4a823302046068c010cce00c426484cd023203bc4e941198062018435880bb0afd02065fb84c9099a020452881c11802046411981f483830ebc01840818c761ac45fd842917e200c437386df0992133437584cf2036287c33e83ad17ca10ec50c8b4308ce0ebc1164031973200c45fb8157039a30340e086e70a363d4c0e486cc80632fdc3588bfb0852070411b802f039a1d6c3738bf100622ecc398874f1ee100c60188081201d1cae13e826c88ef13d42b741c183822efa116c6e70992133459d845d1679073626484cf073e0e9c7c48c00839300bc1168f5083831bac36f84770cf207340e0830d105d070623b81c10392148437586df0cf21c862f58e6683931bac36f867918023fec11e8c17029e280a0e0c477039a1b7c3758679173609947f58b8d0dce11dc5d0866b143e07040e482e7171e06845c98153030227aa23bcb990d622fec2148bf10d622fec21787590e421ac45fd842f0dce2ecc5fb814f1ee21d2c3a687cb0e5a1f64018900f1c6211dc80d82e917ad1c9670684348e431cac1cf872118021c945f2471da03a1c72390c39f0e41011e0178047045a01c23bacf6d07b11d8e4ce899908b626823abc00d1e2d1b9e3ab877505da1b9c16182bf17591b9e15e87570ec6148410880110eea1b9c0e4825d068e0f641768bd105aa2eaa3bac757057a1d8c3ba82dd05ae38a45d647758eae1d8c15e8e29176e0b545ef47638eae3fec16e82d50ec604645ef47638dd60734109830d0dbe19f46d547578eae1d6c3b18bc305ae2ee23b1c2db05a62f7a3adc6b1085e2fea3accbb3005a2e623abc75705b20b4c5d6475797520b545dc474981de410a39fc29100f51cde2f085748e6b18ec33c472f86360c744fb472b97ee0e8c5cc47298a7a15c2393d0111fa11c9626684cf22d11c8680b84cd099e2fdc5f283a71e0a2e6238ec43b1bd51c6628d82cf22151b5e2a6855114e91ac636b86b117d51b5e1e683cf2032301a358cfe90d611b36024900e8d6717d42fb8bf11ff22f5a358c4cb099e382460383d3174d1abe11c823720b11a7e1ab834d13c118e60078dda8c5318e431482728d331884525845b1489188622e8b6c81eb17dc28b86a50afa188441287770f1203d20bdcf77047a05ea34acfe5057515de2bb814308a11a4637e90c08d0f16c4239464d89423b42325c6530cf1174e38285d28c6f1b646f843dd80b60f722f7c5690ac609ca2e6c7051d45171e0518dfc8b83)) (q (ReplayFast.packedGroup 6 0x21c441788d912ee05fc051832713ca117c4f5405b8bd60a3402d82050522004c45b8867105e236423289571ace078c2a385dd0bda0f8c3d9809f04be09943bc8e9320ba214410c897d1142058c44184d50ff21d0c39d80db017201944f74219816602ac2244205928a21a4417405b851a17ac14883b107e20ddc102826510ce20bc0bf821903ea1ecc2ab852f05ce016a2abc82f10ce1de44be82e91c0e246c183452f886a0bcc4998e0c8433251445b882f12ee05fc0f18699117e02ec2da83e10f921e1c3a38e390462037a102c5eb073e0a342e482191852219c41782bd05f205fc0fa8d83040a155c2978d12840b203440987710ede08146658f23186125f643388b70c8222844658e568ceb19d405a497b800218824bcc77b062125de193832913410cb6546832d0d3d095612a80b492eb094c139497385e23eac17b4255812209542ca497180ba11224b7c63b0623222c1888f6692db04d418182ee91e7099417b486195121a7c2348a8c8d3f1a7c43044478836111c488484591e6211234dc5910d35256e11382888a8f151c4ad496b896e1b2a4b4c64110cd25961d38c58848307f41204963871e017a426c53b1099096612c828892c30344758495f8c1209ca4aec8090619256e79083951eca150c186405b8612016c183494592b6251461f49598b8a25624adc233046231b24a2c23d0462346a432c865047225124acc0d30511255e4c5832b13712556772827290e3306411e823118f1200e10f880288b321c422c846708c22c324a9cc21047a326a4a8c8090611253e8468e3a929b28fc2a78a409297147c2b749498bde188e2c6859109910c8e78d83228c3b071414444e78c46139c30e4947a042048a429c13710a5251611b8c6c86230c74188488b86360c9c1898a128c8b222c32245458de63ac2192ceb1003217ea191cdad20aa44f2064c325019229041918a16889f372c6d6844f08a2151482a494382fe08848278223028e454a4a0c5b121e90c961928b02927f14ec2b846458c8a30c249dc113068d24e608782b8926f3f946fa49358d9a0aec27a90d8926710d423f843692632cdc1a68b4a925f216c1a1474d9f7a1d341a048df8bce23fc46f8292925b1ecc495cdbf04d924a6582834d15e105de1aa83531539050e0a18176924f22841c1854f1519249601b90270e4d248e2088378924316c42d78a78923f45fc48ec71708210b2e0e182ca923706ec7994481886e120421a49198c7610da48bc6e910a122a615c90910d65043e08788a88d431c4c350434f869e27fa188c31113e5212e0b5884a869f0d3c4ec484b8966212a192cad3064a27da1a7c9f113ea0d3c502491598e632fc1e88cb692272d2450e845d168924462c583c2921f10d421b8bcb08fe3ff21aec113021e0d7415a4553943e154c569854f167d154e2a9913489031204213490d81e61b041c0490b8076385c74c85250cf5163e84886208b17162c2c74909870245fa460c1e71cf922d645a872f1181219e43d8867120f0cac84749058c3e15da481c10b21d524061af8655082123fe2788fae91fb12e487346778b4a19da47dc8ed06f123e63688ed691ef0f8c7cc903891eb1c2c36348f3864e0c4c51648f18e26101a46dc5a110120074212435b86b6236c500435b86520d6a476c4fb09e615c2314c62910a923a60b4889e91cf15948be8c0e88ef13f423b48e593f20c5457248e3869a2bca470c9f5069a281246fc013227e2376294840691331c2c44c46d78dae2adc2a98a7291b70cac59048d9910e43ca46ac4a514b9234e404844891a3140c5e948cf80223922453cceb19e20f3c63a4695854a0d0a165c1bb034103d616580f48007004c00146938c0a1a5203cc50300f10df60208e1882871a4c453413d82860df202dc05b0279233600982728997084c26544178b5e105a201c35f08050ff60ff83fc866f421419b48cb9e6a128c250832714ed23267f28e0c861f004c18748c79efe10d2462c435086e12cc21348b391660d541ab8a829187230c18e831b13fd230e50d832715b123061938a1691730c2c842827a916f22e445b485f90be07ec18348bf86520c9c50748bd86520c9c52548b9864e30d245bcb1d065627fa45ac72f15a522ce55a8353169522c625f8481086922be183830d03fe2022224d085089122b63ab843491571f3c00586e09153044c0e748a5864e1a7c45248a7855a0d0a451cab110fd031600980c49143228c45048a5864e21864308a34908b211450248a386ae0d2c57c48a1a22e29da166c2ab06810b1e1638cb119c20b3469444579b3233e46ca8c0318d50c3e1878456913f025c12d489d886604441b6489b94fa0d5c5a048618696218200ac6fb002a135a41ac8350759226624f86770d6a0eb244bc099078902b63798224814f029c0568026912b413c61448938dca1b22448c12b0262009a447c88f046e08c4662488f985608ac61c488d911a339411b8c54911b08e411e8c2a911708dc1158c3e9113084c11184cb837e132a443c3270652290211acd49189a08d4684448b8026069c0d4803909fd05be0b7848a910b070c04e827a910712542518a6e90fb128443e488193fe0c5457447038e06430243fcb13093a29c243ec4a714e11d4e5688ad515b22af43a98ad690f70c6c1948a1e871b09cc32d838c90f308cc11c8cc684f3) (ReplayFast.packedGroup 6 0x36f425f8757038624ec3898905064114ae806831110aa19ec32a80fb1e96138e0e58ac286bf2b441a68ade855f0abc525432f8efe074c3368a8d065e3132114c3b1045239e447f8523085e0d7c1778303123d10ee3a38320865f1dfc4c18157065d0fae1f583b10b2e0e7c009842d071612240f6843b0052229c0e98de10a2a1d9c38f84e30ab214ac2e888210ff6255c86888b305a629e473b49579902255c6a343dd87ba337416c8cac87bb284c16983dc926318ac35a86bb13c919de2d086bf0ced14264df8a1b03b62d2c59b89310a1108b60e3822c91ef3b843e045419f1a150223ec01308f92166251885891830eac47b46e78e261b9a12cc0cb04b11d6e05888c081d707fc075459b8c0a1d6a0a6c4f50299085610a8f74845b06e4116447988f2166a29ac0130a6921de3858876907319a4585438d883a0e32404c74712b916a641c8f2c855b0aa4404830d066a16a2155c2ad05552bc6007901495df04cc096802692770adc49d82b495d306940b2816b084d200e142880295c71d1c1854add8e1e4382282c70f095a1412329ccdb1b4e194c0d34ad589fa1964846439d95aa219c09a839c95ab444c433429b842606fc14d482d99c60b6c6ae47c1905a2b543e08c9e95ab0b5c16a8ca4912b22541d84885910a3182561c40715770ea41f6439d84ce0e7255cc9ef06562b2a1cec39d0f1b0bdc433439d90ce0a4c42b839d116e0d6c178882f054a0aa40858597002604dc55c88cb0f1a249c71e4ab98b4a158419a821f04c21c9a55bcf7d12a92a1e41c8346905b0b6416982db196518b647f8f7d091d0e76433882d22250d7e1af839d0cbe18b24c2c309060e1b6c871482d90ce2614130826904ce0a4c178810b105e0a9441686390072399422486e90e4d20b61b28a7b111a20b45208c80873b0ec41f7839c94f70cb445049c78e8e0c1a4d5c9c501462a1a043c0870525261643385a50e1e004c130826705ee0bc40858293130a436c870813714f639d242cc4a710b126a64d489c7069626aa547d0a9143d297652e835713d107560ea80a31bd928262d785b114112a2e0b3809c94fb10f447a4a7b843e1c9a53cc49509462a02533c8a1136229cc10b8a6a94972b8c013494782a2251a48ec91d0b4d2616387828f21c116e62dc84068ddf1bbc1f64513930a33dc2898cf28a83004c7d08540928b1aec4a24a45886229142134a0f995a054462645c98332172242cc49d170d116e42c8a4b08b6283a525c859165e2cc2358c6b50d761ac2522d0cb086d26ce0068e1688fb11f42354947928e01c24d8c9a5136226ec4db8ebb1365282e3688e86894b2c9458e84a514e911a6007821088b7116c2348a0a948329d405189b8947f10dc218810d1c5918b626d84110b4d1006009862d080128ee5928a3586562812511c8d111fe148c89f90d907d928660558a178166009a316c6b50d7618b44f24557a112155c083810901c50d261a48a668f1312f40d4438b87161e22235c1c5037a06821f5c3eb0761117e235845f133124862d785b112420d5c59647018e02208250ac3ef2045284e1a48355146905f66d6817d1ca51e26099812d09fe1e222dcc5b907d9283652f84a513d516e606685b893f7004c8c0813309fd0dc636e8370880312dc387883720d610c487086c7037604bc3468689084e39748a983910801146e7df851b04163dbc38c48c9919236ba43fc88310fd07de36d81f688031014748840093e731047f349ed8b6216bc56149e589961582409cbdd102524fe28e893e8337066c0ca81ce93c3010c00148db86be169446d49d78752017a4e9c29312b2101a4d7ca5f06ae27aa3c4c38b07d60f8c3c449878c12383a363c0130b4a0a3c36349858a3614546c74983914e3efc105851503a526061a183410db206e4270497f92b20a4a4bec727052525de79e8b229237246c1494957879e3502498c93106aa0d245a848e3942a0d34510473191c62c7a155c2ab0e612556149891b080d1dce0d48e352019036e05180da84371dcc10d49458c561ad410185608287050c213435d86ba0ada48dc9591b5a14a244dc32913d51a5634b8694910b08dc11e8cfc90a32b441a58a628923141c24846eb896215921e0c851034d0b761e08026858b1bac16e82c5194d1bae65982c31a55024e04986ea899f133c4aa48718c0a1dea1cac395072e13ec7e048699916306c1d38c8e90af25dc4ab485199b6194a409c3e7039d20361aa8b1e8d5b1bf435647d9864e0c4c511469b867a1a6a068c14701a11e861f181148f0f022c42b4785833e3b02068c0d1219d05de0bb889a8ee3128400a405b8bce016a3a3c1cb11091cee6408d4b07a6351a2e4c12d032600c4013459f8bc2167c3d045939c8e1f641a141299c8e0d0c1558347004e070c0e2805e80b7172402d85eb051a413c39d81291ace2362094c5eb00b60a3439d904f12861724109829111b2294441183f5025243a42308327162104a609489fb08be280a094c977117a22fc0338e5b02521e141e885928e771c441828e2b0c3e22222e4c05b0bd60ec4146904e8aaf3e84844452f8c5618f4139405b80b61c442f583051c56187c102c96f0cf5016e2f5805b07f220bc46c82051ace0fd42a34205851a20bc14885eb00b60fe438a8df1040a236443387792166228426ac4b7224508164a28c2904ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4c625e8130838f004c2c182ca8263448c039c4bb0b4601cc20484d9026a04b42d085a50026219c24f911e80e704840588789024202c40f3813100e612f42454131824202c40f385a30b421694009828b09d61b0435d86b51b4e460471a83f3038e40142c7885f0ac2222410183c102620c42275c1210162004c25e90e714fa219a26cc0b10f1110666148752825b14ac134852b016602c420c80130976159c28f84d9033e200c31982fd0ade14ec096842d1b6237d42dc44d9883214ac0588567182612ec26c80130ce21c2c204840709d611041d644d9883214ac05885671826147c00982fd08ee1e5c2b78e6709b214e429d80b3002602ac83b875f15d210ca3afc0b1037a041612f81048e1b1b6c3af456b80262162295c52b0a3a147c2b3452b883212f43c48cdb1b4e04cc096870d01de27ec00b856b0ade37fc295470d897a1c34459c63303ee3d32386c789097a439c714812d0266369c66d84190aea15bc090826d05260934798856a8d930484212462184ba25f226cc6bd0d6e18844af4419897a168c38680130d92136420c80d682cb07140b2856a915701ec02d46538ba214a20d3c1a702ce1a6a083c0130ca5038e08380e287ff0ffc3f148a78b5e16c459545d78262010a2cec70d0a3e1ad42ce85d70f8a257a0aec46702b9052e30f814a912f06441f583a31ac60f4464246ff8dfe1c1483846ff96361bfc58e489387523f6a435d08506121814139485989d61fa2124c57d0491213e4bc8866909321543cb482d864e279c52c87951461204658f8af314e21e563ca8eae901f43bc0c6480d8c82058a401c6dd11251f3e29d83a91bd11576255841b0aba1384371906c8eff00bc7c9476781da1022168c2d120611bde1c884548deb04ac54e46c59d821e14745469b80262bba095c4a709362a52062c1e7034e04ac09880c48cef10dc21a887309661f8413b842689f315fc34d83ac884b15d447684f90a3a437c47d849f08490316062819a8b231b7437286c4867f1a3c38786c483df1b0433b4097812e07bc2c8833e8a031b5c5348a9b0a9e2a6227cc50109f215c2370c1fb00ba009a355c013150d19f65b090948a57004c14788f485370a6c29544cf9da2133a316c22b1a29179624288968a3730b41d38cf2859f0b3c28d45d9887a1fa22e8cea90512256485545cb90d6352a2cfcc8f1b1a0f4c6c445778cda366a295ca8509462d2a1b0ca7906c1133e5388ac7099e2c6a284c013101e38dc78788ff04e5138e58085991609133e2d88e9686c30d8424e8b46890f2c6c2cc8b1e88d73b4456c444f890e0f12200c1351d810fae6328c5b07a2306a0d5cf1b03550f762e28406873b130426284c716d50d8653c8a82865f1bdc355432d901a2b62114c87d045229da191c85915622ad424d8aac85f3279c79b89ea855f0d34518429b8942129c541422989462c7a0eac12d0535018e34f80631351074625990e68243179c13481d103aa09841338121073a20bc1f788fd0c820d9429185a71efa0a4c2cb80130d2a08a417782af0956136c40182f9065a333217cc8a114ce320405189b0855f0abc453823903a50abe45089568453004c09b82eb138e375c7328a1483ab0984134826703a204841ce85230c82004c149862f066a0d941b0891d03aa169c7be82bd13a60abc4aa82f90d2a08a4197888d10c221920eac293026a11ac1778ab706060a220a1c5a10f9d04860e882670c760bdc130813710aa04bc5e485e105261c9c73280130ad2158c1f581350dc2449c2a582f10cc60af41348597075214ac19185290e26100430f8577126a0f7400b8fe50286075442281211ce20d5c66e4121846e319c60d812118b90756422905311ca212437c85cb017616bc0ea8a6e87d7161c4558f7c87bb436426789348717127c33e85630abd0abe1d588de83a3138c0e882af0bca168c2ec8001109d0abe0e884e304c2004c486890905261aec15784e1037a24c41e38288855f0744271890904c2004c49889d283a3004c2cf84e30c66138c8bf83eb0e261b6c1c581d109c6148c86c829306c245fc2c284c91efa2344133826904c2004c4e988df12aa39e41d5804315c60abc1ee41d189c6148c86c829306c245fc2c284c90716074422786a10621113e13481a903da234447f829306c2148c133826904c2004c46f840713a60eac02e83871c16010c316889c83a3138c8bf83eb0526138c8bf852321b20d842c284c907161c4c36d86f509c610a424985231efa234414983610c26099c13482610b2e004c4e988df12aa0a0c2278e790756010c57182af127214240e884d70ffe1e9c2e8886512263a1c36880150e3f0c9c51045d195b60d7c74f438b89c645fc1c583eb92020c421c5c4e3085e45fc21684890a46436414983610b0a13247be88d10cc6099c134826100261bd438988df080e0eac1f5838b11862ac444244e38bce138a2acc82d05ae0b4c67f44e390ce004c27185a10b4a1c2c1b544e389c610dc433801311a219ec2f7885509c623fc14982610ab21c4c7a384e112021d5c0de895a8ab3219c33d85691efa0a4c295c3a911b9138e46888ff10ce0984009867b224e15a42f7874b0a56138c7f285a91b7a12fc408893a89c70c4433d88550caa3d2c85884e301f514ae33d874b002623442f78569224e215447f829306c214ac7f285a9068e) (q (ReplayFast.packedGroup 6 0x24e204dc29103ce004c058895511a630dc1e0895706420514165826d12b6026c577495ba07a08dc1f5495785220d9417f8c3691a714844ab886705fa237410682e71cc2234a4aac3c1016230a41338c4505fe0c844ab81cb12a90bfe148835b0b320ca417f495786421dec16582e71e05255612e81e709ea083c292884f10f61f8c7968938929f0c9c521494985220c9c1898a288e9f1d3c6c649479ace16ce2d983a30742318a2d9c9651ad10e5e0188396821f079c44885b305e6043c0134879875a1a3448846238026188a316c5e7080a09844bf450d90f218b2000c0010a19038e00080e284830004120489980022262311c0010c451b2600086c88b3b00042ce40c580020312212c001084913e600084f8815b000405641438002050a33ac0010ce9251600089868b9300042e4493b800225120cdc0010335204e0008812888f00042234939800224e2426c001109921ce0008872821f000408748a9800222a23c8c0010f21162e000858a9223000448849058002241244ec001113920d60008834873300041cc47c580021f12379c0010de50dee000837a839b00040e64031800200c236fc0010dbd156e000855a84070004101421580020852208c001082117e600085f88d9b000436646b380021aca305c0010c15182600086088aff00042bf411180020442266c00109990a6600082988993000426443b780020eda1d6c0010759073e00081ce926f048413649359e4e106c68e41fd800207f44a440938002024c12d462983b63b4a118cd0f0462315a2dfc5bf0c5124c6469882e924705144b9491585220482464c63921b91d7e6f884068ddf07a425c8e611df2285c0d4467d90ea18cc346868914890e561f183948997148c0fd86051aee09cc35a86bb099514de60786ee879717841a1c0010d82147c1a1435d85222374417434381e60d9486c875e857f18ec87b425385a60afc16a8c9c835705c419384ea82e328841ab89dc80f300040d5844304a63f94372834702e20f2c1a186dd0dd2004c491826d022a14847148d01097e0fec1498079066906e61d789d6835706ac33e828b080906ae22182530dca0d1c0e281c303720d0c37481ab09ea2d841ae8285061906ae22182531fca1b941a381710686004c07682931d820cd471383a903561c92129c24b04a614da40ac26d01da0a4a3ccc93704d916ee17d821a87bb16ec1ee4769805236320e4c5190391174628c85d08a8b3e3c2a2467f805a251a33bc53d129d19960d588c88bef14ec0c845f385222802168c6a506660b422f8c47f0ac914360ce809108fe3e0c27685030ced0b463cc82d0887b25dc582440f881e0a4a124c03b00a63fba105c6330bb104961f5814f1229048e00984bf087a18cc1c587e881ef27b487a407f8a323e42014cd7507a2323c03f80290e9e35d401e8cbd049203dc6c78d491b0614641058769102a15ec8ad86a50ed6201c5ff883d09ce17cc2f8866504be36e42868d2281ef1d3c498807f005200f465e8249006e318c28c820b0eda1d4407b812502a2360a03fc9310e9e01fc6c78123085e32f4124c2df1a91048e0008931024601d40cb819d099a3ffa091c07f1b1e24c4091842f1979048e3a7807f1b1e24c46c1851918c600bc105876d0ea2054409280f781f210a46bd407f92621d3c49a8cbd05ca17dc631807f02f2352470f86a50eda1dac3a8880702460cac273407f81da24d43a789310bee32f463187fd0eca1ddc05a807f011e348c12483310eda1d4417286131b0610d442380f712ae34da2fbc0e9197a184c49d85f50bee35ec69b89550cfe4374691807f0ffa1d943bb82490662255e4798dae92ab045c0098001032e06742668e61004d24ee3fe876b100e20f46a4493592621d3c0cf893500eb03a403a4935885635ec2fa8c63005e3e046a4450d8b621432498cd75079a36223a7cd7507a233cc1328c8e821303b47c640e38212038c7d0458d826a01320a6c50302990966009874e8043008412c42818b1a0a02026c0010099194e0698652925f196486248e38756238a02ac05517890b3632d86f6819b03348a2416d82da0b32227c4d1017d026604c844e8253004c09442ad83fe0ab2192c3251c75166e28f859a855707fc15545c9807a17220bec1fb02f9247e1358a228b27004c2c9414d8a16053210ac0310429155e00085568d8f1b1c365491d802624ba489c3fb0241086e10d8e7a89d713ac56f835314ed24362a38f1a8c5b18b467949018a421ca2471c3e320711086210850e8fc303bc202477f806e3b9a2e8c157046e1dfa0dfca1311c5016610981bf1f1a015402c87e080af3aa44ac80570ba1237e0a2830691bb399c17e89508d630cac53a40759f1a01d2311c5230b3a1ac21f4c49509362c7a120c5eb0c4609041f48281850214da1c5c6bf0b4a004c2d0838b10ce004c46d882e8b6f004c2db4899860a22623a7c74f1c6d2226193832914650966139833504b121661548ad48ad704842b5481d851604822b5c6350ad620723c5c65507bd1e263a3891706191d7e2c284c88ea7016c2ba4047999e011a2dcc0511ba5163e09091048adf19545e7456793663ac2116c53b0f1501363ab804d001a08b40cc84cc8a57319c6c783a71b0d13ae1ab835514c513661cf8408891701cc2b343c1826201cc2b3863310cd086610c8da70619) (ReplayFast.packedGroup 6 0x1c1d383a317fe2f8c3e78be90af60ee204cc091011e068202cc42b006b302c0508c0500fe2fbc2fa916b0f9620945ed883d04ca2ef2000cc0b0142301428b807f0986067c5d88bdb0d4a0b8c0008bef023e3722000cc0b00fe2f6c0cf8bb1014230141718179006a2f341688bd5016602ac0588013032e0674000811717d2009c044805900621ee45e38be30f5a0d8a01ac2e30d4a131c2618263177a00d46ee881f0eca1db43b58bef0f561d4440385f1024e20f45f480071f9901fe5d2804986fa302c17f85170092130c26284c117d202645f7836f0bea45ac3e987cd0e461e043d680f51dde0f8c5f18363178e01fc2b2896716ee2f3479d857d048e13bc1378bfc80ff0df45f480f50092302c17f80991dde0f8c1f383d317f201fc24283bd09620f4c5fc84c5098212cc0d88b7f15561664051917a83632f8c5f7916b0f9a1eb479d915f06c62f1c0fc84c50de6073c8a8827717fe00ec7bb8b9681eb0bfc1e98bf909560bfc605809917de45ac3e9878106fa2fa42b28bcd1c5e0cc427683d317f2137426d84c70986131425c84b710e603d45bc8b69155216641fa83f7082d03d62b28bcd0de2372c3668bd501ea2f6a04cc2ff01320f4c5fc409986fa2fa402484c3098a130423f80991dde2ddc1f18f1b169a0c4c589409986fa2fa423f86f109da302c02484db09ba2fd41bd809907c60fd45f181b117fe192c2ba40998132244422581ce80ff0df45f482ff0092302c5de83d317f201fc5f785f108fe2f341cc87650eee38bc19883fd17aa3dfc7068f1b07c63bbc26d844687fb302c5de82ff06fa2fa403f8bef07a62fe41cc876b100e11fc01984c70986130422687190b320ff45c18b7109b637c41fb8aaf082f028c4ea43fd981617ac5ff866717e90e663fe842b176101fe019916b00fe0b845ed437d87a20bfa1b1c4c7098a3e52199c3d117d10bfe0508c048363131426083a1036105ee73f8b9e809302846028c0b073e131c262817b075e0ea45fa8b9717c601241bf87b10fb61314260866b08d905ee5ff8c0b073e1314260817b172e0eac5f181b117e905ee6058517098a0bfc0bd8be285ff302c11e84c717ea199c33d83d117d20f8c585423987522ffa118cb6f045f106c1ce41b18cce1bb47c241a1979a02960448be88143099c1348ba517b6302c0508269036204845de803304c208bc2f3840905ee029426d84dd05c2161c5ee81a11762130c262818114fe1574540422f8b021d943e5916b08562fba0d8c26918162fe40d88bdb030e2e920d8cbdb0986130435384a90fde1dbc5de8581174902965e68be917b602943f840a1845e08c4605826904ce0a442cb80ef05fe0ccc77781b10472437c49f80a08363130446188b705221b540d888811636181c637878b0e610cce26383f703d644dc1488575117a20e40e942ff85221304212867b116e236441783f70a8e251a118c267045e0bfc07785870522130c260823104720de42ba90df03ee1c2c47a88790d1a0fdc1938a52847308e45c8823d178108c61998231172d0cce2c38291098613041bc857521be07dc38588f510f21a341fb8b128463302c2628513046205ec5ff4231898e08c45f142ff977a08bc0778291084a0bfc11cc239046e2e7217fc291084a03542638231172e2f8c6018bfe84630f8c2a388e4845f131c26083fb07e629241938b06840f1c4c32540ff9dde03f426d8398814b1edc044409b875e375204bc52d098e1314117804b040e40ac1c2408387e60482036c31101f6219a015c749003600ac036882f10ce21643bc850d105e3c84467815511be407c1be88c480db006c03d91470caa2f24445402b8526006e077801b051600ac71d888b179220ba015c01b111620bc1e0884500560afc2a589490b32173c41087fb04ce1484118806d07f644441b185bc80db25242cc8a250bee3e7a015c01b12920f044228c2904ce1664622401b8162079c04d828b012e099c00d8567021e00ac10884f109e6368c056402b8516079c0068041044a39a4165886d09f6204a00dc09701360a2c82780b103ce0a4400d8859041e00ac2a28e671e36070c07d82e705d21202015c1e70162025c106825d04ce026c145904f078203540bc8bc905fe254c07f82e70352000c2498045066631c46928cc3029e00ac04180a50e721cb4411806c86670a441ad855111b20fcc1fd88bd082e22da07fc7d1111203fc11e8c5718960ccc62340ff9abe34f46924097812e21ec32a828b0782026c05881e701ca03fc27b853d07f913de0f38291015a42340e181690bf6024c49c88d104d90ff6058809b07820a2c07281e7052213ec47f826d11d2073c087830111cd020618d8080812f0f0404d80b10522025c15f813511fa0bdc177871722fe0c0c208409783ce02c4145809b052209b404b854502d2227c15f82fc812f02c4136801309ee026c87b83fd12da025a1fec1e701623cca087c6af021d025e0f3828b209e070c0b48b81012e14dc18590050352136c44a8eee821f0fac11e874e813702c400981e705220f044aa88d312ae0c843bd81cb028a026c27984f50a3a30dc087893912b61d6c3cc813307f9043e14881e7002602c44aa88d307820afc4ab409b8782255414881e7002602c44698957064205140e581c30ef6026c130837911fe234486c8f7d0d561614264809d021e))) (q (q (ReplayFast.packedGroup 6 0x2260028bef011200cc1d785b901de00042148033098613045e38bf906c61ec43d787ed0f76026486e817909521aa45ed4089800a00045f78bf500b32e5c2168035176101361328032806f00cc1348c10800f09a4019400597ea00cc00287cd0f5a0d8c0038bb1178e00d40268b971f0a00dc07480511bca2ffa003c7cd0f5a0d8c5e3804d1f0a001c5ff404d80660e7c1d185b9172d001626384c3098a458c03f84150826001427483850f5e1eec02c8bb1006600f41d1800117aa02640268b9680b32ec40008bd51b520164802404d85d6013407540858aba1b6c04440778a461aec2f185a680b3000426384c3098a1304217842d1e9e372c5bb8b6907de2d72019c033174a01dc5fc808517fe028402c8bf880fb17ac000851f073e15b433986710b16157a02cc5eb00020e7c009807d0a3e161c02c8f7d0ce60a5c35a8608810b01dc0198ba5010a30145fa83a7172e2fe41cf83a117c602842c383e311c60e5477783c30a861574044c6d91269021603b8bf907a62e9203bc033174a000426384c300ee30140448be9010a025c079857907721ef45fa87db07962ffc3368001098a1304217847102a62ec204bc0770bce3012044c0010d82148c1cf8f7d0bbe2ffc04b8b970136047c5f1407780660e7c5d2808905220ccc07f8b9700ee04041f290a682030a441cf80770a62026c5f1800102022ffc08fc3a117e9040628f85e9099218242b940ff812e17ac5ff409b87c6014c07f408980662e94044809b172e0e7c3f0409b8136025c5ff409b873e0f445f485e501fa3bbc5fa84dd09b60e8c30481cd17c5025e1d38bf4811300cc5d28bf507a22fa41f18be307420e8c0c98bfe8067025c08f83f3024230145d28033012e0224080809b023e0fc409384c3098212cc25e8b870b322e0a093c089012e047c0098ba5006604040008bf91e72373416685ff079e2fa489f807c823f026c5d28033012e0224080811f0982131c2618b6f080e245460283d309662fe208fc0330982026c2638bb101de29245cb815117e9026e5d28033012e022408084c709860fbc1fc84bb1226301404d8b710b322dca080cbb1023e0fbc1fd83f9098e130c0808aa1154a048460283d30b322fe42568aa6823f131c26184c1023e2dbc55180a317ea106c4e78bef01de1f5c5cb411f80260fc400084c3098204045568ab3010630141e983330b322fe41f283bb09062ad435e83ad106a2f6c2928fc5177a0b7c5414089812e2e9426284c10112047c555839d07e6028c4e8411f898e13141fd83ef153e028c4e64089812e131c26184c50112047c1f784af16d1047e26184c509822ddc1ce84b507e60fc45bf812122f22dea044c03301122fe204bc033174a131c26184c50982025c5ae8b5f16ae0fdc4e480a31526026e257816b03d2068a04bc03317622e9400084c709861314260809b023e2fe40c18a91152e2a5445d83f707ea0f3c1e98be9180a0eec2918f7d0d761a3404b411f81362e9408f84c7098612ac54a8b5907ee028c4e5411f813600cc5d88ba509822a5c080c18117b5026e26184c1013612e42598b6281372e9426384c117f2026c08f810116b5047e5fc8033174a131c26181e9034605ac5ac810187c602861e78be881372fe40198ba50002131c261809b097607a40d181c502d62d641fa891f00f9026e5f180331e722e9400084c7098613045b18b5b127a18040b58a3d064e026c291851f0a4a30145ff8bbd22de41e204dc2cd0a1d022624981a88067000421780328073147c1164033974a2fe401c807d0bce0004291803317f20f3c5f483e31efa424c49d4039974a00cc01c800107562e5c0b0823880731d943d5808917d202845fc803900fb0f4c602403987c60004291841f122a3df47f3842d00f900ce5f180010066147c00387b50ede047c60281270bbe2fa42c38f7d01e61ad435d80130c12040489f89f307ca1f12003c4c7098a001c1bf8b97008a00e404d411f823e064e3a48b96823f00041768bbd0a3208dc81b403380022ffc7c287b50ede047c6028033172e05866f182ed1779047e5ff8f850f621fb4093811f17d1049e00083cf085e2fe208fc5e70b0e000429184c309823df4079869d17f22f6c0c384a8812f102420284bb07ca20d4549403397fe144408f8bbd0066025c7f88bc6811302241e88bcd04c2301208fc2ed000103d62168000814310bc000407f8bfa040c5ca40598b0e188c5f940498b0a132201ac4c5098205441d18a39000f131c2628160800301245d28c0b014230140008bf9079a2fa435180070986130401a84a902f210e403f4035981602846028049174a01643f7876f04ca00d203fc001086d01660038013000201240508c0b098613045d28c0517f22e5c35183cd17d20244460854117c605e402c84a917621fac3f7871b0ede0d8c3fe8bc71ca22ef202cc4c3098205e40c98199095213343f587ab0f9602648b580e117dd001e0248006806b45cc5de400781da2e92000c4c3098a130403f8bf5006a01645d8800101d22e5c0a8800714a6106c5264007898e130c1fb84ab148d00066058bf500b22ec400080a1180a01fc0038bbd007e02d45ed80990d4a0b8c3de88070cd6139a003c00100fe3e346058bf500b22ec40508c05098e130c26284c105ca1ff43b2876d0f561d443ee809921ba2e5c0a8884708de) (ReplayFast.packedGroup 6 0x234413080ef010600c4489859704d2207407880e501ee0edc056865502fe423414a82eb054a19ec28e83a91efa04dc21d8747148a15140b98053119620b440840538cf6152c02940ad81ee01bc133807700da23fc13588d1026e02bc05640f780ee01b40188918815f048413080ef179218ec14583a910b6181c1118128815b18ec4b9406d84ce01dc090806f11fe09ac468826101de00c448980ad015e19ec291917f227e03dc19184891fca1d646d781c300d903de44284eb1a8d02be018806f0242234403b80ad04d60984077891307520de41eb8585051613240578665086102be2a5891d0582110c14d8c5319c608dc26740ad8242079c05887731b4e01b203bc86700de0d94133806f024209840778031122602b44428865111a01dc4308fe5064502b609080e5103a09a4077891300de1c5c47f88d104c200c451d80ad0a4645fc2c2841121ce21f46a388a11b7a1a5428482eb044619840e1804312c6164a056c2f7026a20bc303817f028501de05890e680df01dc00985a1024200c4037843680ef004c090891300e643b413080ef010600c42cb826700ee0ea4057810d103a10b40fb81271e9a13f429e80ad01ee3c6c41740f7884e3f9407b40ad8c8a02b207bd0ed08b6293c0fa85b118de0c9c1948889069627aa057c5a1024210c4037c06f0a5d01de13380130242244c03990ed0b4216940418597113202bc03b828b015b0d6c07b88b680ef02bc09080ef0b4a168444c83b1010600c4489807703ea02b420e803f21f902be09080ef103a2252056c1f502fa0e3203bc93b086101be07780770d6a025a018c1210716048407780ad122600c42158261097e23fc217826b04ce01bc28e874b09220ea40e18173015e141c0f888d10a960fcc24985971c1e014e0bd90ed02a205844b9885305e2087414a80531da220b20bdc8a102a205844b98853043a133a0b0c2b900d90546063832110a60c42037c67b01de0ec41f9806f185220bc7f28dcb028722840fa8d44815b00c409083f304c2244c05686c1097e3f941e5842904ce03bc1d8891300de30a44508805023d02b6090891300620984133881d01e2039417b8143097e234447f8fe5127222c4056884e82870e2c09041278ac21694424814308ed025e30482030761014e54483831242347c2a5867b124d00c60188121078223fc13588d1051602c40f3826104ce039402991270cf63cb41d4874b1516025c1658d73227a231204bc195033602b404b80d99272213a04bc9231121014e09080e500620f0447f826b11a202c41f982610a460d0c2d4842f03ce03bc1658429179203641d889391ca6213a018c12101de0a2c05881e707e6124c489859700620f2c2178267012e22541d8800300a60d6c45b81f513da30ca018c121078223fc1338e0f0f1a0654018882e823f17cc50289d91db627fa08eca1d0b32288208dca050b322802081c24f052500a60c487b30cce00a45b34049809218ac46840058ce2162c0024101865228d207fd111110103d635b86bd0759029e0f38ef90026029c0d381a881e7281c41540eb847e09d2074c5e102420122071c63114d5038636e86e90e6903464fa831515c102ce44b87b2814b035c37486dd05221b9402686788143005c4b8409b89422c4a04cc291115501f61f6852912c10176218860b1489014e02e8053071e01f204bc0b30085022656c809715ae026404d8adf0942022204dc70b0c6639ba04cc09715ae2b6456d8abd11ae298c25185cd0fe61fe43c1881701322b7c346870b08d601fc0c683110a96187c7f2856f047e110413c409995b62b6455e85b114c60764239409795b22b6c382849509a61fe440b8abd0b62022456f86331866174c2cb854b0e1a2f3a044cadb157a16c41ac407f90a20d4c1a4407d81a23bba02cc70f1dc500c607783b101e203941f98031023a073a026c51f0c1215c201fc26f016e0cd2019c6b50d7616744a2400180022eba016c0010eb9009607588b8800f1f8c47a40058a3e25ec139400197ea00145f1803300022e5c074877e800300940198001005a001c5ff853b009a2ef401f82d9046e09a41208013180a2f34104876500b21eac03e80a4807f00042f58034800f00940a8803f098e0e9c0038be907c628da02cc02502a21314260876d0fba11ba01fc39f004a0eac5cb87d717de054411c811b0066131426080590132001c5f483e31c1211bc11787df07f61dbc6f18bbd007e461405a4059804a054426284c122ca1ef2003c059000e301202cc001004a1f5c5f783cd08522fe2012cbb1006601640558033011e0244000842d15e20af41758bef17d22f345ea802517b501660448001085a025c5f782bd05d62f5402c8033007a040c2fe807f0fa61e3c15082fb01c61b845e340978aae00ca044c0590066004c2e44059800a2f8a01ac51f0a763ec2002cbf5000200145f7805917ea00d45ff83a11f0a1ebc3dd8033013200145f780e9002643740448bb10b1a0382044cbf5006a2ffc1d08f850f621f6c26284c102a611ba01bc6230d6a132201ac001006e180c04b80350bc2012600983d7009213ec29c88ff00ee1ad41d6404987ae147c8a5804904e500d604b808902f6022460a8035006d025e01b8089075e025c60a8b9f006b03d401a8bb4812f00dc26384c30982048404183fb046100de0448005006d)) (q (ReplayFast.packedGroup 6 0x68e0fb806f0e19066629e829304fa0662057c515047501b61da82c880cb02bc162402381c60f040718493004604d448c8229094208e445b4023847208a4250832d0926038c0d1806d00461bf44da912f0f4a1d143e3828d158e3b743d483cf1dd627fc583806507e22bfa011c6fd136a078447788eb090e2c6c0118ad9065a44bc63787a30da216ac2d68817063e1ab42e786150c32136478940239636121c4da8135048a021431d81b322621cc401180fe83672c6c2d88ac7036640b439841b3963616c45638245010a18ec0d9902d15e506ce4da8b1b0dfa44bc3cf8793026a439c179809f052a18340d98338848b198c45b42398452126c0718f4910ce04d4042832b230a27f2114c0e304523d2451d422981c601b45028a3b063a2b7c0e8c2bf04ca07420d1c22900da068c071422981c63d240428a3501c6124c24d8f49010a08a419589fc845305ac8c040e381c608a411c89d902420c7418a8a63045e299211cc0e3094e08e456f831d140908e607184a704522814422832b045e0212071c49301c608e443f868d0fce22da11cc49304721274122826b04c6021418f824713e109ae11c8493093a091409082638d1a1f9a123c6410a0909164fe832b010a0c541ea8ae68483244c04a42398472021411fc32b13b108e624988b281c7124c25188830d1a2764071887502430cac04240e38b46165c4ec81df0d1a29cc09080e308ce419c3f387f9102e08e2071c68d14d2038c536841b091a3f5c1f9881a81c729a4539859703be11741f980e2824308fc0908a68847f134426c42398dae173c53942319d5e3814753422f8caa18ec7a540f781ee219a116c40720ca102210bc25d05ed082e39282f2840b0dcc169906284071a5c3b04031852200c206dc1c301b50696009820a829b195c0a6408f801e023a041c6330105028600680a0833f148473341818bb60a020b3c29d11b9052e0a583ac82cb0a943a640db82ce0592062c0c52075030628d8cee8157219c41782a5060d02160608181137203ac58e820301b62c845928599010a085c05540c18406036c04280eb163a2c8459285990e0e10341aa8a1f07de2c2c5be882f104217040608b16830303ac58e83fb0109036e04280eb163a0fec0758b1d097629d406d808502420d4c26a8a1e81b703ac58e84bb010a080c59082051372290456780ab87de2c2a042c08501b603ac58e8085097629d438783530696287c57b868f1fee067c042c20301d62c745928181010a10341aa8a1f097203ac58e816903d238d40d2918101561002109c8f918dd036e1018b2101d62c7425d8a751d421e943a28a03040a26e442e80da840b03ac7478b1c810b2c0c1018b210e0e03ac58e8b250302280c0ee83670f46205c2cc8c6f0b9e16bc0428b0b07ee26e2101c0eb163a080c53a84bb164a0a345658291137208141aa8a1f081a280c1fc83f510ba2c2c2da882f05460dd2102c291137202e40758b1d09762c9437e8a0303c20d9c3d2874507f218a4581420381d62c741fc820316160a444dc8179148203ac58e871516060a345658edd0e821efc1a28eed1622157458b420381d60fd458e419f81d612dc58e40eb81d613440cf84a5164a091453a419f833e219c41781f99c7e40fc32e865908f1067e57b80eb14ea0d2c27240eb87822c940758a1f06aa1932075c0eb03f20a4c1e08b250c9a10340cf882e83f307940758b2107822c941458687159507c625090b881d70a444dc81e307822c940da87f30f060a343268acb081a0d5405c8a1f105e1de4152821301d61f420dac6fb191906065908b2514ea05661ab81d70137129c2cc88f91d7902162a680d5013601ec0ec8065097610f40ac8461162212e40428b17093631820acc0d500f6019418a8aed120e05643bc819f04262b2c2d8837482b312ec2068c508137026c23286ff0a9a2c7479f87ff0f4e07640ed80651d3e0da448383c1105e2ae40cf840c8137119437f854d163a3cfc3ff87a70ff21d0c3fb875503b2076c03285011d3e026c3148181036a05620ecca01140615344fb41cd9bce25320d8ca01136e019458041a780d2267a03bc077137a2b4a0d1c16b092646020d0c4cd1fdd067e0b482a51075067676a81ad0d9d066e14883f900f5063601f910c811f007c047872681cf039c46440dd83c202e406e8745104206320ccc26d126e39b20cbce21012d03463ec80d0832b19dc3bd419388420db20c1c443049609b20bec71111e105ee32a82a50ef2415c14586771c5505ce102882e82c33ca4125861c82a30f7c38586350dc614e429a414393de0f844fc412b995a0b641618cd4825330a423241278402223a086c5cf1bbe036a037c38b00261afc35c86c1021a01bc46d86b90d7e0e2c086801303de20ba086c2910c12441207bc321062102ee36d86e30dd23cb435940af85ae0b5466040078c66001a016c0bb027e00b2056c5e70061016605680591226135202cc8370376397400984bb12261d5c02c88370376397400984b70e1e12ec1f789130d86393c22a8a3f1126149a056c83703763974009891320d6016631e828f00b10216255808481371c2476640838e16058a03bd15522ad012e02583a30e3a14fa037c8670ade0c42036c3e901362c62029c053093a1bd2029c12b16c900c6133807700da0afc133812100ee01b403788ff04d6) (ReplayFast.packedGroup 6 0x17ac73380490976004c09a80368093029c00285eb006a147c733840705260f74024852904fe159425983c1020a439c74040a78096080403880790e9200142f580350a3e399c2a5828b01e203b41fd80a9149e02cc053800d018e041c21782ca814f029c21789e08167116c876880f05a620bc12187790c822182054c0050bd6147c733808f9e4220ba025c5eb01f60a4c002851f0f2e012c0098e67015200f404780b2815303ec2f5829300960bb403c80ad04da092c80280a881f7012c1768079015a17ac14580ed07e620546df845280f7036c81d404b80e201e41cf8749000a17ac01a851f1cce03ec66e8c2d194233a46638c431c220b54025867f19da06142148cf080e303ec677851f000a17ac73380350e9201e41cf80ad00f603ec6a2864518be346401781190eda1ccc038814f0f850466169802f0412361207dc00501f6219a03dcd45000a25a403d40fb85d202a203dc51f000a01ec09e80a880f7147c00285eb1cce03ec009803700f61de441740fb800a4294054407b8a3e001400985eb1cce00dc3a482ef0866045c7bf8f211c1a01ec8738555230a05ac076895d09f6064c203407b8d3e01ec65d40b78c0610b47bf82ef1d0900de70e8381006d02ce2f580050a3e0bf47338930815317ac002851f02ce20ba051c24d0e4d01e600280d6809b005c0078fee8093399c4ac40058bd60012022ca091fe500164b780050ce219cc8428049073e158c846860503fa17bc208858b0c760a4c07783fb07e6028c42d82031e1e3cb47f281c30642159c1128045024618cc03c83230099028e454832502820c32026c12d18a5012631d86710a3e1ca41868141028a15c429d877b1cfe23b4339804d210a00142cd8dd10d1e0cf414980a900920bb413382110eb6003c1e485cb016605da024c04904d90016338851f12de028c00287290ef60c340e582890496057a002c51f12de0014051c03f050a21c2002c96f01f619c4061851f04de02dc2b18119000a0a2c069863b0ac6147c264850701461a0480082650ce6433408e40d381a62aea08ec75f1dbe3e842ab844307b20db4402812b0926288408e8ed681f725bc2b1800501f602b413780b70a3e18140fe85ef007e09b410182e90ee903ee0568563000a147c338826f016e046418480fb050a156c3a3891d04da083402082cb0886172a002c26f016e19c4339851f000a162c142886a82bf18ec2cd4047805e011a0aece67020904f61758e1c825b354c6ad85d119c50466312803f053103ce247842305b9037628f861a816b30ec62c85bb189101f6104876d0e6607247d48d10806f254459a4011938a06bc4d580dd01e5002628e86cb0b22002429084f50a7a04b402a801105e225cc17b83010bd601f4145827d006e09b421c803d0cea2aec26e840680fb17ac290851d001213cc75890af1029004627a8009025a01f400882b880fb14743868677051a00dc1cf84f509e607ec45a85ef10cd0046290851d0022007c00c8eb11fbe0a2c05a826c801314f402a868f0a3a13cc43b829f0aea164419f85210d3a04641d4807d033209b41f9828b01e236fc71d840308a60624167800880fb148428e84f301da097c203879900f900de01b85748147216c7154037800e449c3f440078e16001c88290df0ca200dc33c4007802607bc003407380e6449203fc24b12b101262f0804880f7053c62f406d9136276202cc1c5037a1b7a016ca01024201ec591815d136e00b458d81e3036a1ffc3d380591d5e29ca02cc0131402016418e8adb026a074458a80a300da160c09e913d071e286202cc02d00b101b623a815d136e00b458d81e300f62c8c0da87f30f7e01fc56d81350596028c8ba806d2279028e31d820a80ff0c74500407b805a057403d835b0b6e102203dc02d06b618cc0ae801300f61764204407b8d9207ba036c37700da2c2202cc15d081100b6011817900fe057403d81b1136e28040ed81730146090402c83ef162a2c3c584815f005901fe25c84b7036501ee03f807b02f3062c539407b82ba01ec4898639136e05e40b980a321ba016464c867d20a106ce0b98a7280ff05744db818b14e605cc0518c1d04d2448c77a807f18a5062e7a4835a82e72c8c0c581731629062e0ae89b701460c64591417382ba26dc0b98af5205a0a4a0b9c0a30d2105760b9815d010905ce19585f282bb05741fd817282bb2c6c2f9831d20a62b6c32a83df02ba2c8a0b9c17315b60c742f9417382e62c6c117905282e705745e48b23038205420aec0231da20d341aa905315b605ec57a415b8c9e142c27a84fd179e0a643c888010ad6437a09fc3bf080d04ee32786108187003400b821d0891028628182b104b500061488031127e0a2c1bb813b14022b240ee80a107ee07ac2a38b0915d6030c1f087c90002056c1cb86e702410286148828b027628048278b1b08ce1c240c587f70faa414c1488a01006224fc1bb8f21161e04fc22290690c8e0214050911f11fe0e6a09dc59700620a2c148893f06ee413c09d83f70287151c0b9413b828604ec0ee8ac70b6214cc45b88c30366195488087790e6104ee0ee846702ba0cac4a090f50fee021418a86d30faa2afc1908f2102761114562414393de16c487c88210ff61f1c0a183f713fe008c0f28e12836743e438085b121f220843fd870703160c5407f83f715c9)))) (q (q (ReplayFast.packedGroup 6 0x3872022c029014e03bc614804380020bd401480a701da007400180ef09d63a4c45a83b11f0e172a014c029000600d2014c28b00060a44021857500520c4442786550ced00a60788003005238a407680010522010c0e080e512720cec82481cf0292213414585450aea00e407788b5209a01143228d8705b60222022c8b51186020422c4043800600a471480f101ca0edc14580ed003a000407783f3008607fc17a8dbf10ce0c442b48563008e172c49683eb04a2055c0df404380060c44001828b10ce19540ca4029800600a401ac67b10cd00a600183110a960394078843502220a2c076817f006a00a442588c51c1a2b52014c4370926007401c81f3007243b41f9828b01da000400180ef118604940228028806b10dc07280f1086a044400e8039052207040528481118a08540f980bc80631324499402980060a4401683270636287200ec00310ce0f5400e401b87860f1427984688003000428e803104c2000c07782910ea6070439480f7109e070c0dd81cb1272004489383468003006c145800304ce00c401c80ef0522219c45a80010b660814044401b803a000c133803101de30a4446917710ce22d400d8655040a447c0d5401d8622000e01a8641006a00a401886cb09260fcc00e820f0086000c01c90ed002620bc132805f07520d7478d82e70962082a02fc29106b600e445b8e130fe61efc077805f00de06240878669010901be148835b07660a2c037854f065601c2037c085117a3bac45f405f85163fcc022832b114d00a6021801d006a03bc148857506b620bc13288d9128e023c2a383e30ed201bc0e9401d85e20bdc01a81a30026010c076828b0052017c365826d006a1bac1488575006a007401c80ef017a413c094807c80bf00d414880430aea024c01c826100de16847778431026e41f402f904f07c60e4440485d480bf0a442ba8035003a000c01c80ef00be15244a18a5080530a2c0768043006a03bc01883f30d9609b46df849301522254014808481530fcc6df8031000600e487680ef0522152c45b835b10320fac0ab8044808700d40ad81510085024e2d2863e80fb03b43d940438e7a00d6001807d012600d4021828b14ee00e4876868714c1024e03e80030152228404940a9815202c40bd884481633b6401a40a980fa28ec03e803501d6000c0548357047d02a603e803501d6000c1958eb713b1024e27280348087010c03ec28b00fa00d40018329064e26bc5068ed080fb00d4001832700fa284476c89da80fb0c9c03e8003007243b401a85b11e6a02a47f9407d806a000c03e82911da20c9c52e407d85220c9c46a89e8806b00e401a8b1f064e296201ac039000600d4538809300fa0a4475787a3102e121c2e780a98a962f2201ac07d000600e487680a9064e279c1ab80348153166403e4093807222da03ec29100722954193802c8007006c00180a9016204d40d484930eb600e4148802d07821cc4470870903be135c3fc881700fa165c01882670b9e24a415f808e80fb238481d80ef024a21b441383f3128e24a203dc845069a0342001c0b1026a40ec0b580ef00fa079c0018e6105961d6c00980e50516004403d809305e60ea40dc820b04460c0c83b40a9816204d40d480ef00720a44054803100de23ec1339113111a18ec2328d44815302c409a903b035203bc14885cb10da2f7441383f311da0f041b98d4b0036138a050c86f0b32355a049c29111da03bc058807d03ce0a2c062809301b6307c8828814812b1dec0b3407d841a175a038c9f91dd62ae202fc0d508ae219407140498956017a01cc09506220a441fd807d038203bc1fb8575007201c40f5913702a210944228191009216644a4409585220fec03e80790ae9023e2a68551010901f603883fb07ee03bc0a1894680e301c41fd8a2500f31a8432a80111e9501c61fd88d880bf03f42f283c50de213b40e78017003e052a025c599042500e68b48039040d012601685990321011e05089750571010e148802c806f28141aa89f0806b129c109402f8bd61e143b3840707521e1a010c1a70059004628f80050bd6399c04780a7009601c403c80ad073e1d2400285eb006a147c733854b00920044527876300420af43208037008600bc11b807d008e345a021ce4d189a316461d89af04560c5c10d403780e201e41cf8749000a17ac01a851f1cce152c0a98157064e393405a82eb184d00860388005002217ac024804b0e92147c7338243120e0be41a9812703e90046010801109b612ac25b807900261d2428f80050bd6399c01b8779032e252a010c005105d004603c8049014e012c05680130e92147c00285eb1cce152c021842d00be261459a862f0c8204dc04a825f08723b047c68981011a022c0b785f909be065c0108010812b0fbc10080b280bf04f477a90048087010c06384df00f210cc30183ef0092029c056800510c6017c1b689111f42045202fc0050c06218c03c83ef009608040568095016e3f940c08dee808700142f580350e92031c0de851f1cce06ec02f843300960804009895d130a0c3427d8e0d0dd202a402180f2818f01e421983ef00960804056851f000a17ac733883709c2427c36d86dd05de045c70680b30152097c0e5830d0d2502ce49581148153029c00285eb0a3e0572024c04903d212e405487e5230a2272054c51f000a) (q (ReplayFast.packedGroup 6 0xa40824099805204b204bc029090d0246014835a811b00a417e408b8052340203ec02919a101de014871680eb00a406a40618052296a02bc029016101460148a1c808b00a4022403d8052036a00fc02900a1005e00b803d04ca440c049401784be005c25e810904b23d845f684b100ea02641328057085e190431e862b00220f64007801f01d603940c68418803f1af435b815f000e03d4030865b012e007a02bc093005202640af8591002e12f4735808b04be2fb4479842b00a201f43c383891576015c0718061125e047a00fc02914a20b1c03b855318d9005e03a83c10132057c36580112246097c0038265013e030400b801f011a024457882591d2a0f640078a1f06c22214531870315a103061e08e6a80eb097c04c80c1097a01d2060c02901b6057c401902700061c9c0828e6b037a3be204cc26909aa024e003886680c3038c2ca88cc80b700a403e403381be0c1a015c8a3018100a602d828d0bba17b40cd8e7f07e20eac1d780610056024c2f387690f6600cc5e4866d022e20bc45b80851e361a6445f8233005100ae01583f10131012626e80488057024c6df83a500560f14026805a8057016c6df8fe50bd6034c2f6803b01ce00ac0cd80e90bca03640d040e98126179c39d40e78056179c073816314f5039e01d85e71ec620340158a7a81a719ec31d890a8127024c02d40c989d6045445040c189d611aa049c02b01cd010e2f589008043019c0104007808618cc00387e90d121a2c049813700a1024e319896b000f179c003405f839a0762023c49d008d0006091800080af083c04940538b8a034a021c0ad034900d61568124803302d40338a04801702b40ae80190016179c48980351e96194488240358032179c4898574803300d40568e7f015a002c33d801904c2032433d894700ae375c59a400b80861684291800b0286057c00c86c10d7613840dd885f1669010e2f389090a46179c0af88d11efa162405680e90dce00d43298044806b179c06d401984ce00d400c82b709fa42dc2f38043025619ea021c035166900660218113003200d42f3805f044e088477f88fe806b02b40af816b0d4200d40f4814f02de39fc13085e701f62344134890305723f9402984dd02c9014e02988691d2603042958a8f030e0b8419589dc81f7057c0b5814f0d4205bc07d868915b903ee0a785e702ce03ea0b7c6051e4a132c27d80fa806b057c0b586a1006a181441b8f24806b057c01a816b80f21cda0b3c21f01b505962ac8a1f0aee36743358d9882bf179c05680508027170c009415d8bce014202fc2b3056a00647ea4013802616fa000c00100bd00860008020805f0004017413f800204fa03bc00100ed01660008058810f0004043415b800208b20abc00102f90556009836a8207000408140e9800203a20a9c013143105460008936829f0004316414d80261bba0a5c0011dbd0526000840e8287004c44c41058002041209ec0130f1104de00983fe825b0004310412b8002163a094c0010d8902fe00080be824f000422740638002018a092c01312a1048e000845e823f000448d411d800210e208cc00104a9045e0008856822b004c0b241118002233a087c013122d041e000876281fb004c2f740fb8026158207bc01309fd03ce009849e81e3000486840ef80024282076c001138903ae00983da81cb004c1e340e380260a3a06fc01304f5036e000829281b300040f640d58002267a068c0011385031e000898e804f004c01340c5800226b205ec001134902e60008992816f00044cb40b58002268a059c001132902c600089c0815700044c540a980022632053c001134d0296000899c814700044cc40a180022642047c0011341022600089ba810300044c4407d8002101a038c001133501be6a4823d18990026008800880db0c6c18f808480bf265423189c880a30004204404783ae0c64118835707a23b52022c0010809010e00080ad0c5900e61a3834105d21f8a015c02b0e7e0ebc2ee85ed0067219c1888e2b0c3d00ae015829100a205542f38ff1051a409c31c82ef1d663d7c13684fb054a096a015c13500720bdc0088bc9051a0f044178f210ef2066c1488061005600cc42b40398e7e0a440aa83f1009e0a34124825d078200e4107803b1792066c1488061008600ac42b80ab006722dc0fa80230065010e14886390bce454c22a814d0dc60c3c80983c480730ebc39f40338e12134c3fc87ff0e861e9c0f180df01722b340db8ac0805316d41ba401d80da0c9c358400b80261ad435d8609001600ca007c2530255000e00f800f014500060008029014e03c4072800301de00e400e83b08073000401480a701e2039400180ef0072251c00ed177003a219c31380d88073000c45a401d8eb605a43be401b94160052000c029014e007400180ef008613ac0008c2922ee0ec44a3817680030114001801d0086110c0ba8029014e03b4000803901de09747138e23003605dc4a38eef097e1e8200dc0ed0002000c01c83f30036048c08a40438052029c00e8001007203bc148804700860bb411a802d0142283c08f4043808e00a405380ef1a1a010a023c029014e03bc749800322ee0ec445a40458052029c00180ef008a45dc1d889471169011601480a7003a000c01c80ef008a097429282ed008e110c11a8805069d011e1a083471c56) (ReplayFast.packedGroup 6 0x14442a8003005e1c4c0aa8905004a003408c402f807a000c13e80410062158c2b480ad005e00f41d48024805f0144008885504ca0474017804f0b2a4272001c01110aa000c01e8007007600fc02d807f00a500fe1d4803d00621c4c09480248077004442a803d0ac615a432a803b012a027c01f4041808200c401e801100a2215485e800300b2013c085804905661954099844880b300f41328e2908fa02c2020c031007a02b40ea80410e55012609a8030808304d47144025807e0144419804900b614a40188011009e38a412e8041000e215402986550186009406d80cd01fa04ec21590e70646351c45280c880a703fc03d864d1089012602888330022013c12e885500a202b42b4871302aa16541f78079000e01ec024873a807f0ebc008885500a200c42b1856900b202b4029803f02ae15fa02cc00710aa0144056805900563c0c395826d0006034c1258dbf0aca03cc83e88f707de030c45781c3091a124c34d8183111e3b4404b8d4a80b3215402880ad05ce1cac136816101a639546df907d05520fbc0038431092603fc03d8ed0806300442b480ad00b2005c023803d04ba083402888550752017c030871302aa00c42ca406190aa016c29480318062082a02fd1831e3644f40a3825680b3004402383a900b20974332843480b3004400b405793d6297c3ca8a328007000c01e4043945a289c76c89de804f022c12e8043051100861ab8e708033097413e8c28802b045c0138015008a0084042800b065600640078056802b01940428027064e0e7c268805f000200540308059001e27aa032c02706560004005800f0202024402bcecf003901360fc89f4808b019c0348000804300840164027873e007a007c00f000a20bc0328027061a1b6c6f8801e804f001406b8e7f11b2251c754800f00da00ac41780650262001432f8dd71e223c6c0bf890d008a0e44825918702be01dc27c8026801f01b4026400580da00ac09a8071078220bc032807300ee00f4002830d00d61ba402b80b101ca005c32188ae800b00f409a8065015a0a0c13e80df043a009c18182f3001e001429280331b4a043a013c21d20f60c2c15381530e56083401380f7013a083c2c588cc80e737c425c814d0db6086410e803c80e304d402280d9105d01960a0814502a60b2a004c0090e410176125803c80b31664086403f8ad203f401f8ec680ab1cac01e404780ca011a027c2f1058200aa026c1350055003e177800f0055011e179802a802f1f0417b802a802b297c0058a568003000405a8007022d000600a80710002011c040401580ea005c05a80150152000404083570b323afa00ac015016a005e005815f010612c489180ee802b005481680b8802b005405980010102129c03a859906a21e6c420881700ea441c055401580ea00540528599000202041f780b70b5e052c1ab8c6e802b000476c8080800301d4026804f002a02fc00b8073016a00040158355014a40b402a80b8809f005c03980b5002a02fc05280750d0e02a2026c017009a01cc05a404d80ea166400a80a500e2125c3418015014a000401580bf06aa391200bc04d00ea00540528705000200ac0478017016a185c2cc84a1009e01c434182710ee20cbc05b81ad10861fec3ce8f5509a611ec1d9810708160e1c84584510dd204e2027c015014a005c05a84a100ea16640af84b31b15005e0478075002e153c05540178916004425e801502be005c2cf404d803e00560008f4901dd000600081310169000600a80a5094201d42cc804d00021fd4405818f017204d431d82f3054a028418980aa802b002c05a8f49000301d42cc808f0df204d4000804d1b8a0052000c13500ea166415e86f903d223f425c9185008a099478c8071014602e485d849b0c920d340c780b719c632b4027883f07de03e4057882910620004337401580ea166405280bf094207c400a834d0c2602e417982a501d901160e381e9097205347ab838f0726011201cc169007209b202bc0cf02a611f2027c0750df20672026c075014a02fc2de402b8056013402c8057009e3b3c531404f809e017450f402b80b200ac0058ade80b3016443d405d9e9200aa02cc02b00f2222a02bc02b01de031c0ee8057001603447a480a701e2026a015c02b018e00ac19380c480ab1a140f8402b807a0154003802b1186128438f802280ab287c027c32b065227c2015c867118638f4049804f205a014485e802b064e05c2028ce2b0022449a027c35f064e06fa026c051064e00b201dc1cb00aa0c32019c0331cfd002e01d8641096e002c77a90c90e1e13840dd8633166a3bdc185403b896e25ac38780ad008a141436381f706e2138402e81bb0ded001629e800501b900ce019803b00b23d8c292902904ba00f400880b1087e00d4182882e80670974132803b015a09240268111205200cc107804f086a0bcc30780e105763c6c487813c81c30bcc107825d007602ee155803c809f044401d90290066013c7f782e711be20ba027c0e1013100ce01d8e170cf6097459a803b1fde013c8148111009a092418680330cca02ec45640e5849e10fa071c4d1003d00a64a78b04804300a401040df8052059a04ac0290129036e014813e805b00a401640878052021a06cc02902b5017e014805e81ab00a408d40d38052040a060c029033d02c60148148813f))) (q (q (ReplayFast.packedGroup 4 0x2ec0154035807a00d4015403b91fa00aa01cc337005500de107802a8063032c01e4019825e00aa007c20d0055002e01e8001003200cc007801d001609f41258ccd06962222005c1110066000401e8151124a409c800828700150066007803d0002006400e882f064e0ca4037834b135e40fc519402d86360002011c8c705e5004e031801280370c9c194805680272294626400b807a027c194832706261ba400980c31455000600d80311e9200dc00081dd001600b401d8e9f0f4a008c01c8a76804700040ee803b005a008c025403b807a00c4000800b09d62284125802f00760d5c18a8a64807700c400584eb114200f4125802f108900e601185c6806f002c01b80bd005a0564044403780623d2400d403182420002017c2a50932070c1a0401f82be09b401c816d007a083404380268037006c01580010656021400f80031791006e18e80008017000400381208003002c000801e801700bc0058007006e238400089ff005a281476c89d9208205a478780fd024e0354011801b007a184c3f190bc805f002c007882f10ce27641ab834b009a2812005c00113fe008c768400180162814000802d005e3b3c470803d13b218dc85e402f80020784502802d01aa008c1094025947a0c9c57f400d979200aa001c0110ad202b401e83a90082) (ReplayFast.packedGroup 3 0x39fc0228c4d001601447a480211089002e0008045064e0c4c0018e7f189a012c004c0070d3e010c02e802e800b00041938ed913c5000e00183af0015000e015800b0006005c0048005001e01f400c8098800b0024005801100060004002882f003a0c9c447832900923962004c0170016004400180ad01820024000804f00aa0a540ea882f0092006a00bc00b0022000c00b8047009a00dc00780c1011a00d401f80228057002c001806c801700b4006806d001600aa011c0230055007e00f802a804f009c01e402f805e00aa029c0c300790146117802a809b085c015404b857e00aa024c607005501060b6802a807f)) (q (ReplayFast.packedGroup 2 0xb40028265001200ec0008015000a003c0198045189a001c12e8003002601040068087004d00260028033000201146268015000e0974132800306260c9c004801f01c60abc52c4005805a00040018005002a221a002c0050006002c0288a24800b000c00580250006001c014804b0009002e00380010006) (ReplayFast.packedGroup 1 0x300121cbc0018009000200a400388d880030014007800900020974019800311b228941938655005e28bc029834d007201bc01880268013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24774 : (runProg 6 (evenMask 217) (s24774,get4 s24774 0) p24774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h34 h38 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s24774 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z4934 u76 76) u84 84),Z864,Z864⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6560 u34 34) u98 98),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R u113 Z2943 113)⟩,⟨⟨(R u1 Z199 1),(R Z4052 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1159 88),Z5110,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2328,(R (R (R Z6982 u34 34) u94 94) u98 98),Z2328,Z2328⟩,Z3124⟩,⟨⟨(R u1 Z424 1),Z4348,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,(R Z5274 u84 84),Z1381,Z1381⟩,⟨(R u113 Z2533 113),Z7290,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z688,Z4720,Z688,Z688⟩,⟨Z1788,Z5860,Z1788,Z1788⟩,⟨(R u49 Z2719 49),(R (R (R Z7759 u34 34) u98 98) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R Z4978 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2115 106),Z6729,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R Z2990 u42 42)⟩,⟨⟨Z249,(R Z4106 u76 76),Z249,Z249⟩,⟨Z1259,Z5167,Z1259,Z1259⟩,⟨(R u38 Z2362 38),(R (R Z7043 u34 34) u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3190⟩,⟨⟨(R Z481 u42 42),Z4464,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u28 Z1408 28),(R Z5310 u84 84),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u113 Z2571 113),(R (R Z7413 u34 34) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3323⟩,⟨⟨(R Z718 u94 94),(R Z4749 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1826,Z6028,Z1826,Z1826⟩,(R u86 Z2788 86),Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1037,(R Z5019 u76 76),Z1037,Z1037⟩,⟨Z2198,Z6775,Z2198,Z2198⟩,(R u106 Z3010 106)⟩,⟨⟨(R u15 Z318 15),Z4160,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u28 Z1290 28),(R Z5210 u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7136 u34 34) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3220⟩,⟨⟨(R u79 Z550 79),Z4580,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1494 u94 94),Z5550,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2633 113),(R (R (R Z7689 u34 34) u94 94) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3392⟩,⟨⟨(R u79 Z746 79),Z4823,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1917,Z6223,Z1917,Z1917⟩,(R u127 Z2849 127),Z3682⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5058 u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2251,(R (R Z6844 u34 34) u98 98),Z2251,Z2251⟩,Z3068⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4222 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1306,(R Z5235 u84 84),Z1306,Z1306⟩,⟨(R Z2503 u108 108),(R (R Z7243 u94 94) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z630 15),Z4686,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5777,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2679,(R Z7731 u94 94),Z2679,Z2679⟩,Z3465⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4909 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z2002 u40 40),(R (R Z6534 u34 34) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u88 Z2898 88),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3774,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z888,(R Z4958 u76 76),Z888,Z888⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z6566 u34 34) u98 98),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u1 Z213 1),(R Z4064 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,Z5134,Z1181,Z1181⟩,⟨Z2342,(R (R Z6995 u34 34) u98 98),Z2342,Z2342⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z437 65),Z4370,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1389 u92 92),(R Z5289 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2537 113),(R (R (R Z7343 u34 34) u94 94) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z693,(R Z4733 u76 76),Z693,Z693⟩,⟨Z1797,Z5869,Z1797,Z1797⟩,⟨(R u113 Z2733 113),(R (R Z7763 u34 34) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3553⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨Z969,(R Z4988 u76 76),Z969,Z969⟩,⟨(R u106 Z2168 106),Z6748,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z2995⟩,⟨⟨(R u86 Z276 86),(R Z4116 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1265,Z5178,Z1265,Z1265⟩,⟨(R Z2371 u42 42),(R (R Z7097 u34 34) u98 98),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3197⟩,⟨⟨(R Z485 u42 42),Z4492,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5441,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2594,(R (R Z7583 u94 94) u108 108),Z2594,Z2594⟩,Z3328⟩,⟨⟨(R Z722 u94 94),Z4756,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u104 Z1850 104),Z6104,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2806,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R Z5032 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2230,(R (R Z6808 u34 34) u98 98),Z2230,Z2230⟩,(R u63 Z3024 63)⟩,⟨⟨(R u79 Z335 79),Z4176,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1294,(R Z5219 u84 84),Z1294,Z1294⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7179,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u79 Z557 79),Z4628,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1501 32),Z5581,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2645,(R (R (R Z7694 u34 34) u94 94) u98 98),Z2645,Z2645⟩,Z3405⟩,⟨⟨(R u79 Z750 79),Z4862,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),(R (R Z6256 u34 34) u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2859,Z3688⟩⟩,⟨⟨⟨Z161,Z4020,Z161,Z161⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5063 u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2261,Z6860,Z2261,Z2261⟩,(R u28 Z3086 28)⟩,⟨⟨(R u104 Z392 104),(R Z4234 u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1323,(R Z5243 u84 84),Z1323,Z1323⟩,⟨(R u49 Z2515 49),(R (R Z7248 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z647 79),Z4694,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1659,Z5823,Z1659,Z1659⟩,⟨Z2687,(R (R Z7738 u34 34) u98 98),Z2687,Z2687⟩,Z3491⟩,⟨⟨(R u79 Z788 79),(R Z4918 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2009 104),(R (R Z6539 u34 34) u98 98),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u104 Z2902 104),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z914 u84 84),(R Z4965 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2102,Z6667,Z2102,Z2102⟩,Z2961⟩,⟨⟨(R u65 Z227 65),(R Z4072 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5149,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2347,(R (R Z6999 u34 34) u98 98),Z2347,Z2347⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z447 65),Z4418,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5301 u84 84),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u49 Z2542 49),(R (R Z7353 u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z697,(R Z4738 u76 76),Z697,Z697⟩,⟨Z1808,Z5963,Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R (R Z7768 u34 34) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z978 28),(R Z4998 u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6759 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,Z3002⟩,⟨⟨(R u86 Z287 86),(R Z4124 u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1274,Z5186,Z1274,Z1274⟩,⟨(R u106 Z2380 106),(R (R Z7123 u94 94) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3201⟩,⟨⟨Z502,Z4506,Z502,Z502⟩,⟨Z1447,Z5497,Z1447,Z1447⟩,⟨(R u49 Z2606 49),(R (R Z7591 u34 34) u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3355⟩,⟨⟨(R u15 Z730 15),(R Z4776 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6131 u34 34) u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u63 Z2815 63),Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),(R Z5045 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2237 u108 108),(R (R Z6834 u94 94) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z344 79),Z4184,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1298,(R Z5223 u84 84),Z1298,Z1298⟩,⟨Z2454,Z7186,Z2454,Z2454⟩,(R u63 Z3238 63)⟩,⟨⟨Z580,Z4640,Z580,Z580⟩,⟨Z1510,Z5704,Z1510,Z1510⟩,⟨Z2666,(R Z7710 u94 94),Z2666,Z2666⟩,Z3418⟩,⟨⟨Z758,Z4890,Z758,Z758⟩,⟨(R u38 Z1934 38),(R Z6408 u94 94),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R (R Z2883 u24 24) u40 40),Z3704⟩⟩,⟨⟨⟨Z165,Z4034,Z165,Z165⟩,⟨Z1141,(R Z5069 u84 84),Z1141,Z1141⟩,⟨(R Z2265 u42 42),Z6881,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3099⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4240 u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5248 u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u113 Z2525 113),(R (R Z7253 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z658 79),Z4706,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5829,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2696 u84 84),(R (R (R Z7743 u34 34) u98 98) u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4923 u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2062 104),(R (R Z6548 u34 34) u98 98),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u49 Z2914 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R Z4973 u76 76),Z940,Z940⟩,⟨(R Z2108 u42 42),Z6715,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z2983⟩,⟨⟨(R u65 Z238 65),(R Z4092 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1247,Z5154,Z1247,Z1247⟩,⟨Z2352,(R Z7027 u108 108),Z2352,Z2352⟩,(R u127 Z3166 127)⟩,⟨⟨Z455,Z4454,Z455,Z455⟩,⟨(R u28 Z1404 28),(R Z5306 u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u49 Z2548 49),(R Z7365 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3317⟩,⟨⟨Z708,(R Z4745 u76 76),Z708,Z708⟩,⟨Z1814,(R (R Z5992 u34 34) u98 98),Z1814,Z1814⟩,⟨(R u38 Z2767 38),(R Z7843 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z985 28),(R Z5015 u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2189,(R Z6768 u94 94),Z2189,Z2189⟩,Z3006⟩,⟨⟨(R u15 Z308 15),Z4142,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1286,Z5191,Z1286,Z1286⟩,⟨(R u106 Z2387 106),(R (R Z7131 u34 34) u98 98),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3211⟩,⟨⟨(R Z506 u76 76),Z4568,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1470 u31 31),Z5531,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2622 113),(R (R Z7595 u34 34) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3373⟩,⟨⟨(R u79 Z742 79),(R Z4782 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,(R Z6192 u94 94),Z1897,Z1897⟩,(R u127 Z2837 127),Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,(R Z5053 u76 76),Z1065,Z1065⟩,⟨Z2247,(R (R Z6839 u34 34) u98 98),Z2247,Z2247⟩,(R u127 Z3057 127)⟩,⟨⟨Z364,(R Z4202 u84 84),Z364,Z364⟩,⟨(R u28 Z1302 28),(R Z5231 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2479 u40 40),(R Z7222 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3248 127)⟩,⟨⟨Z587,Z4676,Z587,Z587⟩,⟨Z1519,Z5763,Z1519,Z1519⟩,⟨Z2671,(R (R Z7726 u94 94) u108 108),Z2671,Z2671⟩,Z3456⟩,⟨⟨(R u15 Z762 15),(R (R Z4904 u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1990,(R (R (R Z6494 u34 34) u94 94) u98 98),Z1990,Z1990⟩,(R u88 Z2889 88),Z3726⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4044,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5094,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2317,Z6929,Z2317,Z2317⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨(R u1 Z415 1),(R Z4250 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R Z5257 u84 84),Z1341,Z1341⟩,⟨(R u113 Z2529 113),(R Z7283 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z671,Z4713,Z671,Z671⟩,⟨Z1770,Z5856,Z1770,Z1770⟩,⟨Z2700,(R (R Z7747 u34 34) u98 98),Z2700,Z2700⟩,Z3519⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4929 u76 76) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2073 104),(R (R Z6555 u34 34) u98 98),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u49 Z2927 49),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u22 22),(R (R Z4935 u76 76) u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6562 u34 34) u98 98),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u113 Z2946 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z4054 u76 76) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),Z5111,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2329,(R Z6984 u94 94),Z2329,Z2329⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z426 1),Z4356,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R Z5275 u84 84),Z1382,Z1382⟩,⟨(R u113 Z2534 113),(R Z7296 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z689,Z4724,Z689,Z689⟩,⟨Z1789,Z5863,Z1789,Z1789⟩,⟨(R u113 Z2727 113),(R (R (R Z7760 u34 34) u98 98) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z965 u84 84),(R Z4979 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2116 106),Z6731,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R Z2991 u42 42)⟩,⟨⟨(R u38 Z262 38),(R Z4108 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1260,Z5168,Z1260,Z1260⟩,⟨(R u38 Z2363 38),(R Z7048 u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3194⟩,⟨⟨(R Z482 u42 42),Z4466,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u28 Z1409 28),(R Z5311 u84 84),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u113 Z2572 113),(R (R Z7450 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3324⟩,⟨⟨Z719,(R Z4750 u76 76),Z719,Z719⟩,⟨Z1827,(R (R Z6062 u34 34) u98 98),Z1827,Z1827⟩,(R u86 Z2794 86),Z3617⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3878,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1038,(R Z5020 u76 76),Z1038,Z1038⟩,⟨Z2204,Z6776,Z2204,Z2204⟩,(R u106 Z3011 106)⟩,⟨⟨(R u15 Z320 15),Z4168,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1291 28),(R Z5214 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7170,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3224⟩,⟨⟨(R u79 Z551 79),Z4584,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1495 u94 94),Z5573,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2634 113),(R (R (R Z7691 u34 34) u94 94) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3395⟩,⟨⟨(R u79 Z747 79),Z4825,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),Z6232,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z2850 127),Z3683⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,⟨(R u86 Z1108 86),(R Z5059 u84 84),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2252,(R (R Z6845 u34 34) u98 98),Z2252,Z2252⟩,Z3071⟩,⟨⟨(R u88 Z382 88),(R Z4224 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1307,(R Z5237 u84 84),Z1307,Z1307⟩,⟨(R u49 Z2509 49),(R Z7244 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z634 15),Z4688,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5779,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2681,(R (R Z7733 u34 34) u98 98),Z2681,Z2681⟩,Z3467⟩,⟨⟨(R u15 Z767 15),(R Z4911 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2004 104),(R (R Z6535 u34 34) u98 98),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u104 Z2899 104),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z889 u22 22),(R Z4960 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2083,(R (R Z6567 u34 34) u98 98),Z2083,Z2083⟩,(R u113 Z2955 113)⟩,⟨⟨(R u65 Z221 65),(R Z4066 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5135,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2343,(R (R (R Z6996 u34 34) u98 98) u108 108),Z2343,Z2343⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z440 65),Z4374,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1390 u92 92),(R Z5290 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2538 113),(R Z7345 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z694,(R (R Z4734 u76 76) u84 84),Z694,Z694⟩,⟨Z1798,(R (R Z5915 u34 34) u98 98),Z1798,Z1798⟩,⟨(R u113 Z2738 113),(R (R Z7764 u34 34) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z972 28),(R Z4989 u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u106 Z2169 106),(R Z6753 u94 94),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u106 Z2997 106)⟩,⟨⟨(R u86 Z281 86),(R Z4118 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1267,Z5179,Z1267,Z1267⟩,⟨(R u106 Z2375 106),(R Z7102 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3198⟩,⟨⟨Z491,Z4498,Z491,Z491⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5486,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u49 Z2595 49),(R Z7587 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3351⟩,⟨⟨(R Z723 u94 94),Z4767,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 Z1851 104),Z6120,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u63 Z2808 63),Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),(R Z5034 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2231,Z6816,Z2231,Z2231⟩,(R u63 Z3025 63)⟩,⟨⟨(R u79 Z340 79),Z4178,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1295,(R Z5220 u84 84),Z1295,Z1295⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7183 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R Z3228 u94 94)⟩,⟨⟨(R Z562 u76 76),Z4634,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1503 32),Z5583,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2647,(R (R (R Z7695 u34 34) u94 94) u98 98),Z2647,Z2647⟩,Z3412⟩,⟨⟨(R u79 Z751 79),Z4863,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R (R Z6310 u34 34) u98 98),Z1923,Z1923⟩,(R Z2880 u40 40),Z3697⟩⟩,⟨⟨⟨Z162,Z4028,Z162,Z162⟩,⟨(R u86 Z1121 86),(R Z5065 u84 84),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2262,(R Z6874 u108 108),Z2262,Z2262⟩,(R u28 Z3087 28)⟩,⟨⟨(R u88 Z393 88),(R Z4237 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1324,(R Z5244 u84 84),Z1324,Z1324⟩,⟨(R u49 Z2518 49),(R (R Z7249 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z648 79),Z4696,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5824,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2690,(R (R Z7739 u34 34) u98 98),Z2690,Z2690⟩,Z3493⟩,⟨⟨(R u79 Z793 79),(R Z4919 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2010 104),(R (R Z6540 u34 34) u98 98),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u104 (R u88 Z2904 88) 104),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z4966 u76 76),Z917,Z917⟩,⟨(R Z2104 u42 42),Z6670,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z2965⟩,⟨⟨(R u65 Z232 65),(R Z4074 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5151,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2348,(R (R Z7000 u34 34) u98 98),Z2348,Z2348⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z449 65),Z4422,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5303 u84 84),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u49 Z2543 49),(R (R (R Z7357 u34 34) u98 98) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3296 127)⟩,⟨⟨Z702,(R Z4739 u76 76),Z702,Z702⟩,⟨Z1809,(R Z5988 u94 94),Z1809,Z1809⟩,⟨(R u113 Z2745 113),Z7774,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z979 28),(R Z5000 u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6760,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,(R u106 Z3003 106)⟩,⟨⟨(R u86 Z290 86),Z4134,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1282,Z5187,Z1282,Z1282⟩,⟨(R u106 Z2381 106),(R Z7127 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3203⟩,⟨⟨(R u106 Z503 106),Z4508,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1452,Z5504,Z1452,Z1452⟩,⟨(R u49 Z2610 49),(R (R (R Z7592 u34 34) u98 98) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3357⟩,⟨⟨(R u15 Z732 15),(R Z4779 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R (R Z6132 u34 34) u98 98),Z1871,Z1871⟩,(R u63 Z2824 63),Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3974 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),(R Z5047 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2238 u108 108),(R Z6835 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z346 79),Z4186,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 Z1299 28),(R Z5225 u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2475 u40 40),(R Z7191 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u28 Z581 28),Z4644,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u32 Z1512 32),Z5706,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2667,(R (R Z7723 u94 94) u108 108),Z2667,Z2667⟩,Z3420⟩,⟨⟨(R u15 Z759 15),Z4892,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1944 38),(R (R Z6410 u34 34) u98 98),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R (R Z2884 u24 24) u40 40),Z3706⟩⟩,⟨⟨⟨Z174,Z4036,Z174,Z174⟩,⟨Z1142,(R Z5070 u84 84),Z1142,Z1142⟩,⟨(R Z2266 u42 42),(R (R Z6891 u34 34) u98 98),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3108⟩,⟨⟨Z406,(R Z4242 u84 84),Z406,Z406⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5254 u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u113 Z2526 113),(R (R Z7254 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z659 79),Z4708,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5831,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2697 u84 84),(R (R Z7744 u34 34) u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4924 u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2063 104),(R (R (R Z6550 u34 34) u98 98) u108 108),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u49 Z2917 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,(R Z4975 u76 76),Z941,Z941⟩,⟨(R u106 Z2110 106),(R (R Z6721 u34 34) u98 98),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z2987⟩,⟨⟨(R u65 Z239 65),(R Z4098 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1248,Z5155,Z1248,Z1248⟩,⟨(R u38 Z2356 38),Z7034,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3175⟩,⟨⟨Z459,Z4456,Z459,Z459⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5307 u84 84),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u49 Z2550 49),(R Z7389 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3318⟩,⟨⟨Z710,(R Z4746 u76 76),Z710,Z710⟩,⟨Z1815,(R Z6012 u108 108),Z1815,Z1815⟩,⟨(R Z2775 u22 22),(R Z7845 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,(R Z5016 u76 76),Z986,Z986⟩,⟨Z2191,(R (R Z6769 u34 34) u98 98),Z2191,Z2191⟩,(R u106 Z3007 106)⟩,⟨⟨(R u15 Z309 15),Z4150,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,Z5192,Z1287,Z1287⟩,⟨Z2390,(R (R (R Z7132 u34 34) u98 98) u108 108),Z2390,Z2390⟩,Z3214⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨Z1490,Z5545,Z1490,Z1490⟩,⟨(R u113 Z2623 113),(R (R Z7596 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3375⟩,⟨⟨(R u79 Z743 79),(R Z4783 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,(R (R Z6194 u34 34) u98 98),Z1911,Z1911⟩,(R u127 Z2841 127),Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3982 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,(R Z5054 u76 76),Z1075,Z1075⟩,⟨Z2248,(R (R Z6840 u34 34) u98 98),Z2248,Z2248⟩,(R u127 Z3061 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4204 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 Z1303 28),(R Z5232 u84 84),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u104 Z2494 104),Z7226,(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u127 Z3249 127)⟩,⟨⟨Z618,Z4678,Z618,Z618⟩,⟨(R Z1525 u22 22),Z5764,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2672,(R Z7728 u94 94),Z2672,Z2672⟩,Z3458⟩,⟨⟨(R u15 Z763 15),(R Z4906 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1998 u40 40),(R (R (R Z6495 u34 34) u94 94) u98 98),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u88 Z2892 88),Z3729⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4046,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5103,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2318,(R Z6935 u94 94),Z2318,Z2318⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R u1 Z420 1),Z4318,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u28 Z1343 28),(R Z5269 u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u113 Z2530 113),(R Z7284 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3267 63)⟩,⟨⟨Z679,Z4714,Z679,Z679⟩,⟨Z1782,Z5857,Z1782,Z1782⟩,⟨(R u49 Z2706 49),(R (R Z7756 u34 34) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3521⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4931 u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2074 104),(R (R Z6556 u34 34) u98 98),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u49 Z2930 49),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3771,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z886 u22 22),(R (R Z4936 u76 76) u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6563 u34 34) u98 98),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R u113 Z2947 113)⟩,⟨⟨(R u1 Z201 1),(R (R Z4056 u76 76) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),Z5114,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2330,(R (R Z6992 u34 34) u98 98),Z2330,Z2330⟩,(R u63 Z3128 63)⟩,⟨⟨Z429,Z4362,Z429,Z429⟩,⟨Z1387,(R Z5276 u84 84),Z1387,Z1387⟩,⟨(R u113 Z2535 113),(R Z7321 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z690,Z4726,Z690,Z690⟩,⟨Z1791,Z5864,Z1791,Z1791⟩,⟨(R u113 Z2731 113),(R (R (R Z7761 u34 34) u98 98) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z4981 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2125,(R Z6737 u94 94),Z2125,Z2125⟩,Z2992⟩,⟨⟨(R Z268 u22 22),(R Z4112 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1262,Z5169,Z1262,Z1262⟩,⟨Z2364,Z7052,Z2364,Z2364⟩,Z3195⟩,⟨⟨(R Z483 u42 42),Z4468,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u28 Z1410 28),(R Z5312 u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u113 Z2576 113),Z7486,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3325⟩,⟨⟨(R Z720 u94 94),(R Z4751 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1828,(R (R Z6063 u34 34) u98 98),Z1828,Z1828⟩,(R u86 Z2797 86),Z3618⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R Z1044 u22 22),(R Z5030 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2214,Z6777,Z2214,Z2214⟩,Z3013⟩,⟨⟨(R u79 Z328 79),Z4172,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1292 28),(R Z5216 u84 84),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7177 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u79 Z555 79),Z4586,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1496 u94 94),Z5574,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2635 113),(R (R (R (R Z7692 u34 34) u94 94) u98 98) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3397⟩,⟨⟨(R u79 Z748 79),Z4836,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R (R Z6254 u34 34) u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z2852 127),Z3684⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5060 u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2259,(R (R Z6846 u34 34) u98 98),Z2259,Z2259⟩,Z3083⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4230 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1308,(R Z5239 u84 84),Z1308,Z1308⟩,⟨(R u49 Z2510 49),(R Z7245 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z645 79),Z4692,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R u28 Z1619 28) 32),Z5782,(R u32 (R u28 Z1619 28) 32),(R u32 (R u28 Z1619 28) 32)⟩,⟨Z2684,(R (R Z7735 u34 34) u98 98),Z2684,Z2684⟩,Z3488⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4915 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 Z2006 104),(R (R Z6536 u34 34) u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u88 Z2900 88),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z907 86),(R Z4962 u76 76),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z2096,(R (R Z6568 u34 34) u98 98),Z2096,Z2096⟩,(R u113 Z2956 113)⟩,⟨⟨(R u65 Z225 65),(R Z4068 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5136,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2344,(R (R Z6997 u34 34) u98 98),Z2344,Z2344⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z441 65),Z4400,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1392 u92 92),(R Z5299 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2539 113),(R Z7350 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z695,(R Z4736 u76 76),Z695,Z695⟩,⟨Z1799,Z5956,Z1799,Z1799⟩,⟨(R u113 Z2739 113),(R (R Z7766 u34 34) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z4990 u76 76),Z973,Z973⟩,⟨(R u106 Z2172 106),(R (R Z6754 u34 34) u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z2998⟩,⟨⟨Z284,(R Z4120 u76 76),Z284,Z284⟩,⟨Z1268,Z5183,Z1268,Z1268⟩,⟨Z2377,(R (R (R Z7118 u34 34) u94 94) u98 98),Z2377,Z2377⟩,Z3199⟩,⟨⟨(R u106 Z492 106),Z4500,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u28 Z1414 28),Z5487,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2597 49),(R (R Z7588 u34 34) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3352⟩,⟨⟨(R u15 Z726 15),(R Z4770 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1854,(R Z6128 u94 94),Z1854,Z1854⟩,(R u63 Z2811 63),Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),(R Z5043 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2235,(R (R (R Z6829 u34 34) u94 94) u98 98),Z2235,Z2235⟩,(R u63 Z3036 63)⟩,⟨⟨(R u79 Z341 79),Z4180,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1296,(R Z5221 u84 84),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7184,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z3229 u94 94)⟩,⟨⟨Z569,Z4636,Z569,Z569⟩,⟨(R u32 Z1504 32),Z5643,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2664,(R Z7697 u94 94),Z2664,Z2664⟩,Z3413⟩,⟨⟨(R u79 Z753 79),Z4877,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1932 38),(R (R Z6311 u34 34) u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R Z2881 u24 24),Z3699⟩⟩,⟨⟨⟨Z163,Z4030,Z163,Z163⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5067 u84 84),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2263 u42 42),(R Z6875 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4238 u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1334,(R Z5245 u84 84),Z1334,Z1334⟩,⟨(R u49 Z2522 49),(R (R Z7251 u34 34) u98 98),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z656 79),Z4700,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5826,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2694,(R (R Z7740 u34 34) u98 98),Z2694,Z2694⟩,Z3495⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4920 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2029,(R (R Z6546 u34 34) u98 98),Z2029,Z2029⟩,(R u104 (R u88 Z2905 88) 104),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R Z4967 u76 76),Z922,Z922⟩,⟨(R Z2105 u42 42),(R Z6683 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z2972⟩,⟨⟨(R u65 Z233 65),(R Z4076 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,Z5152,Z1235,Z1235⟩,⟨(R u38 Z2350 38),Z7001,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z450 65),Z4432,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5304 u84 84),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u49 Z2545 49),(R (R Z7359 u34 34) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z704,(R Z4741 u76 76),Z704,Z704⟩,⟨Z1812,(R (R Z5990 u34 34) u98 98),Z1812,Z1812⟩,⟨Z2750,(R Z7787 u108 108),Z2750,Z2750⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R Z5001 u76 76),Z980,Z980⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6761,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3004⟩,⟨⟨(R Z295 u102 102),Z4138,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1283,Z5189,Z1283,Z1283⟩,⟨Z2384,(R (R Z7128 u34 34) u98 98),Z2384,Z2384⟩,Z3208⟩,⟨⟨(R u106 Z504 106),Z4510,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1464,Z5519,Z1464,Z1464⟩,⟨Z2619,(R (R Z7593 u34 34) u98 98),Z2619,Z2619⟩,Z3359⟩,⟨⟨(R u15 Z735 15),(R Z4780 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1873 38),Z6163,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u63 Z2826 63),Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1059 86),(R Z5051 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2240 u108 108),(R Z6836 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3051 127)⟩,⟨⟨Z353,Z4188,Z353,Z353⟩,⟨(R u28 Z1300 28),(R Z5227 u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2477,(R Z7216 u94 94),Z2477,Z2477⟩,(R u63 Z3244 63)⟩,⟨⟨Z583,Z4646,Z583,Z583⟩,⟨(R u32 Z1513 32),Z5707,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2668,(R (R Z7724 u94 94) u108 108),Z2668,Z2668⟩,Z3434⟩,⟨⟨(R u15 Z760 15),Z4895,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R (R Z6411 u34 34) u98 98),Z1977,Z1977⟩,(R (R Z2885 u24 24) u40 40),Z3719⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4038,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5071 u84 84),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2295,(R (R Z6907 u34 34) u98 98),Z2295,Z2295⟩,(R Z3118 u108 108)⟩,⟨⟨(R u1 Z408 1),(R Z4244 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1339 u94 94),(R Z5255 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z7255 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3264⟩,⟨⟨(R u79 Z660 79),Z4710,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5833,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2698 u84 84),(R (R Z7745 u34 34) u98 98),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4925 u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2064 104),(R (R (R Z6551 u34 34) u98 98) u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u49 Z2920 49),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R Z4976 u76 76),Z960,Z960⟩,⟨(R u106 Z2112 106),Z6727,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R Z2988 u42 42)⟩,⟨⟨Z244,(R Z4100 u76 76),Z244,Z244⟩,⟨Z1256,Z5156,Z1256,Z1256⟩,⟨(R u38 Z2357 38),Z7040,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3177⟩,⟨⟨Z460,Z4458,Z460,Z460⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5308 u84 84),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u113 Z2568 113),Z7392,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3319⟩,⟨⟨Z712,(R Z4747 u76 76),Z712,Z712⟩,⟨Z1817,Z6019,Z1817,Z1817⟩,⟨Z2781,Z7850,Z2781,Z2781⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z990 28),(R Z5017 u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2193,Z6771,Z2193,Z2193⟩,(R u106 Z3008 106)⟩,⟨⟨(R u15 Z315 15),Z4152,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1288,(R Z5208 u84 84),Z1288,Z1288⟩,⟨(R u106 Z2393 106),(R (R Z7134 u34 34) u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3215⟩,⟨⟨(R u15 Z518 15),Z4574,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z5547,Z1491,Z1491⟩,⟨(R u113 Z2624 113),Z7630,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3378⟩,⟨⟨(R u79 Z744 79),Z4816,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,(R (R Z6195 u34 34) u98 98),Z1912,Z1912⟩,(R u127 Z2846 127),Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3984 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5055 u76 76),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2249,(R (R Z6842 u34 34) u98 98),Z2249,Z2249⟩,(R u127 Z3062 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4206 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 Z1304 28),(R Z5233 u84 84),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u104 Z2495 104),(R (R (R Z7238 u34 34) u94 94) u98 98),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z621 15),Z4680,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5774,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2673,(R Z7729 u94 94),Z2673,Z2673⟩,Z3460⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4907 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1999 u40 40),(R (R (R Z6496 u34 34) u94 94) u98 98),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u104 (R u88 Z2895 88) 104),Z3730⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4048,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),Z5105,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2319,(R Z6960 u94 94),Z2319,Z2319⟩,(R (R Z3122 u92 92) u108 108)⟩,⟨⟨(R u1 Z421 1),Z4332,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u28 Z1349 28),(R Z5271 u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u113 Z2531 113),Z7287,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z682,Z4716,Z682,Z682⟩,⟨Z1786,Z5858,Z1786,Z1786⟩,⟨(R u49 Z2707 49),(R (R Z7757 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3522⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4932 u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2075 104),(R (R Z6558 u34 34) u98 98),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u49 Z2932 49),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R Z4953 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6564 u34 34) u98 98),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u113 Z2952 113)⟩,⟨⟨(R u1 Z211 1),(R Z4062 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1165 88),Z5125,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2339,(R (R Z6993 u34 34) u98 98),Z2339,Z2339⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z434 65),Z4364,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1388 u92 92),(R Z5288 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2536 113),(R (R Z7322 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z691,Z4732,Z691,Z691⟩,⟨Z1796,Z5865,Z1796,Z1796⟩,⟨(R u113 Z2732 113),(R (R (R Z7762 u34 34) u98 98) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z4987 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2135,(R (R Z6738 u34 34) u98 98),Z2135,Z2135⟩,(R u106 Z2994 106)⟩,⟨⟨Z275,(R Z4114 u76 76),Z275,Z275⟩,⟨Z1264,Z5171,Z1264,Z1264⟩,⟨(R u38 Z2368 38),(R Z7096 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3196⟩,⟨⟨(R Z484 u42 42),Z4474,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5431,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R Z2593 u98 98),(R (R (R Z7578 u34 34) u94 94) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3327⟩,⟨⟨(R Z721 u94 94),Z4754,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1838,(R (R Z6064 u34 34) u98 98),Z1838,Z1838⟩,(R Z2800 u102 102),Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),(R Z5031 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2229,Z6791,Z2229,Z2229⟩,Z3018⟩,⟨⟨(R u79 Z331 79),Z4174,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1293,(R Z5218 u84 84),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7178 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z556 79),Z4588,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1497 u94 94),Z5577,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2636 113),(R (R (R Z7693 u34 34) u94 94) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3399⟩,⟨⟨(R u79 Z749 79),Z4848,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),(R (R Z6255 u34 34) u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2855,Z3686⟩⟩,⟨⟨⟨Z160,Z4018,Z160,Z160⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5061 u84 84),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2260,(R (R Z6847 u34 34) u98 98),Z2260,Z2260⟩,Z3085⟩,⟨⟨(R u88 Z391 88),(R Z4232 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1322,(R Z5242 u84 84),Z1322,Z1322⟩,⟨(R u49 Z2511 49),(R Z7247 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z646 79),Z4693,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5784,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨Z2685,(R (R (R Z7736 u34 34) u98 98) u108 108),Z2685,Z2685⟩,Z3489⟩,⟨⟨(R u79 Z786 79),(R Z4917 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2007 104),(R (R Z6538 u34 34) u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u104 (R u88 Z2901 88) 104),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z908 86),(R Z4964 u76 76),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2099,Z6622,Z2099,Z2099⟩,(R u113 Z2958 113)⟩,⟨⟨(R u65 Z226 65),(R Z4070 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),Z5137,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2345,(R (R Z6998 u34 34) u98 98),Z2345,Z2345⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z446 65),Z4408,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z5300 u84 84),Z1393,Z1393⟩,⟨(R u113 Z2540 113),(R Z7351 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z696,(R Z4737 u76 76),Z696,Z696⟩,⟨Z1800,Z5960,Z1800,Z1800⟩,⟨(R u113 Z2743 113),(R (R Z7767 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,(R Z4992 u76 76),Z974,Z974⟩,⟨(R u106 Z2181 106),Z6756,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u106 Z3001 106)⟩,⟨⟨(R u86 Z285 86),(R Z4122 u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1273,Z5184,Z1273,Z1273⟩,⟨Z2378,(R Z7120 u94 94),Z2378,Z2378⟩,Z3200⟩,⟨⟨(R u106 Z495 106),Z4502,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u28 Z1418 28),Z5495,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u49 Z2598 49),(R (R Z7589 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3353⟩,⟨⟨(R u15 Z728 15),(R Z4771 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1863 104),(R (R Z6130 u34 34) u98 98),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u63 Z2814 63),Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),(R Z5044 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2236 u108 108),(R Z6831 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 Z343 79),Z4182,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1297,(R Z5222 u84 84),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7185,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u28 Z579 28),Z4638,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1507,Z5650,Z1507,Z1507⟩,⟨Z2665,(R Z7706 u94 94),Z2665,Z2665⟩,Z3417⟩,⟨⟨(R u79 Z757 79),Z4879,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1933 38),(R (R Z6312 u34 34) u98 98),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R (R Z2882 u24 24) u40 40),Z3703⟩⟩,⟨⟨⟨Z164,Z4032,Z164,Z164⟩,⟨Z1129,(R Z5068 u84 84),Z1129,Z1129⟩,⟨(R Z2264 u42 42),Z6878,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3092⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4239 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z5246 u84 84),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R u49 Z2524 49),(R (R (R Z7252 u34 34) u98 98) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z657 79),Z4704,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5828,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2695 u84 84),(R (R Z7742 u34 34) u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3496⟩,⟨⟨Z811,(R (R Z4922 u76 76) u84 84),Z811,Z811⟩,⟨(R u104 Z2061 104),(R (R Z6547 u34 34) u98 98),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z2912,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R Z4969 u76 76),Z934,Z934⟩,⟨(R Z2107 u42 42),(R Z6688 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z2978⟩,⟨⟨(R u65 Z237 65),(R Z4084 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,Z5153,Z1236,Z1236⟩,⟨Z2351,Z7010,Z2351,Z2351⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z452 65),Z4448,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5305 u84 84),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u49 Z2546 49),(R (R Z7360 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R Z3316 u96 96)⟩,⟨⟨Z706,(R Z4743 u76 76),Z706,Z706⟩,⟨Z1813,(R (R Z5991 u34 34) u98 98),Z1813,Z1813⟩,⟨Z2753,Z7806,Z2753,Z2753⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z984 28),(R Z5013 u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6762,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,(R u106 Z3005 106)⟩,⟨⟨Z300,Z4140,Z300,Z300⟩,⟨Z1285,Z5190,Z1285,Z1285⟩,⟨(R u106 Z2386 106),(R (R Z7129 u34 34) u98 98),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3209⟩,⟨⟨(R u106 Z505 106),Z4560,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1465,Z5528,Z1465,Z1465⟩,⟨(R u113 Z2621 113),(R (R Z7594 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3372⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4781 u84 84),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1885,Z6168,Z1885,Z1885⟩,(R u127 Z2834 127),Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R Z5052 u76 76),Z1063,Z1063⟩,⟨Z2241,(R Z6837 u94 94),Z2241,Z2241⟩,(R u127 Z3056 127)⟩,⟨⟨Z354,(R Z4198 u84 84),Z354,Z354⟩,⟨(R u28 Z1301 28),(R Z5230 u84 84),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R Z2478 u40 40),(R (R Z7217 u34 34) u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u28 Z585 28),Z4648,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R u32 Z1516 32),Z5762,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2670,(R (R Z7725 u94 94) u108 108),Z2670,Z2670⟩,Z3452⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4899,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1989,(R (R Z6412 u34 34) u98 98),Z1989,Z1989⟩,Z2886,Z3725⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4040,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z5072 u84 84),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2300,(R Z6921 u94 94),Z2300,Z2300⟩,(R Z3119 u92 92)⟩,⟨⟨(R u1 Z414 1),(R Z4246 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5256 u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u113 Z2528 113),(R (R Z7256 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z669,Z4712,Z669,Z669⟩,⟨Z1765,Z5853,Z1765,Z1765⟩,⟨(R Z2699 u84 84),(R (R Z7746 u34 34) u98 98),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4927 u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2065 104),(R (R (R Z6552 u34 34) u98 98) u108 108),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u49 Z2921 49),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R Z4977 u76 76),Z961,Z961⟩,⟨(R u106 Z2113 106),Z6728,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R Z2989 u42 42)⟩,⟨⟨Z247,(R Z4104 u76 76),Z247,Z247⟩,⟨Z1257,Z5166,Z1257,Z1257⟩,⟨Z2358,(R Z7042 u94 94),Z2358,Z2358⟩,Z3184⟩,⟨⟨Z471,Z4460,Z471,Z471⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5309 u84 84),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u113 Z2569 113),Z7395,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3320⟩,⟨⟨Z715,(R Z4748 u76 76),Z715,Z715⟩,⟨Z1818,Z6023,Z1818,Z1818⟩,⟨(R u86 Z2783 86),Z7852,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5018 u76 76),Z1023,Z1023⟩,⟨Z2197,(R Z6774 u108 108),Z2197,Z2197⟩,Z3009⟩,⟨⟨(R u15 Z317 15),Z4158,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u28 Z1289 28),(R Z5209 u84 84),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2398 u102 102),(R (R Z7135 u34 34) u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3217⟩,⟨⟨(R u15 Z519 15),Z4576,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1493,Z5548,Z1493,Z1493⟩,⟨(R u113 Z2632 113),(R (R (R Z7688 u34 34) u94 94) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3380⟩,⟨⟨(R u79 Z745 79),Z4822,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1913,(R (R Z6196 u34 34) u98 98),Z1913,Z1913⟩,(R u127 Z2847 127),Z3680⟩⟩,⟨⟨⟨Z139,Z3992,Z139,Z139⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5056 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2250,(R (R (R Z6843 u34 34) u98 98) u108 108),Z2250,Z2250⟩,(R u127 Z3063 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4216 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1305,(R Z5234 u84 84),Z1305,Z1305⟩,⟨(R u104 Z2500 104),(R Z7240 u94 94),(R u104 Z2500 104),(R u104 Z2500 104)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z622 15),Z4684,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5775,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2678,(R Z7730 u94 94),Z2678,Z2678⟩,Z3464⟩,⟨⟨(R u15 Z765 15),(R Z4908 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2001 u40 40),(R Z6532 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u104 Z2897 104),Z3732⟩⟩,⟨⟨⟨Z194,(R Z4050 u76 76),Z194,Z194⟩,⟨(R u88 Z1158 88),Z5109,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2326,(R (R Z6961 u34 34) u98 98),Z2326,Z2326⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨(R u1 Z423 1),Z4340,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u28 Z1350 28),(R Z5273 u84 84),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u113 Z2532 113),Z7289,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z685,Z4718,Z685,Z685⟩,⟨Z1787,Z5859,Z1787,Z1787⟩,⟨(R u49 Z2718 49),(R (R Z7758 u34 34) u98 98),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4933 u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2076 104),(R (R Z6559 u34 34) u98 98),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u113 Z2940 113),Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24774 ok24774)
