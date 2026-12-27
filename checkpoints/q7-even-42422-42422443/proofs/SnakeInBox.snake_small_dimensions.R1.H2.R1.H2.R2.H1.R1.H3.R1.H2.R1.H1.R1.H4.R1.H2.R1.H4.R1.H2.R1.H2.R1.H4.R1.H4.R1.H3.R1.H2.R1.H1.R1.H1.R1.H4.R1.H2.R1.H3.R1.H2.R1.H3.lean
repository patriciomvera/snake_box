import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s38020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 7748479264659274694668) (lf 57349)) (node (lf 1384489) (lf 116561319460940) (lf 8560136028093227171896) (lf 1384489)) (node (lf 129207314768011) (lf 9298239969427482083368) (lf 129207314768011) (lf 129207314768011)) (node (lf 106994141370981130044981282) (lf 860280998322323492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3408207) (lf 7453313349478921994260) (lf 2885787659)) (node (lf 1466419) (lf 1008898681950502928) (lf 1044938475428446268) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 8855337977568157040698) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789159081) (lf 105014769909802) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14295408773) (lf 3375485) (lf 801730899531415588) (lf 14295408773)) (node (lf 16711622839) (lf 1080983764853276688) (lf 16711622839) (lf 16711622839)) (node (lf 990909030104334484) (lf 1117010363385823308) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1126035163082014898) (lf 1004423675799896124) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 8117414157133615890572) (lf 107213658619944) (lf 8560172046994641551398) (lf 8117414157133615890572)) (node (lf 97926681115943859833552900) (lf 9298167905236374257692) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68725718605909) (lf 860288693293219852) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599005) (lf 1044957723055947856) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1204359) (lf 3211559) (lf 891789697939456012) (lf 1204359)) (node (lf 12416524453) (lf 1080977171206242382) (lf 7748542339243313807416) (lf 12416524453)) (node (lf 12249052440094493458500) (lf 8855337970971087274030) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1876069) (lf 1004413778584485924) (lf 1876069) (lf 1876069))) (node (node (lf 9887797105876965343236) (lf 3408215) (lf 7748515297854340235284) (lf 9887797105876965343236)) (node (lf 4094058517) (lf 900819985864507408) (lf 945863679793578052) (lf 4094058517)) (node (lf 50033618214931) (lf 954873077803089992) (lf 50033618214931) (lf 50033618214931)) (node (lf 1925291) (lf 990896933328093234) (lf 1925291) (lf 1925291))) (node (node (lf 1515671) (lf 95668450738192) (lf 8117414159328276348964) (lf 1515671)) (node (lf 138001260109995) (lf 9150341751067296202780) (lf 138001260109995) (lf 138001260109995)) (node (lf 1108007568553951430) (lf 9150539936938691559502) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 1004418178778546244) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269903) (lf 107214061273134) (lf 7748461266753439596586) (lf 1269903)) (node (lf 118211393167559) (lf 819747496258879528) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890978005) (lf 945832893937762316) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 127550328922200) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1155205) (lf 3391803) (lf 76973599293452) (lf 1155205)) (node (lf 12684976293) (lf 1117010368419266646) (lf 1044936276405190712) (lf 12684976293)) (node (lf 131405666967695) (lf 8855392014166615818286) (lf 131405666967695) (lf 131405666967695)) (node (lf 6912794663) (lf 90167738884132) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706439) (lf 3408225) (lf 945837291514511380) (lf 13892706439)) (node (lf 11363716799950966112276) (lf 963880277192015888) (lf 945864779305205830) (lf 11363716799950966112276)) (node (lf 8929206034056162730178) (lf 9150539933640156676168) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7449927759) (lf 909828286174543928) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627467) (lf 119859854393360) (lf 7674755351953225105444) (lf 12550627467)) (node (lf 1024061) (lf 8855274910680699322396) (lf 1024061) (lf 1024061)) (node (lf 12691792317210438565960) (lf 8855401042256591503444) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 113643749955257345633878072) (lf 1004418178912763974) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 15100813469) (lf 900827140072210486) (lf 7305739413381651562546) (lf 15100813469)) (node (lf 57729259987013) (lf 9298059825442386935848) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826911) (lf 860278798225293332) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 6125057699778824273932) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1237127) (lf 3342661) (lf 8560036929110215540756) (lf 1237127)) (node (lf 131403384938639) (lf 783712100156669968) (lf 7748542341442337062972) (lf 131403384938639)) (node (lf 44535523123217) (lf 7822320307239519846454) (lf 44535523123217) (lf 44535523123217)) (node (lf 108807751488355205487820872) (lf 1004423674323501094) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 12013723795) (lf 3342697) (lf 7748380198661611896868) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 981897974504865808) (lf 1044949469739286608) (lf 7010591510958326464662)) (node (lf 51133264076869) (lf 954876376337989708) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194345) (lf 882810542942093372) (lf 16175194345) (lf 16175194345))) (node (node (lf 121506572230805) (lf 927831143905607708) (lf 8560280132286187012132) (lf 121506572230805)) (node (lf 565315) (lf 1116978477548535836) (lf 565315) (lf 565315)) (node (lf 121510733373595) (lf 9298239994716249522262) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 1004423676739420234) (lf 16980599003) (lf 16980599003))) (node (node (lf 30239724216359) (lf 927851487487967304) (lf 8117459203021131530290) (lf 30239724216359)) (node (lf 14027399365) (lf 8265096200508301541416) (lf 14027399365) (lf 14027399365)) (node (lf 106390194929471083827036192) (lf 945860935041040404) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1157563659344281824) (lf 8117369110137863028748) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 548869) (lf 3522845) (lf 846753703544717324) (lf 548869)) (node (lf 3825541159) (lf 119859854393420) (lf 7674728341350577111096) (lf 3825541159)) (node (lf 1053962173196812426) (lf 8264961095818015064110) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1876163) (lf 860288694903832612) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3539279) (lf 8560117993903508357140) (lf 10403029131)) (node (lf 133602945163411) (lf 819750793317302288) (lf 8560181070686570725444) (lf 133602945163411)) (node (lf 132506252353743) (lf 1008908577555447866) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855486620552901755048) (lf 1004406082942500914) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5838921751) (lf 3506557) (lf 6936804524210208047140) (lf 5838921751)) (node (lf 33539064487979) (lf 1117024657037197328) (lf 33539064487979) (lf 33539064487979)) (node (lf 120960574849172) (lf 1117012562409111628) (lf 120960574849172) (lf 120960574849172)) (node (lf 8389566565) (lf 105015977869372) (lf 8389566565) (lf 8389566565))) (node (node (lf 778273) (lf 981877088682983464) (lf 936839987864404006) (lf 778273)) (node (lf 1026930679425286276) (lf 6715398561528040243240) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68725718605853) (lf 846753702135431180) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 115455096979538) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335435) (lf 3244331) (lf 7748542315054057996300) (lf 1335435)) (node (lf 1044936279962468516) (lf 981901280086278228) (lf 7748569360841078079544) (lf 1044936279962468516)) (node (lf 61028331806791) (lf 954858784151928878) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852564549) (lf 945846088077295652) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537246859) (lf 3178841) (lf 882786898610257940) (lf 10537246859)) (node (lf 7852154901) (lf 1080963973643681808) (lf 1044942872669519940) (lf 7852154901)) (node (lf 102158438020455122562727954) (lf 1080973869248512072) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846250155) (lf 105015306780722) (lf 16846250155) (lf 16846250155))) (node (node (lf 101165808402580) (lf 102265520603152) (lf 7453367401470543560740) (lf 101165808402580)) (node (lf 9224227824150620029098) (lf 783712102170083356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798001593970114710) (lf 9150548944137946316878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 1004423676336767044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1564823) (lf 954870335063883822) (lf 846770194340085802) (lf 1564823)) (node (lf 118210990497927) (lf 7379535391378320605224) (lf 118210990497927) (lf 118210990497927)) (node (lf 121510733455517) (lf 990896930777956364) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056439) (lf 14966227032) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 6567779561946705330196) (lf 10000375941)) (node (lf 1548459) (lf 1080983768276009050) (lf 7748515319844572790844) (lf 1548459)) (node (lf 8781650092566125297862) (lf 8855401021365870575662) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15638257831) (lf 1004400584578973734) (lf 15638257831) (lf 15638257831))) (node (node (lf 2214731789) (lf 3514795) (lf 1044916484390453268) (lf 2214731789)) (node (lf 65424633258023) (lf 1117002666804314128) (lf 1044943972986585158) (lf 65424633258023)) (node (lf 8929206034056095482002) (lf 8855401035659521736776) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194319) (lf 105015709204536) (lf 16175194319) (lf 16175194319))) (node (node (lf 1286173) (lf 131954482479120) (lf 909817292467552292) (lf 1286173)) (node (lf 16980091067) (lf 7896107269240841109532) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 8855446078252865290324) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186360) (lf 1004423676470984774) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 352291) (lf 1008913531129298998) (lf 828760193877082162) (lf 352291)) (node (lf 48933703852101) (lf 981877083783921704) (lf 48933703852101) (lf 48933703852101)) (node (lf 778319) (lf 860285395295158292) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 7305649320498383061004) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 6789203541226405904404) (lf 13355835527)) (node (lf 1071961176664227982) (lf 1080949679992307728) (lf 909830486607085628) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 981884780365316150) (lf 53331750395977) (lf 53331750395977)) (node (lf 108807751488355205487591464) (lf 91267250511910) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14161436819) (lf 3482023) (lf 747687705881919524) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1135020364117164048) (lf 990907372917162066) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 1080977167783411788) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952529) (lf 909832140706365500) (lf 17248952529) (lf 17248952529))) (node (node (lf 121506840682645) (lf 981874339434151964) (lf 8560090982201348735014) (lf 121506840682645)) (node (lf 1614019) (lf 9150512887853136592924) (lf 1614019) (lf 1614019)) (node (lf 138003407790235) (lf 9298276025712291807322) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 111063493148746) (lf 16846250203) (lf 16846250203))) (node (node (lf 96218610196615) (lf 963880284506996808) (lf 936846586813218866) (lf 96218610196615)) (node (lf 1663051) (lf 8043744278822639026216) (lf 1663051) (lf 1663051)) (node (lf 1013431976714698912) (lf 81370236518420) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260675) (lf 7305739392490930634764) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 7748515293456293724172) (lf 155659)) (node (lf 7046766629) (lf 131954482479180) (lf 8560172056890246201400) (lf 7046766629)) (node (lf 44535388921869) (lf 8264979110216524578862) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892547) (lf 1004406082002976804) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3260753) (lf 7453331363877431509012) (lf 13624270987)) (node (lf 1089971177395601554) (lf 927837185984806928) (lf 909834882774548548) (lf 1089971177395601554)) (node (lf 131955422773448) (lf 9150539925943575281722) (lf 131955422773448) (lf 131955422773448)) (node (lf 1925227) (lf 891817741525762098) (lf 1925227) (lf 1925227))) (node (node (lf 1761431) (lf 3408255) (lf 828752497295687716) (lf 1761431)) (node (lf 11585104750433446281258) (lf 6715371533333206204444) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 48934106587159) (lf 1135030259721961548) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 1004411581708681284) (lf 8121147447) (lf 8121147447))) (node (node (lf 778263) (lf 1116985077504344104) (lf 1044926379995103270) (lf 778263)) (node (lf 47834058006599) (lf 7600842277067709333544) (lf 47834058006599) (lf 47834058006599)) (node (lf 68725987057741) (lf 1004410478438940684) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056887) (lf 1044950569250971730) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7158066364012550996100) (lf 3326257) (lf 7748569336651822268428) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 1117009268907638868) (lf 936849885348102200) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 1116988373153185838) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638241477) (lf 122606553071652) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154255887) (lf 3359067) (lf 891794097865015316) (lf 3154255887)) (node (lf 3825508373) (lf 954865381221548048) (lf 7674755370644922777670) (lf 3825508373)) (node (lf 118211795902611) (lf 8043708267617806041160) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980517093) (lf 1004406083345154104) (lf 16980517093) (lf 16980517093))) (node (node (lf 6107144219) (lf 13086851088) (lf 8560172045895129923620) (lf 6107144219)) (node (lf 1548349) (lf 8855220867485170778140) (lf 1548349) (lf 1548349)) (node (lf 53332287348809) (lf 9150566958536455831630) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528305946681) (lf 107764958265412) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8191210140627507527822) (lf 1008901984982138926) (lf 909820589123387434) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 8855274917277769089064) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139103322218653) (lf 1044912086343999500) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 122610311397468) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 7305649324896429572116) (lf 13221798021)) (node (lf 1351821) (lf 1080987066810892384) (lf 882808888842813500) (lf 1351821)) (node (lf 8781650092016033906830) (lf 8855419035764380090414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781927) (lf 1004406082137194534) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 3228003) (lf 6272640672762163413028) (lf 3422724115)) (node (lf 11437512781245968597014) (lf 117653516156944) (lf 945866978328461386) (lf 11437512781245968597014)) (node (lf 64327403610195) (lf 8855419050058031251528) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040911055) (lf 990893079467360312) (lf 16040911055) (lf 16040911055))) (node (node (lf 85835946946058649289785356) (lf 138551552344080) (lf 936838890231824420) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 9150485866255372320796) (lf 1564859) (lf 1564859)) (node (lf 50033349713947) (lf 9298276022413756923988) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754200363192) (lf 122608835002438) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1400995) (lf 954870335869190202) (lf 8117414167024857743410) (lf 1400995)) (node (lf 12101532535098593321030) (lf 1134999473396219944) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1827023) (lf 1004406080929234964) (lf 1827023) (lf 1827023)) (node (lf 1056881) (lf 738667310608580620) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1384583) (lf 3162443) (lf 7674647256766074994708) (lf 1384583)) (node (lf 385041) (lf 819747494782369808) (lf 936852084371357756) (lf 385041)) (node (lf 53331750395921) (lf 1135007169977614390) (lf 53331750395921) (lf 53331750395921)) (node (lf 132506789404841) (lf 882810541734133802) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46731190509587) (lf 3375481) (lf 765702102512386084) (lf 46731190509587)) (node (lf 8120639543) (lf 1117009263874179088) (lf 1044950570056351826) (lf 8120639543)) (node (lf 64327672045589) (lf 981901273039798348) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679219) (lf 936852082962071612) (lf 7852679219) (lf 7852679219))) (node (node (lf 121506572181645) (lf 1080971123422527516) (lf 828753596807315494) (lf 121506572181645)) (node (lf 1613893) (lf 9150539909450900865052) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029609626) (lf 860268902083624972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1004418179583852624) (lf 2072701) (lf 2072701))) (node (node (lf 100617059360903) (lf 1008916280780783688) (lf 97864320221234) (lf 100617059360903)) (node (lf 58829979639883) (lf 9298122875837170237480) (lf 58829979639883) (lf 58829979639883)) (node (lf 843877) (lf 1044940126843371540) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 828739303156154380) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 882782500563746828) (lf 1204357)) (node (lf 128104447402149) (lf 963883583041880142) (lf 891813887195267128) (lf 128104447402149)) (node (lf 51132727140421) (lf 7822320302841473335342) (lf 51132727140421) (lf 51132727140421)) (node (lf 1925283) (lf 891817740586237988) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3227987) (lf 8117414150532183326740) (lf 7453250302387237781643)) (node (lf 3825623077) (lf 1008901980485435408) (lf 936856480538820676) (lf 3825623077)) (node (lf 1728595) (lf 9298140900131284402234) (lf 1728595) (lf 1728595)) (node (lf 7181262891) (lf 936853737799548978) (lf 7181262891) (lf 7181262891))) (node (node (lf 14429642887) (lf 89620666875920) (lf 7231970443788607258660) (lf 14429642887)) (node (lf 103916399648923) (lf 7895963154052764991516) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511432038939215151126) (lf 7896161339924160348238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 936856487451033668) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319055) (lf 878304193596047406) (lf 801734198066298922) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 8855220874082240544808) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 51132995575837) (lf 1004413776973873164) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007727) (lf 122609640308818) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 945832893468000268) (lf 4630618117)) (node (lf 12550758539) (lf 1008923975214694486) (lf 990893079266000952) (lf 12550758539)) (node (lf 131405666967755) (lf 8265069182209072152622) (lf 131405666967755) (lf 131405666967755)) (node (lf 15369543845) (lf 1044940127917113380) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301985295) (lf 3539291) (lf 936830092259754004) (lf 5301985295)) (node (lf 7852236837) (lf 1135009369000722448) (lf 936857580050448454) (lf 7852236837)) (node (lf 133605361377491) (lf 7896161336625625464904) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554573144292) (lf 891817741928415288) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 12550643867) (lf 116561319460880) (lf 891802892078989348) (lf 12550643867)) (node (lf 4094124061) (lf 9150404801462079504412) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769429) (lf 9150666037728258162766) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943288) (lf 1004413780866187334) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270353) (lf 1116988376039227438) (lf 1044928579018358826) (lf 270353)) (node (lf 8486466157489704943750) (lf 7896107275837910876200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298167940976811344028) (lf 122604942688268) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1958079) (lf 6789068428839538032652) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 738671710534139924) (lf 2617434119)) (node (lf 3154468903) (lf 1117024659922944112) (lf 891816086218522684) (lf 3154468903)) (node (lf 62127843434573) (lf 9150666020136072118318) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528037642313) (lf 1004413778718703654) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 3178857) (lf 7231871364596804927524) (lf 10134659219)) (node (lf 101717107859607) (lf 136347495530512) (lf 111058459754570) (lf 101717107859607)) (node (lf 51132995624981) (lf 9298167929425630068808) (lf 51132995624981) (lf 51132995624981)) (node (lf 1974385) (lf 1044957721445335096) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663780156267462668) (lf 900809546141335580) (lf 945846089486581796) (lf 85837127663780156267462668)) (node (lf 466977) (lf 963856087936237596) (lf 466977) (lf 466977)) (node (lf 121510733439179) (lf 8855446079352376918102) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 1004418179181199434) (lf 8255332443) (lf 8255332443))) (node (node (lf 11342749829) (lf 1116999922454822970) (lf 882803389405626418) (lf 11342749829)) (node (lf 128107132035271) (lf 8265069178910537269288) (lf 128107132035271) (lf 128107132035271)) (node (lf 53332555800609) (lf 891794096455729172) (lf 53332555800609) (lf 53332555800609)) (node (lf 17249050849) (lf 8560036924712169029644) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13490266245) (lf 3342667) (lf 801722105317441556) (lf 13490266245)) (node (lf 925737) (lf 927833887449874448) (lf 1044938474623008828) (lf 925737)) (node (lf 62127843385361) (lf 9298276005921082507318) (lf 62127843385361) (lf 62127843385361)) (node (lf 136904835899593) (lf 93464864423978) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295408787) (lf 3506553) (lf 7231925407792333471780) (lf 14295408787)) (node (lf 991289) (lf 1080981565829988368) (lf 991289) (lf 991289)) (node (lf 121510330785941) (lf 1135023662652096588) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880243) (lf 105015977639996) (lf 16577880243) (lf 16577880243))) (node (node (lf 8117288054694580748428) (lf 1135014318951071772) (lf 8560136018197622521894) (lf 8117288054694580748428)) (node (lf 97926681115943860034904130) (lf 8265123215508996046876) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 53332555817037) (lf 738667311078342668) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658288700) (lf 990906273606893648) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8486322024707362447522) (lf 1135017068199903304) (lf 7305757431078695960632) (lf 8486322024707362447522)) (node (lf 99740291233316286277107722) (lf 8855446054063609479208) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 942183) (lf 81371645861908) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 7231970430594467725324) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 846753701665669132) (lf 90117)) (node (lf 2751782949) (lf 117658683621452) (lf 846777892800528440) (lf 2751782949)) (node (lf 1053962173398212802) (lf 9298275998224501112872) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1892581) (lf 1004396186398179364) (lf 1892581) (lf 1892581))) (node (node (lf 5033271307) (lf 3440975) (lf 7674674278363839266836) (lf 5033271307)) (node (lf 3959873587) (lf 1080956277062172688) (lf 7453376426261984362564) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 9150485882748046737466) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136904835670185) (lf 93466273767466) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 954848892909928580) (lf 3391869) (lf 8117369123332002562084) (lf 954848892909928580)) (node (lf 16711622825) (lf 1080987063388209168) (lf 16711622825) (lf 16711622825)) (node (lf 120960574963860) (lf 1135024762163740748) (lf 120960574963860) (lf 120960574963860)) (node (lf 68727597867093) (lf 1044940129527726140) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 270363) (lf 927833893154439208) (lf 8560181054193896308774) (lf 270363)) (node (lf 117111478853765) (lf 9150666010240467468316) (lf 117111478853765) (lf 117111478853765)) (node (lf 51133398294557) (lf 828739303625916428) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598973) (lf 114362028032080) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1335431) (lf 3309863) (lf 8560181039900245147660) (lf 1335431)) (node (lf 128105521160357) (lf 1117005970372755534) (lf 909828285704781880) (lf 128105521160357)) (node (lf 100344237589254090412032012) (lf 9150485876150976970798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852597349) (lf 936853736860024868) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797112474236461066) (lf 3424599) (lf 882786896731209748) (lf 9887797112474236461066)) (node (lf 7852236851) (lf 100060658843664) (lf 8117513256112264724548) (lf 7852236851)) (node (lf 102158438020456222141603906) (lf 963880277192048712) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943819) (lf 1004423675128807474) (lf 16040943819) (lf 16040943819))) (node (node (lf 1319061) (lf 107214061027344) (lf 8560136017098110894116) (lf 1319061)) (node (lf 138001260109979) (lf 9297915703657241051164) (lf 138001260109979) (lf 138001260109979)) (node (lf 999917328870719638) (lf 8043744299713359953998) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 107758515585092) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564827) (lf 927837191689322542) (lf 828755795830571050) (lf 1564827)) (node (lf 127007486189767) (lf 8264961092519480180776) (lf 127007486189767) (lf 127007486189767)) (node (lf 139103322218715) (lf 1004418175020449804) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 127558314950744) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1220741) (lf 3440955) (lf 8560280119092047478796) (lf 1220741)) (node (lf 11476967565) (lf 1135024766928781398) (lf 7305793462074738245692) (lf 11476967565)) (node (lf 131405532717255) (lf 9150539919346505515054) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040927463) (lf 122606553301028) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892968591) (lf 3440993) (lf 8117513229723985657876) (lf 13892968591)) (node (lf 1499191) (lf 981894675969933328) (lf 990900775847395398) (lf 1499191)) (node (lf 8043744303020015894674) (lf 9298113886230101524552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449731119) (lf 936853738202202168) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698111115) (lf 123156241842192) (lf 7748542328248197529636) (lf 14698111115)) (node (lf 8389107741) (lf 9150422815860589019164) (lf 8389107741) (lf 8389107741)) (node (lf 12691900403601495457864) (lf 9150548947436481200212) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775456441) (lf 108858027212870) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1843361) (lf 107214598144054) (lf 7453313365971596410930) (lf 1843361)) (node (lf 48933703852103) (lf 927833887450169384) (lf 48933703852103) (lf 48933703852103)) (node (lf 794719) (lf 1004393986301149204) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 6789140486433576091660) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1368199) (lf 3162439) (lf 747678909788897300) (lf 1368199)) (node (lf 855780147877691534) (lf 900805692213133328) (lf 909830484728037436) (lf 855780147877691534)) (node (lf 62128917192783) (lf 8265042165009354391606) (lf 62128917192783) (lf 62128917192783)) (node (lf 108807751488355205487820840) (lf 1044926379995160614) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14161207443) (lf 3285391) (lf 747687704002871332) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1008919572671741968) (lf 114356994637904) (lf 9076653869361651925158)) (node (lf 64327672078421) (lf 963883575726948428) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194321) (lf 882808887433527356) (lf 16175194321) (lf 16175194321))) (node (node (lf 121506572230797) (lf 927848736091652124) (lf 990882085760368676) (lf 121506572230797)) (node (lf 581699) (lf 1134992876326453276) (lf 581699) (lf 581699)) (node (lf 138003542139035) (lf 8855446081551400173658) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 1044946177043005514) (lf 16980598971) (lf 16980598971))) (node (node (lf 88859811084653856798556166) (lf 954873083104755784) (lf 891810590539431986) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 8855392010868080934952) (lf 15638012101) (lf 15638012101)) (node (lf 141302345474257) (lf 945837291984273428) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162371) (lf 801717707270930444) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 90119) (lf 3359007) (lf 7305793435686459179020) (lf 90119)) (node (lf 7046766631) (lf 123156241842252) (lf 7748515317645549535288) (lf 7046766631)) (node (lf 8634058124478159274122) (lf 8855256906177794457646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1876131) (lf 828752497765449764) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3178833) (lf 828743703081713684) (lf 11476770955)) (node (lf 133603213598867) (lf 837765192095219728) (lf 891820486144081988) (lf 133603213598867)) (node (lf 132506252353737) (lf 1080966172667117626) (lf 132506252353737) (lf 132506252353737)) (node (lf 9150634525732254580904) (lf 882810542271004722) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1237139) (lf 3539325) (lf 7231952429390097743908) (lf 1237139)) (node (lf 32439015923739) (lf 1135039055815114768) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761367) (lf 1135026961187029068) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 122608163913788) (lf 8389566549) (lf 8389566549))) (node (node (lf 221207) (lf 1008898686447255592) (lf 8560226090190170095654) (lf 221207)) (node (lf 8412670170696942895236) (lf 6862972514117985091624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332555767885) (lf 1004406080392364044) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980353213) (lf 122609640079442) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597579) (lf 3309867) (lf 909804096448970764) (lf 1597579)) (node (lf 1400875) (lf 1008922875703066708) (lf 936849883469054008) (lf 1400875)) (node (lf 61028197556295) (lf 981880382318805038) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852564517) (lf 1004418176631062564) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537246853) (lf 3211609) (lf 7453376399873705295892) (lf 10537246853)) (node (lf 4094107685) (lf 1116992771199516688) (lf 107759924871236) (lf 4094107685)) (node (lf 102158438020456222074355730) (lf 1117002666804346952) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 15772246187) (lf 97864320278578) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269787) (lf 109962102112272) (lf 7674728330355460833316) (lf 1269787)) (node (lf 9224227824150620029082) (lf 7600842270470639566876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287348821) (lf 9298122896727891165262) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 1044942878508122180) (lf 2039929) (lf 2039929))) (node (node (lf 1826967) (lf 963865988708352046) (lf 846770196219133994) (lf 1826967)) (node (lf 127008023109831) (lf 837761894768394280) (lf 127008023109831) (lf 127008023109831)) (node (lf 139103053766813) (lf 990868890211549196) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 1044956066809110620) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 6789140490831622602772) (lf 13221601413)) (node (lf 1400973) (lf 1080983770423492698) (lf 882808886963765308) (lf 1400973)) (node (lf 8191291231262545068174) (lf 9150548926545760272430) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911047) (lf 860288695038050342) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957261) (lf 3539297) (lf 81371645804564) (lf 5435957261)) (node (lf 11437233557518980268054) (lf 1135017065582231568) (lf 936859779073704010) (lf 11437233557518980268054)) (node (lf 1744981) (lf 9150548940839411433544) (lf 1744981) (lf 1744981)) (node (lf 16175194287) (lf 101161445818424) (lf 16175194287) (lf 16175194287))) (node (node (lf 33537050976269) (lf 136350381572112) (lf 936838888352776228) (lf 33537050976269)) (node (lf 139100906021021) (lf 8043681221830785957916) (lf 139100906021021) (lf 139100906021021)) (node (lf 51133398278219) (lf 9150593983432754987092) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754200477880) (lf 1044943972181205062) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 417827) (lf 1080963977066709046) (lf 828760195756130354) (lf 417827)) (node (lf 57729796874309) (lf 1008898681950797864) (lf 57729796874309) (lf 57729796874309)) (node (lf 1843423) (lf 1004400583371014164) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 7453223273088327909388) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 6936777493816350752788) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 1116978477548142608) (lf 936852082492309564) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 1008906378532192310) (lf 62127843418185) (lf 62127843418185)) (node (lf 108807751488355205353373736) (lf 122606687518758) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 6936741473815424745508) (lf 7748434236364146507923)) (node (lf 1515577) (lf 963886874261880848) (lf 1044950569250914386) (lf 1515577)) (node (lf 64327403610133) (lf 1117005965339246668) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731804368) (lf 909830485197799484) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 121506840682637) (lf 981891931620196380) (lf 801732000922091558) (lf 121506840682637)) (node (lf 1630403) (lf 7896161312436369653788) (lf 1630403) (lf 1630403)) (node (lf 9224371956933029675210) (lf 9298240000213807661152) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 111058459811914) (lf 16846250171) (lf 16846250171))) (node (node (lf 127005338443943) (lf 981894680869027912) (lf 8117513246216660074546) (lf 127005338443943)) (node (lf 50033081294923) (lf 8265105207707556298792) (lf 50033081294923) (lf 50033081294923)) (node (lf 1153045214564941984) (lf 122605479329812) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 7453313345080875483148) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 882782498684698636) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 136352529055820) (lf 882806689819557944) (lf 7046897705)) (node (lf 51132458688581) (lf 8855274920576303972398) (lf 51132458688581) (lf 51132458688581)) (node (lf 1892515) (lf 882810541331480612) (lf 1892515) (lf 1892515))) (node (node (lf 11476885643) (lf 3342673) (lf 7674692292762348781588) (lf 11476885643)) (node (lf 1089973376418857106) (lf 954858784151683088) (lf 8117477227315245695044) (lf 1089973376418857106)) (node (lf 131956429430990) (lf 9298113878533520130106) (lf 131956429430990) (lf 131956429430990)) (node (lf 7449960523) (lf 891810589130145842) (lf 7449960523) (lf 7449960523))) (node (node (lf 12282159251) (lf 3441023) (lf 8117396144929766834212) (lf 12282159251)) (node (lf 11585104750433446281242) (lf 7379454319987958022172) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 65426915254343) (lf 1117024657037197388) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 909834889686761540) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551960966120767406094) (lf 1134999476013858856) (lf 8560280133385698639910) (lf 10551960966120767406094)) (node (lf 56630151028807) (lf 7822203205952626606120) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332555702301) (lf 891789698409218060) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 1044957723190165586) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1089541) (lf 3424565) (lf 936825694213242892) (lf 1089541)) (node (lf 12550791339) (lf 1135023667417153620) (lf 945857082723811384) (lf 12550791339)) (node (lf 100949364644900102929432590) (lf 1135002771931103278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638241445) (lf 990896932388569124) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301739535) (lf 3391835) (lf 7748542319452104507412) (lf 5301739535)) (node (lf 7852204069) (lf 963872580610506768) (lf 909835982286176326) (lf 7852204069)) (node (lf 133605361361107) (lf 8265069196502723313736) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974501) (lf 882810542673657912) (lf 1974501) (lf 1974501))) (node (node (lf 6107389979) (lf 113260637044752) (lf 882795694703280164) (lf 6107389979)) (node (lf 499771) (lf 9150368772665060474908) (lf 499771) (lf 499771)) (node (lf 66526963769431) (lf 9298140911126400680014) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621024345) (lf 107759924928580) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 2214830097) (lf 1008913530592428078) (lf 945849386142416938) (lf 2214830097)) (node (lf 7896134315035445444742) (lf 9150422822457658785832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139103053717661) (lf 1044957718492545036) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023647) (lf 127556167565416) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3522881) (lf 7674584206371291693076) (lf 1105927)) (node (lf 1548429) (lf 1080987068958376032) (lf 7453376421863937851452) (lf 1548429)) (node (lf 1712209) (lf 8855446057362144362542) (lf 1712209) (lf 1712209)) (node (lf 15503777959) (lf 882796792805621798) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570207763) (lf 3260771) (lf 6567788577942053109796) (lf 5570207763)) (node (lf 101717107957927) (lf 119852807847952) (lf 945866980207509578) (lf 101717107957927)) (node (lf 48933972369429) (lf 9150566955237920948296) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911023) (lf 1004423675531460664) (lf 16040911023) (lf 16040911023))) (node (node (lf 85837127537679366701088780) (lf 878294296783290396) (lf 945846087607533604) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 9298059818845317169180) (lf 1564855) (lf 1564855)) (node (lf 104575551798932480008470554) (lf 8265123247394833252438) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056315) (lf 936859785985917002) (lf 2056315) (lf 2056315))) (node (node (lf 1466531) (lf 963877535123947578) (lf 846774594265645106) (lf 1466531)) (node (lf 114912455614661) (lf 7822347321140702724136) (lf 114912455614661) (lf 114912455614661)) (node (lf 1843297) (lf 882810540257738772) (lf 1843297) (lf 1843297)) (node (lf 1056865) (lf 8117306059743079727116) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1646727) (lf 3195211) (lf 7748434233061047418900) (lf 1646727)) (node (lf 925743) (lf 837761893560287248) (lf 945859281747066940) (lf 925743)) (node (lf 62127843418129) (lf 9150539923744552026166) (lf 62127843418129) (lf 62127843418129)) (node (lf 136904835915977) (lf 882798991828877354) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5704491029) (lf 3424633) (lf 8560054952304818077732) (lf 5704491029)) (node (lf 3825655849) (lf 1135023662652096528) (lf 1044956066809086040) (lf 3825655849)) (node (lf 64327135043605) (lf 1008922871206674508) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896979) (lf 1004417078730031164) (lf 7986896979) (lf 7986896979))) (node (node (lf 121508719730837) (lf 1116982328255512604) (lf 8560118003799113007142) (lf 121508719730837)) (node (lf 46734412161093) (lf 9298113862040845713436) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956382669815962) (lf 666609717040283660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 114355585351760) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 127005875364007) (lf 1080973872671359048) (lf 990889782341763122) (lf 127005875364007)) (node (lf 99740291233317385855918146) (lf 8265123222106065813544) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 876645) (lf 1044916484390510612) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 8117396131735627300876) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 7453376395475658784780) (lf 1335429)) (node (lf 12416524455) (lf 981897979403911246) (lf 8117459206319666413624) (lf 12416524455)) (node (lf 44535388872717) (lf 7896107279136445759534) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990851) (lf 891802892548751396) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3277139) (lf 8560136008302017871892) (lf 1155085)) (node (lf 3825623061) (lf 1080959575597105168) (lf 8117504248913009967172) (lf 3825623061)) (node (lf 50033618231379) (lf 9298167921729048674362) (lf 50033618231379) (lf 50033618231379)) (node (lf 1958123) (lf 1004417078058942514) (lf 1958123) (lf 1958123))) (node (node (lf 14429905047) (lf 107212852920336) (lf 7453331372673524531236) (lf 14429905047)) (node (lf 138001394393267) (lf 8043537106642709839900) (lf 138001394393267) (lf 138001394393267)) (node (lf 103367511432038939215052822) (lf 8043735292514105196622) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 936856481008582724) (lf 16712130775) (lf 16712130775))) (node (node (lf 1564833) (lf 900815593925050414) (lf 801734199945347114) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 9150368779262130241576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68725718556701) (lf 936853735249412108) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 120952655151192) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 945832895347048460) (lf 2483200005)) (node (lf 15772115115) (lf 1008923977362178134) (lf 1044936275599753272) (lf 15772115115)) (node (lf 114912858300559) (lf 9150512897748741242926) (lf 114912858300559) (lf 114912858300559)) (node (lf 1892455) (lf 1044925280483532836) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3244381) (lf 8117504222524730900500) (lf 11745222795)) (node (lf 7852236821) (lf 109956263641104) (lf 8117504250012521594950) (lf 7852236821)) (node (lf 120410953375891) (lf 8043735289215570313288) (lf 120410953375891) (lf 120410953375891)) (node (lf 1957999) (lf 891813887665029176) (lf 1957999) (lf 1957999))) (node (node (lf 14698127515) (lf 117658683621392) (lf 8117459195324550135844) (lf 14698127515)) (node (lf 8389107771) (lf 7379535384781250838556) (lf 8389107771) (lf 8389107771)) (node (lf 66526426865737) (lf 9298239990318203011150) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445950812216) (lf 936857586962661446) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6509830161) (lf 1116999921649516590) (lf 93466273710122) (lf 6509830161)) (node (lf 1646665) (lf 8265042157312772997160) (lf 1646665) (lf 1646665)) (node (lf 1135030266232520860) (lf 860277698713649172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1827007) (lf 6936642381429482881036) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 6936723450620822208532) (lf 4764917767)) (node (lf 96218744414351) (lf 1135039058432458864) (lf 8560181066288524214332) (lf 96218744414351)) (node (lf 44535523155985) (lf 9298239972726016966702) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528037642281) (lf 1004417077253636134) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 3211625) (lf 7305658340891777351716) (lf 10403094675)) (node (lf 135802102669479) (lf 138546787221520) (lf 8117513262709334491216) (lf 135802102669479)) (node (lf 64327135158341) (lf 9150666034429723279432) (lf 64327135158341) (lf 64327135158341)) (node (lf 8657969257) (lf 105015709433912) (lf 8657969257) (lf 8657969257))) (node (node (lf 85837127663781805736230924) (lf 900827138327379996) (lf 990882084149723172) (lf 85837127663781805736230924)) (node (lf 1056825) (lf 981870486714155036) (lf 1056825) (lf 1056825)) (node (lf 138003542139091) (lf 9150593984532266614870) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 111057050468426) (lf 8255135803) (lf 8255135803))) (node (node (lf 15369314469) (lf 109962102145096) (lf 882803391284674610) (lf 15369314469)) (node (lf 14027399367) (lf 8855364989270316662824) (lf 14027399367) (lf 14027399367)) (node (lf 106390194929471084095537232) (lf 1004411578487455764) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249018097) (lf 6789203536828359393292) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1646761) (lf 3375437) (lf 6936804515414115024916) (lf 1646761)) (node (lf 7583637521) (lf 954855485616750608) (lf 103361878360124) (lf 7583637521)) (node (lf 62128917192721) (lf 900822185156345914) (lf 62128917192721) (lf 62128917192721)) (node (lf 136904835899561) (lf 1004423674591936554) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108525670547) (lf 3539321) (lf 7305712384087305895972) (lf 117108525670547)) (node (lf 8120639529) (lf 1117010363385823248) (lf 8120639529) (lf 8120639529)) (node (lf 117112149942421) (lf 981902372551442508) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315731) (lf 103360469073980) (lf 16846315731) (lf 16846315731))) (node (node (lf 8117414157133615939732) (lf 783718705078321192) (lf 846767997195878438) (lf 8117414157133615939732)) (node (lf 97926090784102505085681668) (lf 9298140883638609985564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68725987057755) (lf 1004392886252634124) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227422780) (lf 1004423677142073424) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8486285992611741450374) (lf 1135017070347386952) (lf 7674692312553558081592) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 9150593959243499175976) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 942187) (lf 122605479559188) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 7305757406889440149516) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 8117414146134136815628) (lf 155653)) (node (lf 31338833174565) (lf 117660831105100) (lf 7305793459875714990136) (lf 31338833174565)) (node (lf 981897982089117834) (lf 6863008546213539004462) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925349) (lf 860285396368900132) (lf 1925349) (lf 1925349))) (node (node (lf 5033517067) (lf 3457359) (lf 7748461254658811691028) (lf 5033517067)) (node (lf 102816619585683) (lf 1116985074618007568) (lf 7674737355146901635140) (lf 102816619585683)) (node (lf 123709085573321) (lf 9298059835337991585850) (lf 123709085573321) (lf 123709085573321)) (node (lf 9150666052579048063176) (lf 860288695843356722) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1237015) (lf 3416479) (lf 8560090981101837107236) (lf 1237015)) (node (lf 136351858475176) (lf 1117015860944044048) (lf 136351858475176) (lf 136351858475176)) (node (lf 117112082825364) (lf 1008926169741606988) (lf 117112082825364) (lf 117112082825364)) (node (lf 8389599349) (lf 1044938474623066172) (lf 8389599349) (lf 8389599349))) (node (node (lf 270359) (lf 954870334661230632) (lf 909818390100131878) (lf 270359)) (node (lf 1026937276696404162) (lf 9298239962830412316700) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 68725718605901) (lf 1004403881369075724) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050845) (lf 114356994695248) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1597575) (lf 3162411) (lf 891789699818504204) (lf 1597575)) (node (lf 15637749925) (lf 1135020368882270286) (lf 8117477220718175928376) (lf 15637749925)) (node (lf 1695823) (lf 9298059828740921819182) (lf 1695823) (lf 1695823)) (node (lf 7047258181) (lf 936838888822538276) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797112474035109892) (lf 3473751) (lf 8117450179329202356244) (lf 9887797112474035109892)) (node (lf 3422855189) (lf 954863182198259728) (lf 945863681672626244) (lf 3422855189)) (node (lf 102157552558725185994768402) (lf 981894675969966152) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943787) (lf 1044940128856637490) (lf 16040943787) (lf 16040943787))) (node (node (lf 1515669) (lf 100066497314832) (lf 846766897684250660) (lf 1515669)) (node (lf 138001260044443) (lf 6862972507520915324956) (lf 138001260044443) (lf 138001260044443)) (node (lf 1108007568553951382) (lf 8265105228598277226574) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 122608700555332) (lf 16577781943) (lf 16577781943))) (node (node (lf 1826971) (lf 927848737299611694) (lf 8560118005998136262698) (lf 1826971)) (node (lf 113812943986823) (lf 8855256902879259574312) (lf 113812943986823) (lf 113812943986823)) (node (lf 123709890977949) (lf 76972190007308) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 12818743384) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1351813) (lf 3506491) (lf 990868891620835340) (lf 1351813)) (node (lf 1400997) (lf 1008926174237950042) (lf 7453367414664683094076) (lf 1400997)) (node (lf 113813078204559) (lf 9298113871936450363438) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577798375) (lf 1004396186532397094) (lf 16577798375) (lf 16577798375))) (node (node (lf 927837190347636870) (lf 3473761) (lf 945837293393559572) (lf 927837190347636870)) (node (lf 31339772796967) (lf 1008916274136809488) (lf 1044943972181147718) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 8043744296414825070664) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 936849883938816056) (lf 16175194347) (lf 16175194347))) (node (node (lf 14698373275) (lf 123158389325840) (lf 909817290588504100) (lf 14698373275)) (node (lf 8389107741) (lf 9297996768450533867548) (lf 8389107741) (lf 8389107741)) (node (lf 12691900407449987498056) (lf 8265123246295321624660) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956185273) (lf 122608834773062) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 303139) (lf 954870335600754742) (lf 7674674294856513683506) (lf 303139)) (node (lf 57729796874311) (lf 954855485617045544) (lf 57729796874311) (lf 57729796874311)) (node (lf 778331) (lf 860280997248581652) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 6936714439023520940044) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1630343) (lf 3211591) (lf 6936741465019331723284) (lf 1630343)) (node (lf 1071961176664260774) (lf 85767007469584) (lf 8117477222917199183932) (lf 1071961176664260774)) (node (lf 53331750412305) (lf 8855337975369133785142) (lf 53331750412305) (lf 53331750412305)) (node (lf 108807456308923179341512744) (lf 1044957720237375526) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013756563) (lf 3441009) (lf 8117315080136474017828) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1080977167783411728) (lf 990906275016179792) (lf 9076653869361651925142)) (node (lf 51133264076821) (lf 981897974504865868) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248952553) (lf 1004410481660166204) (lf 17248952553) (lf 17248952553))) (node (node (lf 121508719730843) (lf 954870333855924252) (lf 1044925281288912932) (lf 121508719730843)) (node (lf 614467) (lf 7822347314543632957468) (lf 614467) (lf 614467)) (node (lf 138003407855819) (lf 9150593986731289870426) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1044946171204460618) (lf 16846315739) (lf 16846315739))) (node (node (lf 88859811120682653817520134) (lf 954873085252239432) (lf 909824989048946738) (lf 88859811120682653817520134)) (node (lf 15638077641) (lf 9150539916047970631720) (lf 15638077641) (lf 15638077641)) (node (lf 123709890896033) (lf 1004418175557320724) (lf 123709890896033) (lf 123709890896033)) (node (lf 3187075) (lf 6936804511016068513804) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 7453367388276404027404) (lf 155655)) (node (lf 57728185999399) (lf 123158389325900) (lf 882806687940509752) (lf 57728185999399)) (node (lf 44535388921925) (lf 9150404811357684154414) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925351) (lf 1004403882979688484) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3211601) (lf 7231970434992514236436) (lf 13624254603)) (node (lf 837769598262853778) (lf 900815587817930768) (lf 7674755369545411149892) (lf 837769598262853778)) (node (lf 1080987069898670280) (lf 1135009369000869946) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9150666052579047833768) (lf 882803389875388466) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1237127) (lf 3359103) (lf 7674674287159932289060) (lf 1237127)) (node (lf 67623924949035) (lf 1135043453861691408) (lf 67623924949035) (lf 67623924949035)) (node (lf 48934106587207) (lf 1080987063388209228) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187077582389332) (lf 891820491177246788) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 221199) (lf 1008913530189774888) (lf 8560235097389424853030) (lf 221199)) (node (lf 1026937276495052932) (lf 7379481348182792060968) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68725987057749) (lf 882810539720867852) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606779068) (lf 990907373118521426) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1335443) (lf 3326251) (lf 8117477196528920117260) (lf 1335443)) (node (lf 10994520702000933650442) (lf 1008922877850550356) (lf 8117504242315940200504) (lf 10994520702000933650442)) (node (lf 43435743043599) (lf 1008901980485681198) (lf 43435743043599) (lf 43435743043599)) (node (lf 6778560549) (lf 105014367027236) (lf 6778560549) (lf 6778560549))) (node (node (lf 85771370446980) (lf 3277145) (lf 891794095985967124) (lf 85771370446980)) (node (lf 4094107669) (lf 900822184887795728) (lf 990899677946413124) (lf 4094107669)) (node (lf 120410953392339) (lf 1135017065582264392) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974507) (lf 122607492825138) (lf 1974507) (lf 1974507))) (node (node (lf 1946378259) (lf 109964249595920) (lf 7748515306650433257508) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 7822203199355556839452) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 48934106603593) (lf 8265123242996786741326) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077785) (lf 1044942872669577284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1564815) (lf 963877534318641198) (lf 891806190613872682) (lf 1564815)) (node (lf 118211393151111) (lf 7896044225443127574568) (lf 118211393151111) (lf 118211393151111)) (node (lf 139103322218709) (lf 1004423672578670604) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056415) (lf 1044957723861254236) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 6936714443421567451156) (lf 11074183301)) (node (lf 12684927117) (lf 1117012567442522202) (lf 8117450201319434911804) (lf 12684927117)) (node (lf 8781650092566125297806) (lf 9298122879135705120814) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911015) (lf 1004403883113906214) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389081661512728588) (lf 3162467) (lf 990873289667346452) (lf 10035389081661512728588)) (node (lf 11437512781245968695334) (lf 113254932774928) (lf 8117504252211544850506) (lf 11437512781245968695334)) (node (lf 51133264076883) (lf 9298122893429356281928) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040943823) (lf 122607895248952) (lf 16040943823) (lf 16040943823))) (node (node (lf 51129237020685) (lf 136352529055760) (lf 8117504231320823922724) (lf 51129237020685)) (node (lf 16980091037) (lf 8265042150715703230492) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978123) (lf 9298167936022699835476) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905708339384) (lf 1044957722384859206) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1351843) (lf 900827140340645946) (lf 7674692309255023198258) (lf 1351843)) (node (lf 57730333745221) (lf 1080956277062467624) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827035) (lf 860288693830090772) (lf 1827035) (lf 1827035)) (node (lf 1056889) (lf 7674584201973245181964) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 7231925398996240449556) (lf 13355901063)) (node (lf 385065) (lf 1134992876326060048) (lf 8117504244514963456060) (lf 385065)) (node (lf 44535388905489) (lf 1080963973643862070) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905372803303) (lf 1004400584847409194) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1220629) (lf 3252619) (lf 7305676355290286866468) (lf 1220629)) (node (lf 466999) (lf 1008922871206674448) (lf 115456506265682) (lf 466999)) (node (lf 64327672045637) (lf 1135020364117164108) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990771) (lf 1004413780195098684) (lf 1990771) (lf 1990771))) (node (node (lf 121508719763613) (lf 1008913529384468508) (lf 6936804525309719674918) (lf 121508719763613)) (node (lf 1663171) (lf 8043735265026314502172) (lf 1663171) (lf 1663171)) (node (lf 8191345281055680184474) (lf 107764958093380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 122609103437898) (lf 16846119099) (lf 16846119099))) (node (node (lf 100616656707719) (lf 981894683016511560) (lf 945853786067976242) (lf 100616656707719)) (node (lf 58829174317131) (lf 8855401018067335692328) (lf 58829174317131) (lf 58829174317131)) (node (lf 9445746397716005126304) (lf 990873288258060308) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3318163) (lf 7674674273965792755724) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 8117450174931155845132) (lf 1106053)) (node (lf 101716168335525) (lf 138551552344140) (lf 7453376419664914595896) (lf 101716168335525)) (node (lf 42336231399437) (lf 9297996778346138517550) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990891) (lf 882795693293994020) (lf 1990891) (lf 1990891))) (node (node (lf 13624369291) (lf 3162451) (lf 7748479269057321205780) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 963865983540641808) (lf 8560199085085080240196) (lf 8929061901273685835922)) (node (lf 1080987069898670280) (lf 8265105217603160948794) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7449960491) (lf 1004411580500721714) (lf 7449960491) (lf 7449960491))) (node (node (lf 14429642899) (lf 3506559) (lf 8560118002699601379364) (lf 14429642899)) (node (lf 11585104750433446215706) (lf 756690504405811228) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 48934106488855) (lf 1135039055815114828) (lf 48934106488855) (lf 48934106488855)) (node (lf 113038991888536552793096246) (lf 909834883244310596) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1319067) (lf 819750800632234030) (lf 1044926380800540710) (lf 1319067)) (node (lf 43435608825863) (lf 7895990182247599030312) (lf 43435608825863) (lf 43435608825863)) (node (lf 68725987057693) (lf 1004411577950584844) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 115461539659858) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 8117504218126684389388) (lf 1409392645)) (node (lf 11745452171) (lf 981902377450422358) (lf 8117513249515194957880) (lf 11745452171)) (node (lf 100949364644899552838074382) (lf 7822347324439237607470) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1876165) (lf 990882084351082532) (lf 1876165) (lf 1876165))) (node (node (lf 5301723147) (lf 3473755) (lf 909808494495481876) (lf 5301723147)) (node (lf 7852204053) (lf 1008908577555300368) (lf 8560199086184591867974) (lf 7852204053)) (node (lf 120410819158163) (lf 8855365006862502707272) (lf 120410819158163) (lf 120410819158163)) (node (lf 2072817) (lf 882806688410271800) (lf 2072817) (lf 2072817))) (node (node (lf 10537361555) (lf 113262784528400) (lf 7453376408669798318116) (lf 10537361555)) (node (lf 4094124061) (lf 9297942725255005323292) (lf 4094124061) (lf 4094124061)) (node (lf 66526426882121) (lf 8855446074954330406990) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 122608700784708) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 270365) (lf 1080959579020197934) (lf 945849388021465130) (lf 270365)) (node (lf 8486430125394151096454) (lf 900812289551695912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135030266232520916) (lf 105012756643852) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023615) (lf 127551134302303) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 738671708655091732) (lf 2617368583)) (node (lf 103365502861452) (lf 1117015865977405536) (lf 7674737350748855124028) (lf 103365502861452)) (node (lf 44535523156041) (lf 9150593962542034059310) (lf 44535523156041) (lf 44535523156041)) (node (lf 9076870068535266164902) (lf 1004410480183771174) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5570256915) (lf 3309923) (lf 6789149506826970382372) (lf 5570256915)) (node (lf 101717107957911) (lf 123151745384464) (lf 990902974870650954) (lf 101717107957911)) (node (lf 51132995625029) (lf 8855446071655795523656) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040714415) (lf 1044940129259290680) (lf 16040714415) (lf 16040714415))) (node (node (lf 85837127663781805736280084) (lf 783715955829489692) (lf 8117513238520078680100) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 927827290380402716) (lf 1564847) (lf 1564847)) (node (lf 104576584825608357357961242) (lf 8855419057754612645974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 936859779543466058) (lf 8389615707) (lf 8389615707))) (node (node (lf 1351717) (lf 1008913531397734458) (lf 7305793456577180106802) (lf 1351717)) (node (lf 128106595147973) (lf 7896134297435675148328) (lf 128106595147973) (lf 128106595147973)) (node (lf 53332555800657) (lf 882786897200971796) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050873) (lf 8560027917512914272268) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1384581) (lf 3244363) (lf 801722103438393364) (lf 1384581)) (node (lf 7583686673) (lf 900812289282998288) (lf 945859283626115132) (lf 7583686673)) (node (lf 62128917192777) (lf 9150566945342316298294) (lf 62128917192777) (lf 62128917192777)) (node (lf 136904835915945) (lf 1004410480452206634) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 6789203550022498926628) (lf 10182981046450943836164)) (node (lf 8120639543) (lf 981902372551442448) (lf 120954064437336) (lf 8120639543)) (node (lf 102762974726248130400632852) (lf 1080980466318344268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7718199347) (lf 945859282216828988) (lf 7718199347) (lf 7718199347))) (node (node (lf 121508719730829) (lf 1116999920441557020) (lf 7674692302657953431590) (lf 121508719730829)) (node (lf 55530505183301) (lf 8043744272225569259548) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810525) (lf 1004384090159480844) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619420) (lf 122609505861712) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 127005338427527) (lf 1080973874818842696) (lf 1044932977870307378) (lf 127005338427527)) (node (lf 99739700883462732043010058) (lf 8855419032465845207080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 942181) (lf 1044957719029415956) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 8560117989505461846028) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 7674737324360576057356) (lf 1597573)) (node (lf 128105521160359) (lf 1008919577168183374) (lf 8560181064089500958776) (lf 128105521160359)) (node (lf 51132727140365) (lf 8043681231726390607918) (lf 51132727140365) (lf 51132727140365)) (node (lf 1990819) (lf 1004411579561197604) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 3391829) (lf 846758101591228436) (lf 42333143965709)) (node (lf 7852204083) (lf 1116988373152940048) (lf 8560226106682844512324) (lf 7852204083)) (node (lf 47834460741651) (lf 9298276008120105762874) (lf 47834460741651) (lf 47834460741651)) (node (lf 2056427) (lf 1004418177570586674) (lf 2056427) (lf 2056427))) (node (node (lf 1237141) (lf 92369915805712) (lf 7674692301558441803812) (lf 1237141)) (node (lf 138001394393259) (lf 8264898035527627112476) (lf 138001394393259) (lf 138001394393259)) (node (lf 135804116164807) (lf 8265096221399022469198) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 1004417079266902084) (lf 16712130743) (lf 16712130743))) (node (node (lf 1826977) (lf 900827139535339566) (lf 7231952432688632627242) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 9297942731852075089960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68725718491165) (lf 936825694683004940) (lf 68725718491165) (lf 68725718491165)) (node (lf 14093889000144529899614) (lf 122610311200856) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 990868890010189836) (lf 4630683653)) (node (lf 102816082649227) (lf 1080981569252753494) (lf 101162855104568) (lf 102816082649227)) (node (lf 131405666967751) (lf 8043735274921919152174) (lf 131405666967751) (lf 131405666967751)) (node (lf 7047274567) (lf 1044957720103157796) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892706443) (lf 3318163) (lf 8560226080294565445652) (lf 13892706443)) (node (lf 7852040213) (lf 927851479636181008) (lf 8560226107782356140102) (lf 7852040213)) (node (lf 133605092909203) (lf 8265096218100487585864) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584211023) (lf 1004411580903374904) (lf 7584211023) (lf 7584211023))) (node (node (lf 12550627475) (lf 117660831105040) (lf 8560181053094384680996) (lf 12550627475)) (node (lf 68723570860061) (lf 837755297698627612) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526963769417) (lf 8043744303011894837332) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643491687329514818043960) (lf 1004417079401119814) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 794657) (lf 1135002774548742190) (lf 6936804531906789441586) (lf 794657)) (node (lf 44535120453701) (lf 8855337967672552390696) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135028616763703452) (lf 738671709124853780) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445859000902036996286) (lf 666609716570521612) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 7674593213570546450452) (lf 4765048839)) (node (lf 131403384971431) (lf 1135043458626453624) (lf 891816088097570876) (lf 131403384971431)) (node (lf 53331750412361) (lf 9298276001523035996206) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129453998121) (lf 1004418176765280294) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013707411) (lf 3260777) (lf 7453232293481722200100) (lf 12013707411)) (node (lf 100617327796375) (lf 954876376337989648) (lf 945870278742392912) (lf 100617327796375)) (node (lf 46734814781461) (lf 9298239987019668127816) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584161873) (lf 101162855161912) (lf 7584161873) (lf 7584161873))) (node (node (lf 86322065875085) (lf 89620667269148) (lf 1044925280483475492) (lf 86322065875085)) (node (lf 1441222253529727008) (lf 1008892084881031196) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 121510733439131) (lf 9298167937122211463254) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 122609103208522) (lf 16980599027) (lf 16980599027))) (node (node (lf 1026913085091496068) (lf 109964249628744) (lf 7674737345251296985138) (lf 1026913085091496068)) (node (lf 15638012103) (lf 7896161319033439420456) (lf 15638012103) (lf 15638012103)) (node (lf 106390194929471084095537184) (lf 1004413777510744084) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018081) (lf 6936777489418304241676) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 109962438164612) (lf 3391821) (lf 7231952420594004721684) (lf 109962438164612)) (node (lf 925713) (lf 963862685005709328) (lf 8560280145480326545468) (lf 925713)) (node (lf 101553901350691461298487368) (lf 7822320309438543102010) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 136905372803273) (lf 1044940128319766570) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10537312389) (lf 3187075) (lf 7674647265562168016932) (lf 10537312389)) (node (lf 12416639145) (lf 1135024762163740688) (lf 12416639145) (lf 12416639145)) (node (lf 121510330671253) (lf 1008923970718318668) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315699) (lf 122608163684412) (lf 16846315699) (lf 16846315699))) (node (node (lf 8117414157133615939724) (lf 900827139132686376) (lf 7305793449980110340134) (lf 8117414157133615939724)) (node (lf 97926681079912863791333380) (lf 8855446047466539712540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555816989) (lf 1004393985764278284) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020088513050675216444) (lf 1044949475577888848) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8486322021408760414342) (lf 113260637044812) (lf 7748479288848530505784) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 9298167911833444024360) (lf 129207314800843) (lf 129207314800843)) (node (lf 942147) (lf 860278799299035172) (lf 942147) (lf 942147)) (node (lf 3326229) (lf 7453331359479384997900) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 8560136003903971360780) (lf 286725)) (node (lf 57727112241189) (lf 119857706909772) (lf 7453367412465659838520) (lf 57727112241189)) (node (lf 1053955576127045770) (lf 7896026214343152943150) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990885) (lf 1004400584444756004) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3490127) (lf 828743701202665492) (lf 9597722763)) (node (lf 133603213631667) (lf 1134999473395925008) (lf 891820484265033796) (lf 133603213631667)) (node (lf 132505178595529) (lf 981886979388571706) (lf 132505178595529) (lf 132505178595529)) (node (lf 9150666052579048063144) (lf 860290894866645042) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3691175943) (lf 3441021) (lf 801730901410463780) (lf 3691175943)) (node (lf 1531963) (lf 1135030259721961488) (lf 1531963) (lf 1531963)) (node (lf 990909030104334484) (lf 1080983764853276748) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131093) (lf 1044957721713770556) (lf 8121131093) (lf 8121131093))) (node (node (lf 270351) (lf 963877533915988008) (lf 8560199068592405823526) (lf 270351)) (node (lf 954873085387358340) (lf 9298275991627431346204) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 51133398229021) (lf 860290892316508172) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050813) (lf 122609506091088) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1204363) (lf 3195179) (lf 7674755338759085572108) (lf 1204363)) (node (lf 15637881001) (lf 963886881576763476) (lf 8560199078488010473528) (lf 15637881001)) (node (lf 44535523139655) (lf 927837185985052718) (lf 44535523139655) (lf 44535523139655)) (node (lf 7047258149) (lf 1004417077119418404) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797112474236461060) (lf 3490135) (lf 8560172037099036901396) (lf 9887797112474236461060)) (node (lf 7852154917) (lf 1008906378532012048) (lf 990899676335767620) (lf 7852154917)) (node (lf 102158438002440724053245970) (lf 1008916274136842312) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250187) (lf 1044957721042681906) (lf 16846250187) (lf 16846250187))) (node (node (lf 1515681) (lf 107214597963792) (lf 7305793448880598712356) (lf 1515681)) (node (lf 7010609527555859234970) (lf 7379481341585722294300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1108007568553853078) (lf 8855401038958056620110) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 990899676537126980) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237135) (lf 954858789453594670) (lf 7674692304856976687146) (lf 1237135)) (node (lf 127008023060679) (lf 9150404808059149271080) (lf 127008023060679) (lf 127008023060679)) (node (lf 139103053766869) (lf 122604942458892) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105535) (lf 7785406552) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1613957) (lf 3522875) (lf 6125057704176870785044) (lf 1613957)) (node (lf 12684976269) (lf 1008926176385433690) (lf 7674728343549600366652) (lf 12684976269)) (node (lf 131405532684431) (lf 8265105211006091182126) (lf 131405532684431) (lf 131405532684431)) (node (lf 15638257863) (lf 860285396503117862) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973581) (lf 3490145) (lf 990873288056700948) (lf 1140973581)) (node (lf 30239992635415) (lf 1080973869248479248) (lf 108859436499014) (lf 30239992635415)) (node (lf 8929206032956583854226) (lf 8265105225299742343240) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194343) (lf 945857083193573432) (lf 16175194343) (lf 16175194343))) (node (node (lf 8043618171440365453450) (lf 131952334995472) (lf 8560199067492894195748) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 7822320292945868685340) (lf 12685107357) (lf 12685107357)) (node (lf 12691900407449987481672) (lf 9150566961834990714964) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 140754200477928) (lf 990900776048754758) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 319523) (lf 963877534855512118) (lf 7748461271151486107698) (lf 319523)) (node (lf 57730333745223) (lf 963862685006004264) (lf 57730333745223) (lf 57730333745223)) (node (lf 778327) (lf 1004396185324437524) (lf 778327) (lf 778327)) (node (lf 1056893) (lf 7231862344203410636812) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 765693308298412052) (lf 11208351879)) (node (lf 1071961176664260750) (lf 954848888546885648) (lf 8560199080687033729084) (lf 1071961176664260750)) (node (lf 62127843434513) (lf 9150485880549023481910) (lf 62127843434513) (lf 62127843434513)) (node (lf 108807751456828358694338600) (lf 105014501474342) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161240211) (lf 3457393) (lf 8560036937906308562980) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1117005965339246608) (lf 1044949470544724048) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 1008919572671742028) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175145169) (lf 1004411581171810364) (lf 16175145169) (lf 16175145169))) (node (node (lf 88521223348365) (lf 963877533110681628) (lf 6936777503711955402790) (lf 88521223348365)) (node (lf 680003) (lf 7896134290838605381660) (lf 680003) (lf 680003)) (node (lf 120410684874907) (lf 9298167939321234718810) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 1044957722653294666) (lf 16846315707) (lf 16846315707))) (node (node (lf 100617059377319) (lf 963880277192015907) (lf 936846584934170674) (lf 100617059377319)) (node (lf 1044949476249747652) (lf 9298113868637915480104) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1153045214564942032) (lf 105013293285396) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3219847) (lf 7231952416195958210572) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286727) (lf 3490079) (lf 7674728317161321299980) (lf 286727)) (node (lf 3825541157) (lf 131952334995532) (lf 8117450199120411656248) (lf 3825541157)) (node (lf 51132727140427) (lf 837765193303277614) (lf 51132727140427) (lf 51132727140427)) (node (lf 1990887) (lf 860290893927120932) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3244369) (lf 7305757411287486660628) (lf 11476787339)) (node (lf 1089973376620322978) (lf 95662612267024) (lf 7748542345840383574084) (lf 1089973376620322978)) (node (lf 123159329751240) (lf 7896134307331279798330) (lf 123159329751240) (lf 123159329751240)) (node (lf 9150666052578913616040) (lf 1004410480989077554) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1499287) (lf 3383707) (lf 7748461263454904713252) (lf 1499287)) (node (lf 11584825526706189451290) (lf 6420223628153316507676) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 65426915254355) (lf 1117015860944044108) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147479) (lf 891820484734795844) (lf 8121147479) (lf 8121147479))) (node (node (lf 778267) (lf 1080956280485314600) (lf 990883183661350950) (lf 778267)) (node (lf 1630279) (lf 783718699239850024) (lf 1630279) (lf 1630279)) (node (lf 53332555767837) (lf 882782499154460684) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 1004423677276291154) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597587) (lf 3244337) (lf 8560199054298754662412) (lf 1597587)) (node (lf 10994736874783047434250) (lf 1080980471888609364) (lf 8560226100085774745656) (lf 10994736874783047434250)) (node (lf 100948774286038799349235726) (lf 1080959575597350958) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1908965) (lf 90166329540644) (lf 1908965) (lf 1908965))) (node (node (lf 1171471) (lf 3293529) (lf 8117459186528457113620) (lf 1171471)) (node (lf 7852236857) (lf 102259682131984) (lf 1044942873474957380) (lf 7852236857)) (node (lf 133605092925651) (lf 7896134315027861192776) (lf 133605092925651) (lf 133605092925651)) (node (lf 2072811) (lf 860290895269298232) (lf 2072811) (lf 2072811))) (node (node (lf 3959660571) (lf 10939367440) (lf 882795692824231972) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 8264925057125391384604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426882133) (lf 8855419053356566134862) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077753) (lf 1044957722250641476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1826959) (lf 981880387217866798) (lf 891806192492920874) (lf 1826959)) (node (lf 127007486173319) (lf 8264979106917989695528) (lf 127007486173319) (lf 127007486173319)) (node (lf 123709890928797) (lf 1044940126306500620) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056383) (lf 120954064461916) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 7231862348601457147924) (lf 13221666949)) (node (lf 1548453) (lf 1135026965952036954) (lf 8560172059089269456956) (lf 1548453)) (node (lf 8781650092566125265038) (lf 8265123225404600696878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781959) (lf 860290894061338662) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 3195235) (lf 1044916485195890708) (lf 1204243)) (node (lf 11437512781245968695318) (lf 116553870311440) (lf 8560226109981379395658) (lf 11437512781245968695318)) (node (lf 48933972369477) (lf 8265123239698251857992) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040943791) (lf 990896933730746424) (lf 16040943791) (lf 16040943791))) (node (node (lf 51131384569869) (lf 138549404860432) (lf 8560226089090658467876) (lf 51131384569869)) (node (lf 138551150198940) (lf 8855337961075482624028) (lf 138551150198940) (lf 138551150198940)) (node (lf 51133398212635) (lf 9298239993616737894484) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315186360) (lf 108859436556358) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1368227) (lf 102265520750650) (lf 846774592386596914) (lf 1368227)) (node (lf 57730333810761) (lf 1116985074618302504) (lf 57730333810761) (lf 57730333810761)) (node (lf 1827031) (lf 1004403881905946644) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 7748371178268217606156) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 7305712375291212873748) (lf 13356032135)) (node (lf 3154452497) (lf 783718697226534928) (lf 8560226102284798001212) (lf 3154452497)) (node (lf 62128917192781) (lf 1116992771199696950) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789404873) (lf 860288695306485802) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1946329107) (lf 3277175) (lf 7748398213060121411620) (lf 1946329107)) (node (lf 3825655849) (lf 1080980466318344208) (lf 990907374527807570) (lf 3825655849)) (node (lf 51132995510293) (lf 963886874261880908) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679251) (lf 936853738470637628) (lf 7852679251) (lf 7852679251))) (node (node (lf 103914386137229) (lf 1080953531236483100) (lf 7305739406784581795878) (lf 103914386137229)) (node (lf 1728707) (lf 8265096193911231774748) (lf 1728707) (lf 1728707)) (node (lf 9224371956933029675162) (lf 12818571352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 945870277333106768) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 127005875314855) (lf 1008916278633300040) (lf 990889780731117618) (lf 127005875314855)) (node (lf 58829979623499) (lf 9150548923247225389096) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153045214564843680) (lf 1004423673115541524) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178765) (lf 7748461250260765179916) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 8560172032700990390284) (lf 1138821)) (node (lf 11342766245) (lf 954876383787122766) (lf 7674737348549831868472) (lf 11342766245)) (node (lf 51132458688525) (lf 900815588086579246) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925315) (lf 1004410480049553444) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3195219) (lf 846758099712180244) (lf 13624500363)) (node (lf 4094107699) (lf 981880382318559248) (lf 909834884653596740) (lf 4094107699)) (node (lf 131956429430984) (lf 9150548933142830039098) (lf 131956429430984) (lf 131956429430984)) (node (lf 8255266891) (lf 1004413779524010034) (lf 8255266891) (lf 8255266891))) (node (node (lf 12282159239) (lf 3539327) (lf 828752499174735908) (lf 12282159239)) (node (lf 103916399648939) (lf 7822176177757792567324) (lf 103916399648939) (lf 103916399648939)) (node (lf 65426781003847) (lf 1135043453861691468) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 1004413780731969604) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319063) (lf 837765199141748782) (lf 6936777505910978658346) (lf 1319063)) (node (lf 47834057990151) (lf 8264925063722461151272) (lf 47834057990151) (lf 47834057990151)) (node (lf 68725718556749) (lf 909804096918732812) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007735) (lf 115456506323026) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 8560226075896518934540) (lf 2483134469)) (node (lf 15772016811) (lf 981902379597906006) (lf 945857084602859576) (lf 15772016811)) (node (lf 114912858300615) (lf 8043708253324154880046) (lf 114912858300615) (lf 114912858300615)) (node (lf 1876133) (lf 1004423674189283364) (lf 1876133) (lf 1876133))) (node (node (lf 5301723143) (lf 3490139) (lf 909808496374530068) (lf 5301723143)) (node (lf 4093943829) (lf 1080966172666970128) (lf 909835984165224518) (lf 4093943829)) (node (lf 133604958691475) (lf 9150512912042392404040) (lf 133604958691475) (lf 133604958691475)) (node (lf 2072805) (lf 1004410481391730744) (lf 2072805) (lf 2072805))) (node (node (lf 10537361547) (lf 116559171977232) (lf 7674737337554715590692) (lf 10537361547)) (node (lf 8389107771) (lf 7379517370382741323804) (lf 8389107771) (lf 8389107771)) (node (lf 53332287332425) (lf 9150593980134220103758) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955258445950943320) (lf 909835982755938374) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6509830173) (lf 1080971124630487086) (lf 990885382684606506) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 7822320299542938452008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1008927827197329564) (lf 76973599350796) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1958111) (lf 127558315049064) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 8560027921910960783380) (lf 4764852231)) (node (lf 1433647) (lf 1135030264486920288) (lf 7748524327043827548220) (lf 1433647)) (node (lf 53331750412365) (lf 9298167915131978907694) (lf 53331750412365) (lf 53331750412365)) (node (lf 1908841) (lf 1004411579695415334) (lf 1908841) (lf 1908841))) (node (node (lf 5570453523) (lf 3342691) (lf 6936723459416915230756) (lf 5570453523)) (node (lf 135802102669491) (lf 131948912148496) (lf 1044946171204403274) (lf 135802102669491)) (node (lf 64327672045651) (lf 9150593976835685220424) (lf 64327672045651) (lf 64327672045651)) (node (lf 8855513644349823500462) (lf 1044936275599810616) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85837127663781805736280076) (lf 837759151358033948) (lf 8560235096289913225252) (lf 85837127663781805736280076)) (node (lf 499769) (lf 954848888547278876) (lf 499769) (lf 499769)) (node (lf 104576584825608357357895706) (lf 9150566962934502342742) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1004417079669555274) (lf 8389615675) (lf 8389615675))) (node (node (lf 10773348921001831055364) (lf 1080966176089964602) (lf 7674728338052042227762) (lf 10773348921001831055364)) (node (lf 13490512069) (lf 8043708250025619996712) (lf 13490512069) (lf 13490512069)) (node (lf 70925010313305) (lf 1004410478975811604) (lf 70925010313305) (lf 70925010313305)) (node (lf 17249050865) (lf 738667312487628812) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1646725) (lf 3293515) (lf 8560090972305744085012) (lf 1646725)) (node (lf 335889) (lf 92364077334544) (lf 990895278289256508) (lf 335889)) (node (lf 53331750363153) (lf 9150593966940080570422) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905372803301) (lf 1004413778987139114) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537312403) (lf 3473785) (lf 6936777502612443775012) (lf 10537312403)) (node (lf 466985) (lf 1008923970718318608) (lf 127551134302296) (lf 466985)) (node (lf 121510330785989) (lf 1117009263874179148) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880275) (lf 1004418178241675324) (lf 16577880275) (lf 16577880275))) (node (node (lf 6936696433977169445004) (lf 1134996726765027356) (lf 846767995316830246) (lf 6936696433977169445004)) (node (lf 42336097181701) (lf 8265105201110486532124) (lf 42336097181701) (lf 42336097181701)) (node (lf 53332555817045) (lf 860277698176778252) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227619388) (lf 990906280049344592) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6715398561535624495238) (lf 1117002671837872200) (lf 7231970454783723536440) (lf 6715398561535624495238)) (node (lf 99740291179273090748661770) (lf 9298140890235679752232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 876647) (lf 105013293514772) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 828739305035202572) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 7748524300655548481548) (lf 1138823)) (node (lf 15637749927) (lf 1008919579315667022) (lf 7674755362948341383224) (lf 15637749927)) (node (lf 51132458639373) (lf 8265042160611307880494) (lf 51132458639373) (lf 51132458639373)) (node (lf 8929278100447367282850) (lf 909817291058266148) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887580933094851559428) (lf 3359063) (lf 7674728321559367811092) (lf 9887580933094851559428)) (node (lf 4094058533) (lf 1135002771930857488) (lf 936856482417868868) (lf 4094058533)) (node (lf 63228026216531) (lf 927851479636213832) (lf 63228026216531) (lf 63228026216531)) (node (lf 1925323) (lf 105015306551346) (lf 1925323) (lf 1925323))) (node (node (lf 12416376981) (lf 107213658325008) (lf 846766895805202468) (lf 12416376981)) (node (lf 138001394393243) (lf 8855193845887406506012) (lf 138001394393243) (lf 138001394393243)) (node (lf 118211661586583) (lf 8855392031758801862734) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 945863680263340100) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269911) (lf 95668450983982) (lf 7305739408983605051434) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 7379517376979811090472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 105181121531399715726983244) (lf 1004417075508805644) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105595) (lf 127556167467096) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 1044912086343942156) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 1080981571400237142) (lf 8560280143281303289912) (lf 8633913991695749628042)) (node (lf 114912858267791) (lf 8265096203806836424750) (lf 114912858267791) (lf 114912858267791)) (node (lf 7047274535) (lf 105014367256612) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 3375457) (lf 936830094138802196) (lf 11745222791)) (node (lf 11363464596172407341076) (lf 954873077803057168) (lf 936857581929496646) (lf 11363464596172407341076)) (node (lf 133605361344659) (lf 8855392028460266979400) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584210991) (lf 909832140437930040) (lf 7584210991) (lf 7584210991))) (node (node (lf 14698111123) (lf 119857706909712) (lf 891802893958037540) (lf 14698111123)) (node (lf 499741) (lf 8264979100320919928860) (lf 499741) (lf 499741)) (node (lf 103972048137830297584173128) (lf 8265105231896812109908) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955258445145505848) (lf 945864779774967878) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319069) (lf 1135014320159031342) (lf 7231952437086679138354) (lf 1319069)) (node (lf 48933166964805) (lf 9150485872852442087464) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135030266232471708) (lf 1004392886789505044) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105473) (lf 666609718449569804) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1171591) (lf 3293509) (lf 747678907909849108) (lf 1171591)) (node (lf 131403384971407) (lf 756690501989793808) (lf 7674755365147364638780) (lf 131403384971407)) (node (lf 62127843434569) (lf 900819986133090358) (lf 62127843434569) (lf 62127843434569)) (node (lf 66527500509225) (lf 122606687289382) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161191059) (lf 3309929) (lf 7674593222366639472676) (lf 14161191059)) (node (lf 135801968418983) (lf 963883575726948368) (lf 990906273405534288) (lf 135801968418983)) (node (lf 64327135158293) (lf 9298276015816687157320) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323209296) (lf 122607895478328) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 103914386186389) (lf 107212853313564) (lf 90167738826788) (lf 103914386186389)) (node (lf 1597507) (lf 1080949679992700956) (lf 1597507) (lf 1597507)) (node (lf 138003542139083) (lf 9150666042126304673878) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 990902981514461258) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368103) (lf 927851485340483656) (lf 891810588660383794) (lf 1368103)) (node (lf 128107132035269) (lf 8043735271623384268840) (lf 128107132035269) (lf 128107132035269)) (node (lf 106390194929471084095471648) (lf 1004417076045676564) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952545) (lf 7305712370893166362636) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1138699) (lf 3359055) (lf 7305739396888977145876) (lf 1138699)) (node (lf 1369155862459121680) (lf 981877083783626768) (lf 990895279899902012) (lf 1369155862459121680)) (node (lf 101553310987325458780586000) (lf 8265042167208377647162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905372803241) (lf 1044957720505810986) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14295474325) (lf 3219847) (lf 7748434241857140441124) (lf 14295474325)) (node (lf 136901614297257) (lf 1008926169741606928) (lf 136901614297257) (lf 136901614297257)) (node (lf 120960574963908) (lf 1080981565829988428) (lf 120960574963908) (lf 120960574963908)) (node (lf 16309182643) (lf 990895278490615868) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414155484147122316) (lf 92369916100648) (lf 7674728331454972461094) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 9150593952646429409308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 51133398294605) (lf 860285394758287372) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020102025498824769596) (lf 1044949469739343952) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8486322024707295297670) (lf 113262784528460) (lf 846777890921480248) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 9150666016837537234984) (lf 120410416439435) (lf 120410416439435)) (node (lf 942115) (lf 1004393987374891044) (lf 942115) (lf 942115)) (node (lf 3375389) (lf 7674692288364302270476) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p38020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1440ee47fd90921ff29d8c60d0c1e1dba996c65326594ebe0798154a75b1ebc3d587a903e60ba40d3826aa75714e42ee53a98f8e0d720b3c0a902ce019c01853a78eba1f543de53a586d617442e783b88e8b1d0c3a287bca74709ac04880c3080d4e86042822ea73f073402681dca73b03a4264539b86d601a406183b8a7330b4c996539780624cd414482e4a72b023420253938b9e0464018813503614e4623d846315994e3e2e185df02a64e36460938b920a20023aec75f0eba187a0fdc1cf03f54e260468406a65b073c99653878d4e101c20180290eca187a9c2c1310aad4d3e2e880c3269d4dfe0468408889b0dac134844d00de0ee29bdc6a70c3d4dde42888c79192231a9b8c75b02660c4a9b6c3510ed64da636287bca6cb172c2d785ea90ef17341a8876d0f7921c60278388904b0774028804d0a111fb6339874683031bfc074829082ff05fc0ca81808fcb190402e839c8ea30f9403e41d783ae4d923a6c04101591ac624c84fe8bfb1d443d0874c83af4e142fe923903ae1f9443b45fda47a1ac4377923303ae009c30486070fda488c04693690ab23fc426480390a1617f4915841b10ed17f691e86ef246615642fe85f90c4218243028403084a10dc90c83c106fe0e6440fd34510ad1fb691e87ed1fe218dc8888253057247fa3f6c41510ed1ac60eb8635241a21dc3f292390d62468c045809726e11f9620f841326f51ac6310881f0c6e44449be881b0fda217c43b8635241a0d840eb8027003e48f430486030d62488c04693691fe20dfc20d83bb07824db491546b18c42207c31b911126fa204c3f288cd10e2209443b8635241a0d840e281d700fe007c30586090c063b247668415081a1a647f8922b0c0208bc04480870c7a18fc12b921922e207fc1ed83b7076a046c21281b107f617940df8549092e1ac42dd53698c12181c26584db26ed21de310923d03ae18d4906887726d2217c3f6881b0c6e444440f937ca6d30d841be80391fe202249b441d7a47a075c31b937f22214e1631a920ca7070844888537f8c16182415e82a7210e472402180dd00614dc67f884152445218e0df812883af075c40fc6370c6a444401f920c83af207c9b8806322e2071c310820703ad207e032921900a60084431920d103e18e4888481f80a6019490c88130fca207c0319171038e18f410381e326fe4e0612c91a290c7206c3f6885f10261f94431863d06c648f431086090c0e0f041ce837f0a16132c26d84c524654dfe03292190c7a204c3f2805310361fb442f886306c6188431a824b241a3fc41e0839b06fa109420a935124454dce9b9882490ef0eec43b537d84224c429bdd223011a3fc29bcc17126df012405653678e4e046c17253658c5e48ea43bd36510ee18849b753659d923b3401c803d1fe24d948435361879648ea43bd23d06c218841c084cb0c0e00ac0138ec91d9a4d8426d90872466131c0a1887726cd4dde9198559098d4dd6438937391fa215a9b7c85f0fda206c9b793718c6e44429b7c01f002e4dac988536da43210dc1da536b840201f29b2c08926c921de0a18549003e005c03e807f1d923b34091811d036202440479223234621dc90686350056005c1c448778d3207241b28201082a0fe443888770fca1fb4409882b26d6444410b917104b208ba9b5c039039218b40eb536986c24d848438ec91d9a0df401c93679fe24d960439363824604740d853618c5200f42798380a6bf1b9437087bca6bb1c9c08d8524a6b7012c1c453598d9609a29abc7610add4d560ce81970a4a1ef425786a90c3d4d4e2e585eea6a30db49a8411f823e06c29a8c6ab012e101a06cc0db01b206c29a7c6d508994d361aa8266a607174436a845082cf05740b380a9036203640e780ad006205740b39302a69717442265349904621ae45e886aa68f23f443853458fca218a9a1c1cd03b94d0600380010c7e078a99fc86311fa236246dc8fd1049226e08881b08fd71fac44d47e78fce236a432c7e710c9208647f882084c70d54131533d8fda21da99dc82111fe209a99cc8fd103d20a64768828a66f23143fcc8e90ff1046608a811900614cd608b811300614cce086810b00614cc63b0813b0add4cbe31786eaa65b01bc0fe532b907e243c480532981ba0a42993c7a70f4608d41334ba785f20bb417b8ba6a64b2bc4576853315d54c8e99184cd09c2482a991d20d09aa48ca912d323241e10549125323882e107c9035321826e04ec204531fa63e4c848e282a324614c86157829723d14c7e8e691fb053a49c298ec199034205f298dc3cf249d4c460e281d6a61f073c307828703fd26de98889b7261d3f767ee8fc5054e40224dbc9b7224a0a648e953198f4e1e7c11c832ca6234c4415782970556441a983ca09093628124dbc29d056643da4a4d307136e09c44a4531786de0db41b4925124d249d493f84130a962822987d311261d4c5606e80310c360a4a988d31105460ae487a5311a22e0a7c8e54a8b84e609f4545530fa21246f41539202a6134c3c98493112627329c23d8abaa62311d422f8ce6a61f4c3c6868ad708ee32a2987d30b261b33542388ac6a61711a4236845515c54c26235846f08b232ca983c27304fa248a982c067260701ac0d8530184e609f454e52ff8092040a97ec4cf09c2430a97dc36109d20dea97cc1bd06b9) (ReplayFast.packedGroup 6 0x4f4aa15c7570ef550a63188384a84f1fe440254258fd62172a0dc7550aa9506620a912aa82b1deca08c8e31181501605e81b0a7cb20b440853d58c664d0a9e7c0f90251018602f806103614f1e0c988d6a77b18bc9f353ab8742149a9d1c75511794e863e285950bb94e5e3658264a71f211c465538781d21bfc1495385808a4d0a9bec0150042040a9b4c8e30efd4d560e89354a62b0d54a0d41678092059a226c35508994bee1aa9410922f0d4c9cb4267839e099a48ac353278d244e1aa93bc9223073c9ea490f836e4e3a486c36d274520960e68824920b073ca0a4903a8064f9247fc7cb275523f60e9931491eb0d44a0c48ed8b9650123afc75f26d123a61aa93ce91931a649d048bd8b8a4e1245bc36d270d1fb638c87ec8ea301043a848558c4e4df2118c1c9046108be0e4822e87f70d941fd45df8b86177a1ccc36307310e761b1839c83cb071c0f241e3838e078a1fbc36507ed0df61b0837c894f00f497d437986c20de21c0c36107010d9e1b384a687370d8c1cd439f86c60e7a251c367094512ae1b384aa894b0d9c25245538b8a154a2abc5c50aad10c62e4843090172154405485390aa214a423c855108d20f642a883c832723240c948079192201a443c8c9110d212646488b68ff723243fd4831909220c240ec84910391fd642487f4915f22f445747f3917a1fca473c8e911cd2216474888490df23a4437483391ea20ca451c8f51145238e482890291672414459489d920a227243ec90510f92106482884091a7243c46947e9921e1fa2458c90f1161227e487889e90ff243c43f483f921e20fa41ac90f10691c56471871491d7238c47548ad91c622b245dc8ed1175223e476888e90eb23b443a482f91da20ba455c8ff1155223647f888c919b23f446647e391fa1f8a44ac8fd11291e7648b879c91df24443ce48d7922a1e7246ac9130f39234e486879c8e2b23bc38a460191a61802468c8d10c01233e4678600919b2334300481191ae1802407c8d50c01064e4078192901720440c947e99016064a009c7e900251f8e3f18012900306dc2e185df11822414400812f02aa240c3ab8779117e243c41f82a90625508e02784fd071915562e285548a33171c28c451b8b8e146a217c5c9085d10d62e484348867172421943f586ca0fd21fcc36507f10fce1b283f289530d9c25445dd8b8617722edc5c30bb54bf627492fca8270da4a095407837a501a9fbc35127ed4d5e2e693568bdf172c2f753d98b964f629e9c1cf27a54ed62e793b4a7970d449e553d786de4f5a9ccc65327314ece34c93b2a72b0db49ca539d8dfe4e729bfc36d26fd4d960e09364a7130db49c447e586c61f92438c36910e14d6e1b4935aa6b30d549ac53318b564cc2132c35504c909ae1aa826a88a31744228438b86d20e2a1c4c369071115ae2e6856a870f0da41c3438d86d20e321c2c3690709102e1b6840a880b0db4202440386da100a994c1d32651112e2e8844a88931744224444f8ba2113a171c35305c50b9e1a982e685d30d4c17444c186de1302197c351065d0ca61a88328864f0d4419341fd839e07f20ffc1cf03fd0a360e9828c8523074c14844c986de1322261c36f098507de0e781f6876f0dac1db45298b9e14a2293c5cf0a4d14962e7852485c30d4c17042e586a60b92993c0bb264d0a560e98294851f074c147429383a60a4a11fc1d1047d0ee61b583b8876b0dac1da43b186d60ec21d9c36b0765101e1b6840688130db420444c786de131a290c5cf0a41148e2e785228bd7172c2f545738b9a15ca2b7c5cd0add15b62e6856c8ae317342b8532186da4c822f4c5cb0bd1179e2e585e68bdb172c2f6540f86d6503aa04c301281107760e681dca6bb173c9ae418183a606029b3c35326cd508636586eaa83f019c0fd426783ee07f43268266901b20340c9541d8aea13faa0dc0df01b24ed49cd48a79192229a41cc8f5107150661198326a82f04e40bb541580ce50340fd54138c6a0e32a08c7bd04c206c2a07c06f0ca60ee2a06c0bf017600c21bfc36106fd502e308802503f550261a9871d021e0b92a03c5c30fa61772a02c5ad0bd54e462379390a633050498c5403a806134427584e72141500ea0184df09b6428aa01d0c109e64a82262c36f0989500608893dea7ff06d419a812f02a94ff6317868aa7d31f2c29c858f27d24fee0db88cb27f30554404c85510114fde3b183288bc3170c2f053f58a7214bc5f553f38c921a2a9f8d2a9219213bc97953ef8d8e1b1430f53ed86a6043c17053eb918623ce47a88f2a7d3170c0db858f0bb94f9e3248686a7cb42a495584d32549131637f84c4a7c70dbc1b48504a7c304dc0548176a7bf173c39183a70a4d4f760e18128898b03a426253db8b96070c3ec85ea86570d4419553d9838617aa416c84910594f5e06f84c6a7ab4f449e9c06303f94f46328864d0f794f3e1198328a79b0dbc06f84c4a7971d8c19553698fae4da29e4c36f09894f1e08782e683f3073c32481f8865b0d4419653c586a21d8c19653c3827205f29e0c7c10e0a1de2134c35504d14efe3128666845b0724040822ca77b0994367c6d30d9e187a9ddc50d0a850dee1b0837a8bdf122c3ef85eea527107420d841125254ee6611827115914ede3d4879f0e9d4ed60888524a7670724042823090bf22f442f41dd8c72)) (q (ReplayFast.packedGroup 6 0x578e045823eabc3020405055df86a20d54aeec6ab012e08faaeccdc106a60d54aec860300c607faaedd4a30cc957667238dc106a60d54aec807b03ed57660318dc0abaf1a641fb4215842a4e7a614c27118515756547827315ad574e1ce83672ba31fac4345533aa664c2c659845b1589573e1a983551f3f194c03781fe9d933b24ae78fa50e5e3e7aae7c7350e623eca764cec91daa1cb476d55cd8cfa1d1aae5c69f26fd572600f80acab8f020c40d87f30149571621b9350ab8718f41cc55c18ab24dfaad2c065076d50a61f194289ccf0d441a98e4f81d21bfc14a4e4b8d3e1ae2723c047071137f631795a48ee31dc435c4dc19c8e37047258dfd049e393c15d8e669c8f399c1a983512a22391c7258dfd049e0a8c72755bf82e256b604680ac9c9756b472555bd82e24bfaaddc07b2b6956e631a95a2ab6f1e2c1a755b5808e56ce31a8388ab630f0431e93beab5f191c1db55ad86a20d4ca888dc1057a399aad5c35106a60a3c146860700324d0aad4d59d0609569e02395a587c60e22ad1c047071956863d387b50e95567e0d4819b025156763d387b50e8d392e7238299054a392c0928dc0ab370d4c1aa959980c607daa62c4892989565e1a093a8ab2b1d5c4695593866e0424389828305da0b3c9d49591906a212aa3dd47b2621563e30783b52b1556360e881cf04c9562e25e8528a94f1bf4a5355898e220a0c17882ccab0f420c91882bd2219561617c8705246153be018940d29dd560e04e81b302ad56060e181110bd61e84293557f83324d2aabec6a10d7155ee0cf8572914b15ec3aa87c5036e525c1a2950a913f02cc452889f110a22fc21987932ac155e61e693beaaef05143b6856eaaeb1f543a5550d8f8a5432ab9c7dd0e9555c62d7956f8fba50eaab6c12f2ad71d5c189556986924f12ab3c72505d155962bc83eb08ae4b32ab1c7dd09224d4aab0c1bb08ee1782168c71302120b42421c8391085557e2ce945caabb18b41bf555ba8221dfaa2ec33d28b955662bd8d08aaaf1d5ca0a5555823614a2aa9c75528295546387873aaa9f04d40bb40e381ce038c0d8548d97623004a468b1eaa9b16442c9857916f5552e2568520aa930f84a2955478b22164c2c58b72aa8b07042d785e8aa87550c582845715cd550e238845b1a6d55061a881390361534606086c929a154fe09c832caa7b54f4a9f8cdb08ce32daa9fc46108f234e2a9ecb0915ce117c564532f8f3e1d9c3b5932f0c3d54ee690846515e154e636a80c3089d53fe08494feaa6f54444db553590822132a99c45708e211a455e53cb82724f2aa98c2ed15551a3e0988583275d1a3634686030d1d52ee09c94baaa5f0424389819310760b3aa96c0bf03e209a2a95c0f9020200c2a94c4ad0a495466a8c813f0519549e1299448aa4b1244a80c6d52a01548e1319521834e0ba2a8cc1812a320a3aa8fc0ff02f554763aa877aaa3753c40aa55198dfa15baa8bc8851189545617087210525544e1419370aa130424a84551181ba0a32a87c11b0a4d54362ee950ba8221de2a84c5c70e260a0c167883d0f39541e05980b1187550563e29414aa0b5034134550386de0db42b65501818609a2a7fc713059d4f3e038807526664f3c01854fd8e1603cc86654fb90162222a7cc13f036153de3cf87a30ae253d60d0934aa9e7516c0ab54f1900e2112a2ec12f0eae51740ab48018b2a2002a77c235269953b608893aaa9d706842b854e983ce099413187b129cf069c17354e5895a4d72a71c2332867030ca1954e1814204b63fa886081df03bc09654df8fce2162a6ec13501ee05eaa44c1c12911536e0259412a9b3010c0308030a9af49ec84b84f324955356a0885dca9a721240988755032614442aa54bd847252f2a68c3a5089d533e1d083e6a99b06fc0be54cb91662302a64c157298f201c42854c58fbe4d4aa61c1bf02ed53063d59460a97f03dc0bb54bd850a00c2a21c7d9288552ee11993c4a91704bca4554b9826a04dc01854b78222149aa45c33d291552d64598880a96703fc09454b18eae0cdc3bd54af8fb217aaa56c1bf278552ae38f87bca9530fac3618430a94f1be43de54a5837e05eaa51c7e7102952869908450a93f214446385e0a92704e4a49549d80720292a4dc4ad0ade1ea42925499846651840d093c4a92f16543e285dea92b08cc3cf87a3065a0684a30549384665246a30948f8f560cb2a46c12f29171d5c18a54898fbe17b244dc5cf1135521e3bd948591c62132437c86f1189520e07e80f7006152060f382e7034e4d62408c0a50fea2042a3fc071006151f625693b4a8f7207443054798b4617aaa3bc75b07d6155aa3ad33505cd51ce05c8432a8e31db42b9412d825a0552a37c6b30c3d51b62b98571095a16faa35c53128d30e4438994678212146aa32c10f05c9518e3b3813d05160cbaa30c2332699517e9c5880ca8bb1deca2dc8091215516605781b0a8af018c0fd5415a82a177aa2ac64903f5514e31a8384a8a307049a9544f827615c2a26c653076d512e4248908a89306fc07f8178a88f05143b68570a88b1ec429347fb8ff62142a21c5b1287551069bb85dea87f043c094543d82ae4e342ef53d5808a4f52a1dc1c10bd550e6030807ca86f04c43aa849b0aa91fde43f87f6a86b1b2c9a654338daa4d32a18c047285f019403e542d8c92) (q (ReplayFast.packedGroup 6 0x5a1c79784db007218a4b4288571f463b6407e85b6ad0f18d4a115685882a0e0224ed6671f262f5424e84a12d07172c2e68d450f4a1ecc7d187470a66351ab40d64f1f6e59647b3808317aa1e943d985cd0996040427e84f91e5e3e4c7d18747082a00e4314838110ae3b642508d090b9617342998d049db317442e78bd50a1a3d34a078e65038e59647b383650fc6014c9d283b30c0601ec09293431db20acc71e564f9f6e59fcb40836f2c9d5a06b3f8f930a0a2f5431a8fa30a1a391c1eb8f4cacff026cb3ec5cb033a06942e685b72caa05da73fc63519330f84723426f9f6e09bc73f8c992cf759f46fa4c99acf659647b384171f6e020c64c8f2f0c5213b4b3888610fea02940a782491e0d59ee01a80391bea3cbc64cd6591ece105c5ea8b7b1f26152c3d285cb0f6617347d187471a0a17342998d0896f713ecb33426facb23d9c7db8b7b2cb23d9c127826f006e38f25bdc22b0aea3edc04d87ad0f4a172c0ce81a50b9a3c1c196817d0f1a053c3b98c9916f60c242a58ea72cea3e4a137c4172cf6093c7c98e3d0a9618ac137567d857a0aec71e824f1e0d59ee2e785cd06de4e74753824f054e38f2355c5cd0ba2025c355840aac9f173c2e6939d09f23a9c1548df4816f173c2e8964e816b02d405b87e2acf323ac3865677a90a1ddab3ac5cf0b9a598ab39c03f28f60e02b38c41f070159be36c8492acdb06ac0ce84fd0251597e2e785cd19f615ec681565d8a82596e455885897d311945754bd5acba17442e5965b1f02123c2e78be900f609dc5ea4be98b9e2fa4b2e85d10b96596c7c0848f00f609dc5e34be9acba17442e5965b1f02123c2e785cd00f659647b383eb04ee2fa2b2ec5d10b9e17345688adf15ea0facb2c8f66acb7172c2e785d12cb62bdc568845715bd596e2e785d12cb611942388ce2acb7172c2e785d11a4a116c67e4185830a1782b29c1bd0fa61d542bd83412b2e52143bc4d85acb6369c6d98db909ce1cb46c2565181be13226c2d6530c4a597cb2888df10be0dfc01f965d1af6362cb3082af04423612b2fc2012cbe362c15c8d7b2cd718dc9cf565b9aea36e415d82bd2cb6362ab34c2012cc1599e2e785cd2ccb037c261566386de4e72b30c6372709597e12782111af536566ca940f1af9597601f965b849e35eab2cc5cd0ba2595e34f8402acab172c2e6878b0b69594e2e785d107760f04b268d94aca318942e785d12b623654a078d7d0c7e199cb27c3bb2c9b01941d9564b8f8a1dfab24c76d028a0cb2b23c1cf039a08a2a26c06f28995916243844e91ff170c2c6870311fe590e9f5873aac831f6c3a7563f85fa0b9ab1ed4df0cc958ee1e686250e6a0834333563980ba078a3b8c6d90ee1582604184172c1121064208312ac6f191c1da563586ce0036006839c84df1a6404083f910f220b43fa881d045e02841379310ac671cb429f56318ec215aab17c69f080d58b630681faac571aac2045629a9464c42b13c5b5027616fab12c5b50b7e588e09d8572ac430b4c0fe561f85a60a42b0ec1110a4555563939554ac3718143018437076a586600f8406ac2f01941dc561584720504193560f84064c42af1c55927ad56ae1628d80ab3f089c0944e918f9a0d746f0873a9d0339c412c8dc09b9337146b88dc89c7f1fa44254dc99c7e372415e8ea89c7f0a9c1528df69c1f035c37a84a89c0b0a7c6bf4de190a623ea6e2cd711c0a37846e28dbb0542383a64ccc99193615f45a24dc59ae237140928e089bc3094c6bb4dc59d2238126b8cdc51ae235dc1a883532a22094c71f8dbb0576383a6b8cdc51bc258441288d711b020884ad54e67a672078a6b8c2b51ae1378671f82511b6937166e2862d1b9b18ac7984dc59d025844b078dc51b6a583cb088e811b8a0af46b84dc59b8a0af415b82531e1137161a883531be20a3c7338de12b3e37dc26d8dc106aa1854af18dc51b9a1414101825917262a4c33f827d18813736303860f1b9a00fc6e082032622206c42f837f0776089c345559f85d6567aaecc62f2bb158461a883532a21578e1a883552bc53a061a883532a22583c7338e811bc258442678de6ac2300fcb08837f10c2584e40e8854ac230f346f34f698032009c0564e81ac1e00fc6e0863f1cce0d441a98355057a0a3414780cf004e1bb430a823f1b6a3a047ca84dd10aa0d846e081c71026225446684a90d321524ae58f68ac1f0d441a995111e62583615e8dd2ac1710dc1ed8490ac13152c1fc56078c7a0f14b02c6dd0cc9580e31e8664abef1bac36e80cb15c93a161a883552bf937066e095f71d0958060b880acabff02040418e712bbe3c4aafec2550d4208faafdc6e72bf31e2c72555f786a60d5410f81f8abb31b9c3424e859b82576474255f58d324f949d955f391b608c2af8c72f2b61576610b959a9d0b576474295efabde189c3128e12abdf3cac3168e389d0b57647428dc0abdb183435c55eb8c2a1ae214ac35106a6037414a55e58d3e4e22742d5e51d0a384c74582992bda3aca742d5e51d0a381474895ed1c113a4614e8e3e9d0b3a1474882992bd557b610d959aabd73b6c10d95a89d2357947544e85807e5794ae782a705663a147488ea5078256a410093111036205442f87e706fe1c1cad855a986a656a2af4c2a71d15579e0ba80acabcb0d441a98355051e0a34307802103fd) (ReplayFast.packedGroup 6 0x5a1c7b68f350106189420a8f938d6a04b62e585cd0b6a16ec2658149070204b40524eb7800a17e47b68f93082a3ada7c9d6871e693ade041826f0c4a3d147c38eb71f03032ca704f679ece21627a2c5cb0ba2124a79ccaef1602126c57c4efd8c4e4c42766c85d115a4eea75bc37d1d3b0f341e58f749d2f13e4b334e898d322332701ce0304dd39b631f863d1c7f37fca078e1c9c07334c6a3c415079a0df2669cf251eba3ea47c584db2d0931d6096837c8bf300146ee85f918ea377c2138ddf04de1edc3d285d12bed31d66f58c751bae09bc20a83c119a61cb46fd4cd39bae00e4137862506fa21643f38b610b961744b37866098eb31d41f08cb78b9617442474c759bbe104421385cb0b9e17446718ce71bd614346f2852b09ee33822fccddb0bf20014b3f826f1bb602dc6ee8415007218942e885cf281e370c5b084cb070221643f3820b1bf6199c3968dea8bf312746eb4005813606740d280051bde37740bc85f896c3173c2e8863f0c7a370ca078dda8bf3105c6fd826f0f4a172c3d98deb0e8e1cb465b83d396c215f468741c796a215f466b4005800a071c1e985f9082e2dec3d287b30b9a1d1c63a8cd31c06152c2668d469c073e642718cf699a7172c65b8d0f01fe15f45b04cb78b9a342263ac4170b9a3e2c2a58d088bf309bc09285f90e5e1cb476645f99f521cd476f43d384de3db42fc83d30e5a3d722fcc7a50f661d1a1e9cf6d16f63d6426b826f1eba2dec7ac85f907a62da41e3849d1e712da62e585cd19a6335c660857d01fe2d421e9c5cb0b9e17341e98f390a1a355c6ad85791a0117e67ae85cb1eae10742ea8d0e8bb3173c2e8863f0c7a3964a078f388baf53ec218454f8bf617dcb1a454d8b9e174431f863d1caa503c7884397a6720792009c3651f02035c00941c7800a09bc3d285cf0f6617443a383971e2e3cd479284e30e5a153472a854f0a96071c79083bb078e2094788860f0761153e72a81ab0b9e1ecc2e68d47149a13fc9ce8e8f05d2049463a82c51d6d071e31f81c70e5a188c1b2854b1e42599c4128b690dda181c46787e70cce0804103854e8a9b3cd4792872d09c6188c1b285cf0b9a1744a078f110c7a0f1c216854d0a963c841b7939d2cce20947478b690dda181c0e588cf0fce199c10082a70a9f4e1470b454d8356173c3d985cd1a8e293427f939d104a183c092807b05ca4f4a289c54f0a9a4f1a216c5cb0b9e17042e685d1196e335c6698ccb085a10ac2ec85d70a9e153428a8513278d0e5e3d987a50e8e00141378e3f072e1cbc39681251d990e5e01c86251c0659c442c87e70bf20e5a728c5cf0ba2397ca078f449c7f09bc71f863f0c7a1ac271fc26f1f5200e43128e032ce221643f387b30f4a1d1c1cb8735024a3b7a701c4ed09c23ea22fcc0390c4a172c2e685f90c7e18f43588e0309da13fcb388d471a9621742bd96789c0700e42e785cd0ba20dbc9ce9667099659c442e88eb0e1a1dcc701940f1dce3a5412782a71c39380e7288e49049e0a9c6ff46b18b9e1744735940f1ea10e5e20f80390c4a0d842e785cd072e3db47d484e12ce2215c9a386b11c060dbc9ce96671d5a072c4668d0916d3172c2e883f11a6e15f407f8b689c07173427f8f990a96351a412c5cf0b9a5942358c5cf0b9a17ec37696092ca23e621cbc0390c4a1eb43d285cb0b9a13b4b38885710ba23ac02984ff1a8e352c2bd857d0e1a35445b886ed0de21bbc3c6834b1e5e3a72029c4ed0c4a0d842e785cd06de4e7406f84c90dda181c3868773072e014c0e282a7119a3a5c7448699049239b21cbc04d26860804abc824f1df9014e31283611c42381c70881cb119a1a641248e02800b09bc2e785cd1ec23ec4311839700a6132c0028e3f1e5210541c088590fce1ac47c7836f273a037c7518f9d09921cb4abc860704020a9c4128e368d633d8402986b11c7f09bc7d887a50f662dec7c787471f3a1cb47c984a18b9e17342e88d571a520fac680400589960e5c000800500723ca45bd849d1f1e3e747a486ef0a1a0f1cae940539f623d84b338f8f00a600cc01c80371e5238dc31c838b07c238fc7ce40539f62599c7c786ef04de188c7b080831f463eb479484db082a173c2e685d119de33c4670838109420fc402988569f5b013ca094e3f89a238fa7d1c1c5039238dc7a6c2451cf50e5e2e785d10c7e18f4730940f1e91014e9a3836507ee1f8c4668053072e3d3271fcf7b0b9e174424e8e3f1e913e4e286849d1e913e062a58e0e9ecf1f9c3304f4d8c764e947a44f2f81ba0a4a783c3cd1f393b66110938491ab17342e893948e6f1cdc47988d49d4f4d1444a8367094a17e41f583989c7f14342138d1887370174320839a9c7b38fc1ae40138fd6004a6d9c2172c7d2f5603293a4893b173c2e8849c84df09bc6d985cb0b9a3edc5ea8fad1d4e05c42dd82510f1638f415c8f069d4f59ec7db4bd584de36ccb2c8f670b9617445ea8f2f0c6a4d6c7d183e107ae3e047a68df5881e17542138ce697ab15d45ea826f1b660dc41288e3d1f6e0a9c753967509fd2f562e785cd17aa3e4c1b7939d2cce3a9c6fa82a91f6d2f561378db30b9617347db8bd51f5a16dcb2a81711e0e0aec6fa4bd59f6e59647b38bd50a96135cb41449d80ca0f5c1d9426facb23d9c04185cb0b9a3edc1378fad2c9e5a04b338f93093a)))) (q (q (ReplayFast.packedGroup 6 0x15442498ad119fa1b640dd866103261ccc46b4b4b885a3954b2c8e5911a2173c2e68df51afa2d2c73084e11cae3974286854b1a79395e2e785cd0cae0dbc9ce96671c92393672680089beb10b472a88d10cae596472c85cf0b9a001420a8da71bea3974728c36f273a3924726c2a91cd537d62868cee969710b472a862511a20e3c32b83e7078e36142e585cd0ba2124c2db86d902e200246d3803d06fe21643f384a19c8a1982216d6591cb223443d287b30cae12846be8b4b1cc21d1c722842d29b52d2eb2c8e591bea2342250d6591cb223442508df51cc1128632b800501da026cb2c8e5911a21e943d9967d0e8e3914216c4f71c9a12820e3c8d1078e369c07687a50b96173c0ce81a50f66173432b8e511cc210b472c88d51afa05e40a68b49169a2d2c2998747038d394646883c70f4a173c3d986570e8e39146608ccb09ee39362868e5c885b23447308e6b078e1e943d986570e5a1d1c2164df58b9617441f08df51cb53916735872d1cbd38fe031821b1b170b4cb10860f1b15377e11995689b8f11645ec4da79b4e371c79a84eb1e49371e27984e91f51369e26595b89b47173c2e88e3e9b2b03740814d8b851e0c5c13348d19b16184c308860d1b0a1e942e787b30ba2195c35886231b4e368ca07849d00ca35a472887471caa0eec1ed872d09ce396c6ca8ddf01da17e44688dff054e371a6efc6b10b9e17340048505273a0aa46e34d958b961744a9d8d4a91a30d8400285f9001236546ff804301ba23440e2803f006239641bf808b10ae3a247224da78b9e173437786f11b4e4e746e34da39bbe387435882bd1cae362c307865700120a9c1598dc71b460b4c9944ddf9cae362c30182172709362e32b8bd51b16371c6ef8da31c9a38742fc82b50d6139366c58dc71bbe368c15986b09c071374b424d8b97aa395c03181ab0f660a046c58da305ca07f410b82991c39362e6c582a90d61362e32b8d8a9b0b195c31d863f0c7a2f546c280091c06371c72681251b45380e31d863f0c7a377c6d18e6d0d61377e5ea8e029b0b18fc31e863b1cae377c6c28217270a181c35882b505760aa46d18e771b8d377e15282b11b8e377c6d14e4d8cae0a6414d8e4c9cef1edc0d78e571dce0b4c148828f00420c5c9a681fe9b8f173c2e88dc69cdb195c15982b51c9b17e46c24e039cae377e10d8ddd80c658826e3ce95281e39226d3c5cf0ba23974a078f409b47173c2e88ebd281e39326cac5cf0ba236526c5c125001136162e785d11cd935d60e48259119100367539345001935a62e785d12c99355e2868d5699a736146c84829842209ba004c00504de35d4004882896c30b4c1474009877600246eb88fd8c6a4d6a414c0051aea09bc2fc88fd1bae36fc01f8dfb10521734ae58ddd0c4e2d841be837f0826132c6f79655057237425b0c5cd2b9637741b28627038a2d8466948fd9cfe37ec41485cd000a35d4ae58ddd06ca09bc2fc8dbf0c4e07145b08ddf11fa233c3f38d4f8c4e0844b0248fd8b9a00146ba95cb11fa3772669c857119a23f634c824b1b8d23462e685d1011a102a414c5cf0b9a1bbc3788de52cc6372a2fcc2510bf11dce1e383c11e4917e62fc80051aea3614b438d908ccf0a4419745f9800a17e41288d748bf317e412787ad0f4a1e3440886670b9a09446c28d911b1636e45bd87731b46152c68546678cce20461288dac8ccf17e4209824f04de1eb43d287b30b9a1e341288d911b1636e45bd87731b46369c3a3854b0e5a35a22fcd65904a236622a6c1730b7504b6110939e816f1c1c6a74009816e0f046ed4007abb64c42002d659000a17e4003826f0bb2206c42f80092d0e00dc3138e972caa04b47018f6d05723bb2096cf3505723b92004d687006e09bc3138e970996002436c82110bb2206c40a885f0fce334c096854d1e6a1cb43314009ad0e00dc3138e97001204b44308601903a176601b8854825b0dfc1e68cd2801300dc31385cb0ba2153479a8f2504221cb498888150fce199c1dd83cf091a3c72003c0050bf23a5c137812d000e002401c96871e2e3c8470b854d049e3b9440885d909963cd479286230dde1cb41228e750d3257d430088eb06761c32408d68710223cd22ecce972d0e3c8413785cb0ba2124c78e86dd0196173c2e68f38825b00142fc968704de3adc3118e9701361eb40d781a5025a176478b8f211c2e15341b286ef009a093c31b8ee5048a02641968e7503921a64afa88d1061220a474788c901ba23f41468259268607b472a45d98b9617442ec841b082a124c7ab45d98bb209bc3118e971c56388426d80831e8a0e047c08e268bb309bc311824f048a39dc7c583810bb221843fa8f450142032c7794f8b9d2e136c2738f8a9eb3109c1cd45d984de188c1c088610fea176273bc083010239da2ecc33f014904b600286d91d6e17e4137812d102210547108637009a3a5c7ac84db0bb2188c7ae93430e5a0f34100866329be0dfa408c6d92d0e09bc3118e971e2e3c8470b854d06ca1bbc0268637048a39d40e48699119a3c949a188d90e5a0804331412d800a17e4b43826f1d6e188c74b812d1e2e3c8470b854d0dde020c1b285cb0b9a091435a8e750b76072434c8149102104b6002826f1d6e188c7c98e21048a1ad473b808102593e4e002826f1d6e188c0418f929d6f17e4002826f1d6e) (ReplayFast.packedGroup 6 0x79c114550993ce1b74468c8d12a125a8c8b249e793ce454482982a921f95a963bb87970e75525e471964a91cb1964a4b46df8dbe23943a056a385520af48824823904658e2b50c7c50b1a1772b4fc1950add5a7636a969b8f4654bab4cc59506864ddab4bc5b30f195a565a5929ead23164cb4856938fa65a46a208ef2aa13234482b50518eb6542246ac8d520a15a3e2d18570ad1b0cfca9d568b8b2e1dfab44c0e503614da69b4884cad0b0cfc9bb5683828a04f4263568191b24ce4b1c567f82360b9a733ce671025060e01f8182acfb06ec29e85e1266f4cdc06656398c8258e26a4c0e51a9159ee0da967986864ea2b38c8b31099547607184c6830751ec0f6415b826253cca8e415982b2060c0ad566f80764c42b33c45326a559564808776aca3165479c938d02b520063e28800ac9f13e4ade564598022c7c97c8be2ac87503c9cd8262ac7f0ed405f8262ac77569c03786d51af958d617a8ba4ac13084c10490e6aba72f6cae98bf8ac0b01ac0fe55f785da2e92afac1210361414689f9051055243eaaedc145065d574e22b8bccab4f01bc0fd559b97fe1c1460054ef817653ba572cae51606115c56b4d6b8e0a590c2f040b78e0a02da6a4c31905252df65be8d4925f235aa401c83310054fa6079813127d1563e3d187b10e9d562e3e087050e7555b60658fd0a677457410590e290d7221c47c41e3a676078a411c82310d61f9289bc3bf226d554e0908526aa7706f4a6f42d1909e20e4168552f8922543e0e19352a9fb05cca1d486f90de1782a7dc857268a0e72a4bc7c9292d53e62429352a9df022c13154e18722146a47bc1bd0a7a537a473c8e711ed4ddea0393771de5537e3e9949f1de553463d194bb8f621d1a39fc1e71f45029e388873e8147029c00180a2a9530f740329636a7d74fac2f054978e221b7c39f88e591e62392473c8e70dbd524e38282f9240551de21c9388a86f01941da541381ca0a42226c13501d5059e0e7816683974e6c22640138396004a9eac3652be94e76ac694eea663171ca97532f8f564cba48bc61b122d0ea638f83a89c0700f47014d478072351a47fc7c111fd4c2e2bd9552913f118444f52f98b3653f2400c33b10012446acd8910921b0d544864da78c86369a379c0e50de5071e2be81c6a5cf00e4b4252c98c7e58ea95fc0392ce1453605c94a8a0ef0d1ca494fb7826651da75ec583286d07b63168ebc822f045c0f64fa3821e58fa7c9c6c92c893e2e38f958a9f03012c6fe4f6d867a55b27a0c34929753ce60db94969e4b1f6447648c983922322779c7d325f13b9e07685f89dcb121ca684e658b9a4cc2005c00b1cc93af601f837c9d6f2f0c2328bca9d4f15642044e95809a3a3e0b981028753187430d811900620ea42934e8981b2040a73bc0bd089539b6393950e9cd7190c32287bc9cbf18c4ad348ff8a7223fa72ac5a91ca9397638882ce9cb70d1c11996489cb3022c043934c9caf177ca8b84329cab12b4728c13b0add39360e085e89c9301b41d94e45833e065c0bc4dff80420454ac74df58d46102a6d3c69b0c5e187a6bec64b076932be03481b097bb4c2c5ee8ad508c2339a5eec47708ba2b325bacb7508ee11d42348ad696eb2dd4581846b15a92dd623c846d1a1907b60f682e696d302cc232842e886b02e4361843496b32d6483a829f20a92d6615b82a122012d2e5a583c1077a4b9a5a5d2c907964afa4f3c9e7054a0af48f449e7a17e0a9c83848d591aa0a9c15290b091ab41bc15e91e291a323448fa82bd20ed234615382a5219d1cce11293d4840b370410382051da918ce9cf86332b511bce0d281a30d9b529c14940d18a6603422a8c2830581153e85d914d057a4b92250c6cd0c3d10b604a8561081110ae3ea874688531734a7c41c78262071a1b1c1b702a9071e0db815681a31f2caa840b5857a0aa4703405b8b9e17342c9857d19f5015e2e585cf0b9a2d645ba857916ed014e5ee853317c1003e03d8cca801b085c03e400b9cbe234432b83c70016003472a81c70b9e17342e88005001235f45bd88d51cba39642868caf198a0fac651400d801623441e38d850f4a1ecc32b8625001a003c2fc80091bfe07140298e5d2cce3a5c2658e610e8e39145b4405386c61434267837f10ae4d1444a854f119a1bbc735400f8cae0034312800b11a20f1c1b18d850b96173c2e085d11b4e0dfc42b886110ba4d1444a87fd115a003c02980571cba14341b384a513ce32bc663839d0de61d6405a805b078e03d49dd8733026206dc0c987e911ae22fc21485de80af173c2e68e5080a7173c2e680d301a23974b318e48801f23441e3800b0b96173c2e6800f198a331c2bc8ca2801f15d446880ed06e2143472e85091cad002e46883c70b9e173432b9659085a39543128b4b0996002c1b7939d1c9200341bf885710ba216447587e71c9a361474b8e611cd63914029400d807a00fc2fc8dfe80172d2c265842d1caa189446883c71b0a3974286800b112e1fac432885d073a00041bf400b9cba23442868b4b099610b472a8625071e195c1f396591cb20f1c6c285cb0ba2002c24986d9001a2364250400b91a20e3c32b842d07ce14345a584cb1caa1894b2c8e59078e0d8c6c285cb0b9e17042e8837910ae21649a293470fce0e741cc854f001e002c02d8057085623341fc86f30eb2)) (q (ReplayFast.packedGroup 6 0x5e96238846519d55e8e3e99690986309c461857a18d6a3162599c271166531761388c5ca84f509c066579f8a6614e4624947d18815e7603d9794af375a54530c27314c15e6607484c691072b2454e8ae7160a2bec3e98882af2f09c4606c2ed18195e563709742aa630be4a985787aa662f7455d4aa9af0e2aa2bc9c7c51cad5e46382870715e55e3e41a94fe94db0d0419f8a6c937709c44dd578d803a00ac0564c078e22301abc5c27113395e261398946981709c4605578784e62a22617c47108f62c2e1388c2e953f2a7c1398b0aaf0b1214a87577184fa5dc2bc1c7a30f6214d462481c320a352dc21e9352952b09cc5458a89152a414454b5777887a2be6a5b8af8a6034c04563574998922be657c8a9498a7314cba44c4984e23122629c27d18a5312613e8c48ae935ddc5814af984e62be2b87c2710a7214f4ba4970f18315dfebbf8ac50a7614d4bc0caed2e1e2bdabbfc5330a7a14e4560970f157d312ebbe977f18aa312c1388c2298ab09c462a4c4b8a6e14c41388c4aaeff1ec4564894b160a253429893ef0a6e2bec3a08af0aefb3164bbe827d18a614f4bb84c5384e2314abbed77d160614f4563577daeee14f4980c27315193166bbe930104e23162bbed30116115deeb4a8a68aef32b8c562839115ed5dde1398a98ae031ec4b8084a0aeeb006c01480acaebf1ec448b82e52ebe4fbabb9cc1f04e22b12ae4c0152b915dc61388c20ae7f2c14586859514d55cf6b9e973f13c211a44ff576f8782580abb6d21924760f04906576b878241f2b44c7b90f6e0384b445769847202623e8c7d106b95d56172821b05d121be049975487a321bc1e857678f9a0d72bb2c7b12df214949f784bd07515d8e8f4829f22a11f2688e91cd054e49c236fc6590f921b7abb0d00324c61054925575f805e0a4abaec64b07715d6ebad8572aea752f4ba99754aeb715c425a85beaeb3050404c44b78f561ec425b8700aeaf12c429251b7a36e09648c757558d4a08faba9c02705255d4632583b0ae83180cba0574fa40641ec15491bc993701bc6be4917822e245a5a2c333067e0d045a24b3f8666326c1a28b3eae8f5d1cba2d7452e9e14cc4f45747ae8e2952ba7c53d2e895d3617c8c66ae971f343e88cdaae9314f42998c1a8aa306d42a85747948214c44fb5745947614d44f857438c5e5c12ba0c6050dad5cfe22e845713b95cf65068a1f08aa27c2b9dc59d0b123412a49c3412925531e0da833f2d2a531c0a85739867e0d045c34805910a2012a64c1b5067e5324b4a4b41867e0ccc5a04b85970a09ccb9bc33f06822cd25c2c33f06822e12b91c7b90f561edc3d19722aa2f1a8c20354e1867e256a441c1bd2a2d06161c88433110621fc45188bf030a5382b9ac7b90f6e5cce04480870361592eb258a7908ae29dab98c015002e0312b97c0e506320a32b96c06907695cae14194feae53164c5e2572797f614c45f75553a86e554ab92c64b286d5c8e9e881feaca306dcb285721909e5a52625cc4b2e1e310ab5ad6b510955c7e14982e8ae3b0da427f571badea1412b8cc4b701d55c5e0d0832ea6574caca15545b90860c3a401c7550b1204c4a2d4551825e1c1c079855110060542a91c1d1039e074ca915617ac2e0f9ab8ac7b1022e4d9c08d8d7d2dea14a2b89c5911cad545e22e83912a2e1782b88c6430d11545ea8b9472ae1f1b1c36487b10e820444b7c852727de008c1da5695836a0cfc1ae4b4b96965a52b60c58d2d815a1617c9684ae1b183c30a86d6a8b70554a2d93c0ae17080c8315709895e1492b67c59b2d9d5b6e3e096da8e731f243828738adb706dcb6d5707839e074c17156db868a165438296db0bb9546e32186869edb3db419e812f2a355c163218684ae074e2c0aa570187425bb2250c6d109415bfe29985e12dde230ab7ec0f3013a3efab46c2ed2d195bee30f96f986de0dac29056f782360ba49ae96f583a60dbc37f861eaddf1c4c08487ab0f62228c41c96eeade70aec8af56f1855244029c1d38324754cee830820320ad464699d821123215bbe28c94ff09325af61408700a323080c8c848e7ad7a4bda39cc8e70e711d0625793b48e7b1d043c8873caddb12bc29056eb838617bab74c3032c815b9e3719352a88306f43e9859128820bdcacb56e18f8a5b82b72c0c503615b8e2c8834128824ea2b48c1bd067e5a42483c907121223cc443873b0e720f1ca3944f58e1603cc27a56e18b22176ab6fc7070e0a2f9ab6ec111286e149ab6dc8c3118223cc471873b2db31e5c9e056d799be1c1c66156d58e0e345a95cd2e125320f0495c56d39f6e52d6a5a914cada31d5409896cf8ef25b36a2d8154ad970fac92f56c98e0a1c2c62156c791c62202b62c75706215b0e47988e32d4b1c14b5256c186824ddab5fc72f25c15aee9179217078248225a5cb4b255e0f14945518bad76453c101918aad7b08448af56bb8422082c86f568b8f821c0cb4556b98b56513ab5bd54315b12a46548845715315ad63889594ad675acc616845b18715ace2328471184d4cde99b85dead631f2c2f047f78fee0332165c83505955abe013802101895ab60b989e6859720fc165825906215aae08d82e8aca30d14b28564b8ba611c475b54d5a9aa592ab54c7cb0e0a556e2ca8f39068a556a472c4750a7a2392b53c59315ad4fee9fd85dead47) (q (ReplayFast.packedGroup 6 0xbc4141879d107a211caa8ce5d0317062c189550d8f561edc3d881bf02720d1ca9f8177065608e407e80f729064ccca86954098a31c14138827d05f2594c59896db2f3e314262dc27d18b5543603380c11f465c34148547f94c229a26f0c1bb1bc151ce38185390b1a5432a25c5a5287550f63e383371f6e512ca15536991c650aa995d65118a9378604e8593287931762ce93688e7b378439e486b872214d4435955098af3784ac54c1f813a116c7ff4c0b83a2073412a4b2b95ce09c461d4aa998ba2c32435c86b28e52a5e1388c56908309cc54b4837908220da362d32b291515466058aa888eb1edc3d8979d0aa21b2436280ab015206fc23a82fd021e591c08b973f018a1824aa0975e88eb11d436281bf01521544bce86e304a25224bda96b688eb1b140df80a90156154436484752f3a5afcb87973504a25adcb44813528fd1b16bb2810f0d8a070c59546c5af3a5d9417e85510d921b1c362847518aa1acc03d943726b65c54bbb827105f2307c62385352ed95dde5628af72ef20be429a9218ae6b043c17e97352e7d5d96bce82512eca5ada603c2710f9a5544603873aae1f250c13889b0ad7f251413889b2981309c46044c5598aa2c12401c34510055a3e3dc87b72e6a5b922a8c4750f461544229950f18a534d654f93010e0a2d2a595d7352d1d2a5622d8d348aa311d462996bf288611d43d18c532f3a070cb5f88ed18b21ee4b4780750112021cb9a889b021e5d242a88c0b05e209f454a852f16552a560e187a326a601ecbb88387092210f4090976c8aa3070cb9a810f0112022cab487a311da316404d8a952a622aa45348b4115de154455b568f80ea02b254acc590f9a070c3dc87ab0d7602340458089010e5cd4b4795691136043ca988a94ad7f5e743d1847518a63164b5f80ab2e1e09f403d97712eee316462d87052f065dc2bd7c7050f8206e417c95971bc25542bc1c7a328a24d94248843d070e4b1c97b83c125555ddebc1849128a15c3eb5f87a308ea314c62c8a9f0e0a5c3c1a0943b02ea49eab5fc47518a6070cb5f8c590f7209f403a80ad0112021cb9a889b021e5d2460582f12eee14d403d9770aeef316462d87052eca48f2b5fcc5908ea314cb5f970f80f65b663d181c326a61ec498084910a6a5ddab5fcc590f9a2a7cb5f8a69170a2b5c2ce82f92ef6213c42688f311c65b64ac556bf98b22a7c35d97af0e0a0be436f54df856e42faa4fc27d1655316e1388c5a965709c46204a6ba45e1cb491849a5ad7e4b8a462caef04e62a4a3fcc69b0d7111d623a86c914d61f2cbce809b293e06ec61394df165602ac05481bf04a2269403d87f92e1e23142f049a5ac8e5adcb9f80cd016602c44d24b2b88ea527c53597b908ea1b24a4f8c27037629ac3e5809b0bc2231446587f910a6033436480b301622cac17c9694984f11c42328271184d537ea4f847514d6537cbdcc07b2e1f1accb8754df8d6a537abdac1632d11537e0dd87cb0bc2232c429976505d6537ab44c6c90f721edc03881212dc9537e0dd87ab29be5ee4b4457b38b222ca2626cc4d0e823112bcdc1bb04e25cdca6f5765808259f609381212cf95a260dd827129be565c1998c14acfb5cd4056549f88ea1b242e9979b08ea29acbb2967d08ea1b24bce949f015602a412881bf2c8e1edc3d896b700e2043ca328917018a5a24aa08292a93f29ac17c84750d6a516255cc1bd293e06f455c567d88ea1b242e9967d2f3701ecbc3567d88ea29acb3e97658a7a14cc03d86c90d8e1ec4b6e8ac0acfb11d4bce967cad2f0444bb2567d8d921b1c03d82eb0ba6123c35986b526b659f4a1b92b8acfb59f45655459837a5162b3ec1bd0682537a55cd4df2b2e0ccc55c545994da537a23aca6b0f965e7404d87b90f6e2524b4b964708ea5e6c05580a9037e4ccc617807b00e25dc4018967d026a5162bcdc475185e29ac17c84752f665e6c0dd8a6b0f96178446287f91196214c04d80cd01625a5459857b38ba65ed2bcdc07b08ea174c53597710cb25e74b53c49725c111d6bce96972c8e252423a80ab015206fc9998071290604a223ac5d32f6a11d417c8a6a88eb29acbcd84752d4e29a223ac4752f5d5e6e0de8a6b0f96178446588532ef606f453587cb0bc2232c429979aad2f29ac2e982eb05fa5ecc60597b50e2206ec3e597bd185e178446188f32b161cec383827d03761eac3d1827129be310462d83312d2d5ef6617827d2f7709c4b468b30af675ecc2e98b752f5d5a9eb539684af67174cbd997b505d61eac0de94df2f4e5ee619897b7849654fabd9ca6b0ba65eccbdac07b2ef95ece0de82fd15520bac3e585e111965ecc429977aaf67230c47980a72f631964bd7c07b26015eb613e827129be0ccc60957ab8d365ea635b861eaf4f537c19997a195162adab5bc22900c65c8a605c27d181529aebce8c590d8e1b244dd8a6b015602a40df96b72c8e5cfc128955aae7f1ec408b9465018a5b8eb448030ad6f316435a82eb18b21b2404d96510376541cbd28c5d18621f142c89336aca3174c5868ad92d6e06f43e996e2aab708a4599c07103fd29aebd08c590d92026cb9f8b330d92174c5358b0d0fa65adcb2882b52ab55cfe62c86c901365cfc599c1bb2a0e5e945998c5d0f8a165499b573f8ba62c34b9f81bd0fa6565c42888c72d6e177a4ddc9bb1299) (ReplayFast.packedGroup 6 0x326e7e6840d1f9530e661c8fc4989b574c626846f1b8d1fc644687f0992f1a649f288c899072efc17a8b9e98bb2f3c17a8ba098a313a482c4c4d9796118c5e14c4b810a575a624c4d309ca4bba61cd119082a446a618d40322be30be4819403099e4562613c62922c9305683e908b09b64212608c64d03f5302660484f309ba48da604d21309be482a603c5350a76289a5f5c643170f18bc3444b4b8a5e331a5a1cb8d04e62ef259ad63517fd2cbe58e8335175d2cae5df8bbb0a662ee257cd7270a6a14f45f54ab9977e2edc29c8bba954f074cb714a978dfe5e6248bc57d19e1241e66d82f518c92406b5d83cb078a481247dc7b90f6e130e07184c286c704c42be836291f318b40c148e58e220b320a8c80702a121f643e8419081e491243ed265081a4932435c0e90a0921061198139068e0cb241ec58528791ceeb66877a8e73037c38046df90fa230223acf39271e522a223d5290b75064609f975a830b061419b8343168506165c383351939045e3d1818503865b9c0c887b11f4607bc17e970728ca043c0c281c30d361e8c3dc87b712921b5c03a811711da5eac1448917017a06c409b81030251045e3d18c59030a1a6c0c887b11f4607bc36b818f2e92045cbc297710a6a5ebc62d4191830a070c3d196e7022e06140e1869b0f46316443581910d6e23b4a4f8707088e1b5c325807b2ee20e142488b4a888f1e8c62c8117030a070c2a8819111da527c3839785031e5dc4ba48535088e0bc413e8271180e304c47882832f1d111e3d18c59022e0614bc29771031e5d2429a84750aa2064435b89492a1a0d2460584a105e209f43e6827116625bbcb9041918e721e8c62d97852ee2063cba485352f5d063e0e187a30f62414208bc18503861e8cb73819105fa1ec4a3282811f4607bcb838117021e06140e1869b0f4631644a486d700ea5e1498086df2f42063c54f88ed2baa0e1c46283730e0e0be4909418f8f9a070c3dc87b70d761ec4382875706761ddc480883f0626063c09588d303621c3c2238af88dbf1ee43db828500620504a024191830a070c3d196e7030a070c34d87a308ea1eac3d88c5912921f342a887112a621b7c36b864b296e5d24084819111da2314383852f0e7623e447888fb114e20d4429851929fe126c14082832f4254341a4832b2ef605144204739ae821fe236fc7a3030a54c462c85510e221f340e1819111da231438397852db21b7c39d88fb10a6510cbbd46dfa602575423586bb26025b6436f41918f4606144a481c308ea1aec54f81912f425434b33873883231d5c19d81908e732a7c0c2953118b2154438887cd0d7620f4bbd97b10e7121ae0e1869b0f46190cba194f90dad061647286c90dc61ad4435890705fa06145538a972b0a2aa613896b2954f2394370890705fa0614364886b0dc6309c4ddc2f9245e48c4396922a830b239436489070f621acc34d86c705fa5194b7a935d2e0e21ac35a86bb137631545958c3115525e94a8393ef037616443e282870682505403d87970eae312c6418185192d241e43588e5120e0be435a8aa70f9a2a5c60487050e221ad454b86c90d7609c40dc9597187230b442585c9110656545978c2f18212a9e3648c2703761f2c35986b504e22a9c2998ab9185e2cd438283412b2e214442688c711c6177c3bb85910eae303a59ac9bd18992ae63e597371de6214446385df15725aa4bd94ab9966a5a446194aa784e21b2461386b52a765e6c1a08333185e3052483c8e510d61ad43648c5518622aa4bd281bb0b221f142ef88cb10a65e5cacb486b80f621aa441c34118ba5a52435c8e50d661ad437186c90d8e1a6c3d89787110621ac17e8fa32e2a326c17c9585242e2b2c57e839115d121ae44188e50d925e1c35986b50d7654c455c87cd160e2b8c54c8ac515aa2a9c38283410e2221ac483968b2f012ae6359977f0d925e1c35a87cb28b22ae4617c1bf0dc21eac1a381392a7e091411c96892d6d220e47286b30d6a1b24363869b0d764cac62582eb2a625c5444148e580f623946248c5318b25df417c8c2f18a134d620a921e9893239403d8c592efa0be49808b751892314a628c1bb2f5931260de97a691cb314c4a48c590d3611d43d888e505fa3e8ca328117050e5c1c0f782852f56187c6d386d70c6a01ec03a977d092e00c4ba98141017a02642218d3518b630bc38292e291cb316462989490d3611d42a8947f2a1a314436b864b185e01ec17887b118921aecbb888e52f75312629994b71891314623a894918a654342a88c5928fe0bc40dd869b0f621b446b58c5106921adc6058c2f0c3e53b43e596feaa1b1eaca86834703a254fa628cc5118b553b6a768c489ad7154462c947f18a60bc40dd8711129211d435d977d2ee211dc4728d6b18b60d24605950d2f7551fe2a8953100f651faa09c32d28260ca2a3fcc531292316423a86bb2efa4c0447289472a1a51fc5ba968cab1730c456c53eb8e825bea626c7b1182a26fc19993ef2a7614e46264e5d8a665eba6b5c7cb1ad521be2c885de8597212c41f818b059503463e5853327d60342423c2910c364cca41bc19f034e0264999479d8d4610e4201419198b21f34a98855105061e740c8818f106e397241ecc59153e1c1453687cd03861e8c42688e30bd615d43bf46a58f721edc352823f10de023c0d8479d8e22))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac7da45458fde397c79944ab89563b743f78f3308fe171c2e1889107ae3e9c7a78735117615146fec8ad10d122463f795b51e65222e31c838889571fbc7998047095637f47da44ab88fe12ac4459345112222b43f78f330b8e170c45d8f4f07ae3e9c2a084cb28a522ee2e485c72b85190e113807c89571fbc799804708fe17242e385c308a611f436c84ab1f6a18c41f182270d121a34321950d0242575cbd3968b1a491fbe7d3847f019e37e42e385c309d25974253477181060fd223fc47f2f863cca23fcfa7079e1dc21f9c5c50b8e034c25240cfab7e3ccc0278e65019e3dac1f987ef2f963ed43188fa708fe0eec1e188fd07163d3c6db84fb1176020c1128e41019600dc050447fab7e3cccbe58fb51cca033c7b583f3111617242e1847f1f02032c6db57cbab7e3ccc73280cf1ed60fcc44584ab8b92170c7d383cf0dba11f21f9c5c90b8a171c9a3889507e60fd42fd8011010612ac6db8f9709f6536a067d5bf1e665a1c06757c981be00c2be3c5c90b8a171c2e18d0519ca33ec43885e90742065c2914eab8fbe179a45dc6472b4a1a2c44cc71b27691dc672f8fb4819f3ebc73295bf1e66013c1b485c50b8e18d434f8871071a0eec26584fb1f2e167c2518e0f0dda3aac0e9861f0ee255dc06747718b8a171c2018cfb07561c8c29040cf8996033c7cb459f8b9217142e188971132223445d847d0ee2167a067c5c50b8e12942518e0f019e1bb41498eaa9dcb3b940184e65af8e39947b557c7ab7e3ccc20797c69ccb5f246db95bf1e6639941eb88fcaf9356fc799841d2f8f5a1c7d74e65ab7e3ccc02783690b8e170c229808d2f8e05c40ae86351f5a572c34f88fd2c5e03ec27d8e650ade551435c87a91dca148451c8030af8f56fc799804f01595f062e485c32f8d56febe08e410b92170cadf8db70836032cbe197c783da216c23f55bfaf865f04720862d0b92170cadf81ed2f022164446847f04f6060aadfc043083210347d795bf1ed5223e241888f102d5e062e485c32f015f06be097c584a236dabe0d7c12f870f247d357c1819600e420d85c90b8611fc44987f5048a5784741560f8c5a583abdfc7dd27b1325e0e48c96ad2706f4b49400d808a018c0065787af0e54cc6538465193d5ef61a9871d0f7951be356946eaf771b2cad3562b812e58aabd6c06f2f5955feabf85e8af73070c2f457b58cee19b430f57b38332113a982d30503fd413e82782bd054e41b281fd01320420f0481f4fe19fa60a9c7f057b18f1617aabd6c65307695ea646883c711a95e9e3918526a1f30dbc258940ca09f413c15490f8af4b529c14754f1825e522ca789582adaf5b5c385870519815e86bd08a330e0e2972bd0c70b0e0a28c2bcfc0bf03f95e769a89783080d5e6e0989582af331bec37b87bcaf2f1c7c3de86fb0a5133de67c870519ed5e3eb1793512f0702ec9a6578183da216c23e577f994233841c88ceeaefb19240fe485b911e216aa9ac21d27e50c46a9a8310aa171f142c6870b0eae542c2ed577b8c5e1a12bbcc7190e2e187abbbc6af2f515dc60f394e9048a08a2bb2d233247a136c906575f8e3a0c04ab9575b86022452ba9c5ad0bcd5d0e38d8746ae831c6cb9fc3a12756069c22757378cfa5902b9ac30304511cfe38e873eae4f122436487df0dd55c263399708ae431ea4215571588a61baab84c6790eb95bfe08894b70252010c1ed942eadf700a420456ef8e36149a25fc4bf0ae5527eb6c8b9904e22a0a462d49f11894e4e1b5806500ea4e4ab6fc64f0f795aeeb6f96baaddb08840ee56e78382172c0bc93630f4e17aab71c2f10aa132161a08c84a6035dc498056db8c720e2ab6cc27d04e629bab66c7dd0bd504de07e80f706aa50340d8813729055afeac68031281a018c13456bb97ca1c2c60156b9950a09f45ff51738406083c8b956b7839e09aab59c01b004601f2034c069076532161998c84ad23160424d92ee8ff714b451840cd837203343fd835cad1b183cb96568b80fa017c032844e908f074c085810f108d5a261db8069269559fe0278386accf1a9c201418b909e212c41c883f03160b3ab28c79f0f521d1ab1dc6770cda1d72b1ac10f05d1575e0e195d38fba4d4aad3c67f0fb61baaacac04700f9543632383dd0d11541e317860d0d3a1d1434354f98c6a1ae2a02c36b280953b65d483351625534e90483cd245d2406b5d890124220ef490e4d478c4a351aa3fc71f2e1151de38f96ec91db070c4764dff8e3e37fa9f2c7612d711d0638f8740a7971c9cb3f53558ca6569a7c5c6a328ed332e08a8f8a86970d2c9e54c8383364d52289c5c50a2531be2e294d28baf17242eb4b4ba7ca2d2c66b852b1995317662e82f305f631ba633cc8305f6319a326c64d2c752cae57c8b2a98cf0bcc6335459887a35f25f5c6e117d55016325861ea5ab4a9c81e841525a9342620f84191fd90f4e1e98d0896974f9429c8b4a8c87190c3188688a7cb32f4660853319714e3e58a833517554cae3518402a57b2ef45dd846f17694a1695e9285078e4a7295ec3cd077e4af290fd2992233107c81950c5a4f20f2c9255085877e0f341e492bca0a340cc965841525313086481940309d2133c8624b43968609e41368c20a04f0ef41e5925a9f9b192c22194369f97018c6084dc7833e15ba6b5c413204d32762c385931a89) (ReplayFast.packedGroup 6 0x1704bcc836f0b8a171c49f8af51ccb14741d5937b0f7932c62e485c519622b0c364934b2c5609c4a198c1c9c531b24b1d87bc994b17242e28ce508da2b82580cb01194a3342580ce29160211ac5694e2988da11e46834ded9f420f247964dd988a606649a987df0b8a37646f68ca5994a11cc5614ded8b8a11ac23c8ad29bb317146688d0708da2c026b1c4e71e5929162e185c5148a333c2e185c51b5529162e185c5148a172469685c71aa60dbc25284531062358c6a29701089236f622780911acb1a7c2044d638b86171422980cf1a0a35946b1847315fd35962e485c50b8634b42e38d530d925d043838d649b572bfc2368d049b43171c2e18d590b8e170c57b8d9788e633f26c9c44908961eaca754d418ad615b43d594f49a530514a384cbb928611b450548918b92171c4484aeb9eca103479648a995d611cc6a047699a02340c3818cee8a8b17242e285448ecb1d943b4861e91272bdc2398d589123346469487031a55223e3148890911b171c2e18cfd198e11b457b486995fa1c0c57d485b812a10223f5c6450e3e187a2cfcced0e0633aa2a2cd310e0634ca27dc3bb1c8d00ce2718f2680071294a1280030b3e568c06784a5099613ec27b80330fd6223c4548895095615146d047eb899600cc6d2854587ae4d6a27dc4cb06d2129406780471c8e0f5c44684fb1b4a3d0c45d886910ce1fac43a84ab1f12216c1258e7907f63d6cae5808d096a12b436e854490b7114c42d840f2bca3d6a42dc5c90b8a216c67244fb819e132c2528e4707ae223402383690b921714229872d111e22a49a28893117613ec6c98dd905523a4c0e980e90dfe365c65d84ad2b9633942078f369b2f1284224844f011a35ce0608030997717242e385c31a523494439c7dd0bcd167ea12800306d2129406780471c8e0e341eb84cb0b3e21cc44684f70067224c454888f1e8600cc7c44893a68a225445d84ab1e7d22367a3888d1f3521ce25285c90b8a171c2e184530aea1074281885b140e339467d8d052e025ecc2f4485b8b92171c2e184b3095a280c67e8ce30bd21284bd9459f894a011c1c684cb1c8e0f5c0678453284613ec42d841d2f8e21cc2cf84ab1e7e3e24446c8bb1bfa223a439c69d0d3e15aa42dcf9b1f1a223c72684aa89071cb4690447d9bda13ac7cd421589c613c46f44033917657442554003a84a08540678003090611f420d841910b60944046803304a609444398e3505723bfa439c2510d3e570477a82b91c5100ce3118891006600fc01e8e352c0236f242dc0030906114c6d5885b1b42136c25588971156223c6d2485b8c46195c2ac8da509ce3b9465d803d09f235ca23ec0cf0006120c34f8623299e216c01f803908fa09446d2447d8c4617242e18d790dba11f4446885906f2399426d95c11c51216e06786230b92170c42d40038c4617242e1840d0006216e1be885b10b1000e20685c90b8a170c00183f510e6216e36e888d08f91dc601c877126ea0df2241c6231126365c20d80390906216c1be48938c46094470f803f1dca3d6a241c5c90b861b74065848287f717242e280850d320fea418c5c90b8a171c2e18d53074234b210ad4252b5a08541288d8e842b08546ea80350b92170c122824f1ce63b8c36e80cb0102052c24187f1013d085625285c90b8601341278ee3048a39cc36e80cb0906224c4189343040209fc12c83571ca6085475a55ad819e3854ad682b31d6956b615e81251ba9509625283bb07960f3c7238f22894b18d42524e2f8fba5d0a46ec8ad11b9223e2e385c32c651506222972c894b033c2a084a50c5e3cb431b8e151c5e363c2e485c30dba1764065888e9c5f38bc1298ee29c5f18dc15c8e148fdf1cb47914541819e15043f784a50c4218dc71784191c6a00fc7cd8ee58b8e170c273872d284a0dfa732c1ed06f213b471a4e2f8c421294a6786371dca38ba3f7c541019e129431087ef1cca106ca6786371c5d39963f780cf094a188473295ad09b62244255803d0fd621741bc840d0c6e36f470f95bf82e211faad6c0cf094a15043f78e650c0a188431b8e292b82387c2068e2f299f171c2e184e70e5a0de4a12d65b0a7d399631b8d788fdf150406784a50c0e1814310803f11223994772840d05720af43f78ef584a63bacae08ef49dcb1b74bc04e65894a106c06597c08ee317242e287708fdf36846b987ef1b2d34f627384ed1f35150606784a50a8132ee2e485c50b8e32ec68d94cf1a7937e627c93d68fdf13e4af145418c4237e401f88910fde18bc6fc8fa103da217445685c70b86139c2a047ef88321fba448c4db112137e631786371c751fbe20d840d0fdd22461bf942509551fbe302862f1b623eac7b295c11f2112ae2e285c70dde128a252c62f094a0f2c1e48fa0894b18bc79683cf1e4511fe02095ac87e7023401840cf88fe12ac0678df90b8a171c1f98f33007a106c20c840d1b6e3ebc7b5869f2b823e5c06984dd094a1fac42e837f0c5a094472043f39cbe033c6fc88911f4e0fcc7cb863526b61fbc6db4891819e37e44488f971f4e0fce2e385c309a615041f98e4d912a22a2448c6351f6a0da425586dd0fde36dc025838d09ee3ebc2078f6b0d3e572c9c4808d096a12b42a247ef8956104420e8f6b1f5e1a7c27b8ea7002e0e322a2c5c70b86114c0568e4d1ab228e477244ab8a8a)) (q (ReplayFast.packedGroup 6 0xcaa1d2c71b27550e66ad183e6870b2a042398bf8842b070ca6240cf89721492001c21508a6543c22984af042a0e643d0838500061f7c2e480cf1a3e33842398adc819f172406782150fba1f64001859f0fbe0eb423983a4875b34ec3818d38874b2ba43818ae6870b1684a9481970bd1013e3d187a12e7d000e25282150fbe1f647258453019e129400184af07321e8c10a87dd0fbe013cabf84490b420e841d583850d0a32c45758ca0809f132c027844907420eac1c2868513dd0e6610a85c707320e943ee87df1abe34042398afa874b114ca8782148733085425784a5019e17242e38453074a0eb438183990bce4d4c2d181991a56013c9a54399819e0eb438182150b8e1f7c3ec83991a05013e027888c875b114c10a84af0b92171c1d68d190b42179c3ef8d2715be11cc67143ad842a12bc2528453075a168450d85e729ee1f7c72543ad842a114c2e38cef2a1e1f7c45443a58e56085425780cf0b8e114c3d185e70b4616843b488910d9222a41ccc72b0e0621a42398d60842b0eb41cc83a5019e000c10a83dd13dd0e962298401019e12bc10a8399111a0eb4224844b0f621b240d393ab1b410e6610a8401075a12bc25285c70b86114c1cc83fd06d60e841d283a3147234fc3b284ff0a0a20c42ba85a70b5203b46ae8b7708fa0ffc2e185c7147254aa23ec5c70b8628e40c48d29269632543d884a12d7a3db21fec399080212bc2e385c308a6329469f83fd07fe39da1fec453075a100410a85c30b8e32942828cfd07fa3e4c44943fd8b8e170c51c8a3b018254aa1ccc215080212bc25285c10b8e170c229836f073211f451c8d3f096a12cc2508449089e0ffc2b38559033206b4a6c850887330dbc10a8401075a12bc00184a50b8e170c1d083a3147234fc259861f07fa33f41ee8aea842b10041d684af094a171c2e1845306d208541cc88ab07420e9451c8d3f096a12cc1c1803109420ffc05e934a91570da42e385c308fa28e469f84b509660e0c27b84a11b26113c1ff8d7288fb12e42568a2b1a590e6610a8401075a000c0678453077617242e385c307ae0f8ca9c8fa11e963e44255889710ca22ac1cc87e50a7e18ec731873128ae086c76b4215842a033c25284af0802013c1b483ad0006114c50f8b0107aa112422587b108fa069c9d584010d92171c2e18d971ab12c067d084eb1be5287e2658a1e88fb171c2e1894315ee0e8425c8d2c842b033c25284af0802013c2298b0128463502027c4cb071a013c10a847d0ab22c0658084eb09be3e22580cde909a2378a50fc04f071904fe09f8030911b223427384e309a23c9c2ac8f1e911b3c8c26d84ed1f1215647cd475f8e82187a200c5c90b86287c50e85c71a4a0eb42578003094a1d7c44684ad0a0a010c673840107ba3cb4575841b2bca36c2446c0cf094a000c25783ad0ebe17242e18d1d13de52a444649ef9ac63e82446c5c90b8634742e38d250222033c2e385c30b923494b7787071a6d1d7e2e485c3143e28742e38d2507ae011c1c68401895a51dcaa585230f521c8c0cf81190c3e10042b943ad894a17242e183ad19661d7c7238cfa8ebf170c2e483ad19661d7c2528cba8ebf50dc1d6c4af094a033c2e085c308a62c041b7888d095a12e41d689ef197a1284696851d07561d9430f83fd269606b43de8ac50ebe33542398ca68ebf17042e1875f0fb633643818cd69a5b1284224844f07fa069cbd3861e875b2c04257888d095a12941d6838519f733ec79183bd1e8533ee1e183c91e1d0eb658084af111a12e4256836f094a033c2e183ab075a0ff42ac83850c3e282c5158373006700cc79143ad911a2c0425784ad094a0e14229934f111a0eb41d58b010a3a12bc25d836f094a170c6588d2d079233ec9a580bd18a635b42e085c31aa534b66588453269e22341d683ab1602147425784bb06de12942e085c31ade33ec9a580bd1a5a354e697868b2e1e01d40184d2f8fb619fc3de96b30ec934b62e18c5299f71e8c36497112e0a089c3a54cc58c8e5692580cb01111932ee3238e4719612c062578453194a2c043d887ab088655ec2924b018222114c65283ab06d612bc25285c30a4a1ea438f883126960ff430f801b071227bc6588453194a129429284af07fa0dac2e18cbb0fd520c60d084450ae512be2e485c50b8e170c22984af1602354c6968ca5106236ac6674ca58a4614840d387b1089d2c065808d2f0b8a171c6528af5198a11b467d4b01895e2c049da4d55a90e0d72580c4530f42543a522d6fb0c3d12be2578a4516023294697c5c70b8a1f7c6aa8cfb08e62bd2652c5c70b8a1724bc28d22895f114c5228b01019e17242e28ded074212bc68d8ca50e1634ca652c453148a320e3ec950e94371f64ba944af8b922c042298a451bda0e842e28ce50b922c0422984a5148a32946f683a10b8a37645708199095e286c28e836f08e634bc3ef93ef04e2320ca1a8c369bb317241d085c50bde37626f6c5c90b8a070c2f793530f421e8c29381a7089e3766570827d1a5d329665293530f465004307860d0b9217142e38d2309920e8c0138409089132962e485c50b8e065c0cc93df1a460e8c368844e960329142e28ca50fbe2c02658c0031bd932965228dd908a60dbc25285c50b82171c9a98b01033632c465286c92f324d2c2278e7908da33ec5038e649cf3) (q (ReplayFast.packedGroup 6 0x48ac36e923a9b43084c107915c9b2f01ecb304d938d925d726c6c031037e520caa74d738e3614926b7c1b70afa177a6b6d23f0422444a6b1c7d51c5135860dd96b09abf0d540e1889b0bd2158404a8d269abb043cb024d598e4e5aaa6a9ca392265350611b891290870cec1419513108653fa355c6ab281d34ee0d8812705c934e62048d272c5934d6353855f081134b621b97ac8cef19dcbbc4d27ac5650cc20248e18abe599a0fcc1fd03f2019c9a646018c022382692c559098d347e15382b9057a41aa68ecd1d054a0adc8e94d1da13a0a7c83c4d038e3a5d6a680d7b52c81055e097833d02ad056e2c4815a99f709e467bc27d150d325667b8de7192a093c77c82bb1f4933de64a824f2c223be474f82a31f49325664a8fa499df18bc37386b8992b38b464a82a71d3d338e0b995b6992b3e941a883532a220af46f342438486372245ac60f0c0e1a2a442c5cf2955061e1f5875b02663edc64a88b5030e2214218430f825e0c3a670c5091d4e141265dc4d50c5a4afa65bc0432f9132ce013801f05260a349c3860f26ba0edc1dc83db269d32c665884f109ca457a658d16309d6456a44ec89d118132962bc83eb192b177ca65855686271e5c1894c2788e23782178c33b05e1305606197992a3930266048c14980b33dc38596d497132e24a0c91409713104420d9128964b1ec47e582e69603493c92383c524852bae20d84151ea52ba63d4852895cf2b9c7f38fed081a3faa573cae7241210449034ae7883634d2544c305025128e60ea904f23b60a948544a2b8c5a189c9084a1f8c4a309a50dc0652972147c0d848a9899e139c81d488b8c5e20a435c482f8c4a18a497b48298c1a1814343482791524a1a410c6110c121a1a40bc6190c161ae2408c6170c121ae2379c603076d1b6e0e896b68d574d74996469586aa1f7c36587bc85830be41a0870505811a4633f87db05fe1d3a13fc71d122908b6a5c817683c710dca5440c9806a052c052405580aa1a5412282511ce23a040648e8b2c223cc415d8dd2819336341988dc106a2066c0d1835306aa0c2460282c51d6608843198dd302ee052c592409f8c7e199202acee100aa09247408e711b82094c1278d8d1c261bcc01b82031e26232446d88131b9a4c4202acee104923a047388dc103be35b4795820b0192094c1278d8d1c2608a4aff80370bb20bac0f188131036205c02e805900aa236c3f9882f1e1a2324117822d1e261a4435586b5102209fc04f86db036a04bc71e48118196582c78c46ab9b1a57fc1a881ad03460d3c0a4809f01963c641ed8437091e100c2d296e6880f10dc20346959c263cc4b06835106a65444af440c99dc21aac6e08f2b04163b841248e811ce2032478988c9104e236c12788211026384c9a08854819357fc6e08f2b041618fc7708d6d06a20d4c1aa95df1ce23a045c58b89049e384caf7803710aa204c40a88db0fce08bc34a949f14de5b6435a80c90cc62e7417a87cd2d6a5d9a379d5df1c2600dcaff8dc106aa3a0410181e300ba3c34a5486f3086e3acc78c8227019629ba0f1ce711b823a0410181e28de7577c7408dc106a20d4c3da83552952191c1ee8065086e0edc78c83571dc21aac0658a89058a3a2c72793b48d57094c6c6463980863a240b09362873b06640d0817904a605ea191c10f06a61ef417483230de5060e5ab8cf90b2a33ca000c0011c6e0e7477385f904de060c22987b70f4a06740d286eb0dba09441278dad02f23c04065814b14d10d86028888a83073dec0c18f29073a09bc7838f7b03063ca41b08ae7000238dc20a881086c33dec0c18f29073a09bc31280011c6e17e401e837d10ae59647b08f4d03063ca41ce826f1b0a18941b081c90d32233450d8fb0873b00043998e368307000471b86391931000650f826f0c4e20a41ce83bb0002060c36e8f7a8307060c1f08f28873b1aac0c188fd1e5100060c18f291b0a199446c88e1268a20749888001007637bc24e8b7b1e923e3c1ce850d1f39287e0c18f291f021aaa0c1c62d007e1aac2e685d1030609bc4148d852622206c40a885f0fce3c1c1be86650db23d149ca8f7b081a3d820c1c5cb0ba2060c1f2848e8307174435585cd03064e547b0418394563dec2e894a91e9218b401f840d084e0df40c1885704024d141cd8e6100c619241078ed3024a588450f8dee8d5736b401b8ae910522c041f28f7b15d63ca420d862d14720eec1bf88610fea032c05095e1010639ec3558f6096032bac65b8f290b9617447bd8a2b2f0d2bae5748e5f10512ba66d68ae91e522bac15e8fb095d7397c0024ae99b5a00dc31693111036217c51c92e715cf59647b04a399f62139c7ce4a2b8ba23dec74e83bd04de52a47a44a1f854a3a8a50dc6f10dde3a8cb3a8f8e93df1f1c17c93a9109e5b0c42648ab8f8a5352454d2c709b64b02450c8a120f2136c83948a189e613748f648938c6a392a040c08103c7224c2f985f103c608ba449d3111122204c2fb88db045d2246733931085e30bc414187570f821c14b2a8835107e5542446d35501865eb23c8c13b038216940bd45218e36148228cc7910f1e126c28c855511662282434d3ef0dd520c632383b08ed3010c081413f828604fa1f9c04107e5167ea798778895f087c34644a58ef211f6a4297668803181caf543fd8b7e55da1d6c1450eda) (ReplayFast.packedGroup 6 0x34963168ee4873b1b6405b807f293e0e7405b807f2a023144658830514d532ce13e891c94d71b6458483db07ba2e9c5358daa996311cc22c8a7898a309f453b439d8db202dc03f949f2cc202dc03f83db07ae0f740328a1b00ee043c09281270d6e1abc1ce8b41874e1c9cb7b439d8d5e54041a9836b2eba0ee41348265273a5e743279567035e092c0748b4126a61ef43c087611e520e725a0c79f0fb23c9c3c2856b073b0e745ef8bd3178a55945f04a1baa024f2cbae83b904d2193ca7348e78d9637ca355d0cb20aa0a9c83a439d9842240ca01904125c6239c71e41cb85660aac93d40b78396019432993a526aa573c0e783db06d601dc6ae80311436049c05b825b1e2502de1b581cf0ca601940e5807700624d54a1986ab281e12f4bbb932d14360c04a378b090976039c09393a52b9e038c87c8125273259841ed83d707ba2d041ce85750b6a4d4c3cf832f2a1202dc4688aef1aa62df46008bcd17ea2ec4a1e8bda96fb084462888e696830dac0e7865300ca072c03b80310d56503c25e932d14360c04a378b090976049c9d295cf01c64d5487c8125273259841ed83dd0b7a5ee4a8480b72c8a2df44734a1b94363734b308249136d286e1b58065039e194c9d293551aba3b840e5807700624cb41eb83dd01ba0a24074828502521aac0cc94331e920924a3786b70bfa14145848a1b16072d047598aee9437524c67d49a5aada452a0e5c65300ca35749aa80bb004e4e9499695cf07b626949a6823d012e024c6598293039606c40939366934b0dac03281cf26aa4cb401396610ca6357405d93a52b9e0f6c1ee87b10f461eac365825d0daa1aaca078b030d9e5eac3a38a1b20ee050458481b126c60cb409381c304a602647988d251962075c6d08c4d134932c65be8cfb19624e44ac24cb184fa09e45404b7d95de14e45be4a1b802e0dac9c39465024e286cb99834f04a92c0e9aa86d5281e1aac1b583dd039e194c3d8825d0d961e8c032932d002e59846ae80bb274a573c1ed83d70dfe51fca6884b928ca04940938b0926a6286c0d89733028209541a7878b196254245778ea30a7209dc5814cb1aa122bbc6588ea299671c8405d823d012e024c6598d3a9e931b3c30f86a126993d0e34f8ce09e7f400c065926a9e6f2b64567853915a93cc6a9496569e5721f49369247083e3ffa794c7810a113c9e3c285089e471c74aba4cb1a7e2084465890549e331f142ca86c49e2710a40718d39269e1aaa783d5012a2e3c1a598cf131e324a749708b3121793c6678c917f213e18fc01d80069e3300fc7729311102a1f9c6f3866509d218fc82e4f13a296414c86f912b229e13a401e863f2c7a0dfa787c27904ee2b5a598c4e91dc929a6534827116613c366ac80e926b93c1e9a882649c5b01941b5803107e638b2780c7dd28a135ce897915309ba415208ac4b1022a35ca77cd35500fe527a77ac71b2ead3b9601f947b06fd2c2658496b89dc306fc09b8128961309e413b8b089da706640944aef95de09dc5f14eb3a9ae3acc84684e721393ace27484eb24a13a8e5a08bff163e2fd45f193e917f13a7e1aa80bb012a06c274ec5390a562fba749d20b09a2484a740d0a909c64292585cb0b15ad39ee454903909b64102738c64f0e360ee2732c41b00720df203fc3d707ba01fcb3491911cee139c732820b04064592732d0e90422465203fc2012cc201fa707c36b04ca50cc1318d410f625d74714940c894f09b413b8a92829f16fc2dd814b8ab21412051c1910b7501fe73d8e7104160f748c882091c2601fc12590f31cca0f5c73b83bb151e50cc09295e520ae399c25393731ae901fe73d820b1ce239941ee83d71cee0f6c8c583bb1faa00e41bd885710c222543fa807f224639e412490f280ff032c01c806506d6028473c80a300fe020c879814f0296399c0e886a122c2415c75380432c56455c018854901ba383c8824e7b9ce20f7487382131c263a0486b90e9057639ea745c02701893a061ee8e7121ce092486883bb07ae39dc732862506f221843fa83db2316094c7e08e79807239e273dc125208d39e606595e09ce30f746f182030422049483082bd232939961ee83d71cee0f6c8c583bb00ca0dac20d8419081a39c473385d1088a1a7c732862d007e08441018de306fe464c6e08fd910ae5704020808d26fe22548c685490ac2383c8b481d30062038409381b09ccb0f741ed918b07ae39dc2068e670d3e39c42228419083639946e2808d26fe39ec87390e50426158470980411cf202b273dc3dd07b6462c1eb8e77081a399c34f8e6526fe39c4222841b1b8a1064104820b1c2645842b0847f1cf317440b595f49cef39dc86c820b226139de1088203230139c68c5841b081a399caf28e650422080c7ec4e679cce084410191869ccf451c10590dc9a8318546a04e65a316106c7e08e6384163f5254dc27904da2a6a3afc36b074e1d7a547c27704da2a3a54dc2771535398622d8bd89c7b106c0658a769c6f4e048b84e2986d60e9c08a8e289c5b021c9a54e298a4a12f430f4e139bc6435410591149be71f5c3754de3842245ca6f0cde31bc137be20c91189bdb1b2c08b4de985ea29c26f3d2e1013e46226f1c40d082a40ca6f0d2cb083640aa6ecc7a10f621baa6e9c06506d606fc1164dcda6aa4cb4a199367281d36b626d92f69b57)))) (q (q (ReplayFast.packedGroup 6 0x1dfa5c6c27117190f4623881bd0f960f443978ef2971706f43e58a7514be29dc29e83430b2a5a6423488ab0e5e0f42539c99314ed29be5c58a7293072e6c54046c58d6602dc1b595a528de1d94442443597b21baa191ca7f00b2527c05b806500fa011402380430082005c9aa8d69071e070c3ef8de30c8e193c37586b5091225fcb2697310f8204442f581290aea0c8c44d83511b8201546e48e85066210d45378a5f14e6096436244359716264c4c1942b013a10544848b0f110e10d2191c323060929fea4f806500b201f402280430082005c0df8cb12bfa0cc41a6897f1b9a05e409d8a7f1b1b1f7ca1d4a7f9b1a2a0453f857b1b5536366c68b9a9b9b527c032805900fa00649aa85751b5637345cd8de7837e02dc2d785a50fbe378c3078647098e1bac244964d0c9e4ed26f1d4c5286d373605b806500fa00646b48a8114e61f7c1788a7106a6043c39386cd05d136ae6c68a750a7a0be49bb4d8d84e22e346b0c477196714f417c953a971709c45c5497f92fe2a1a658c347282d2f4e5e9817697ff1c9c1734bdf887e5cc25ecc64727f92f4e09c95fc8e4f193c39395a4978b45941019194975b1e8448a4b9582825da25c8c7cf0cb214f41e84b6d836e15f49fd4b69a76a5692581c5790b26162c5b649a58c9e1c6cad2498b992a0f3402a497b9bc6582470948c38ab61dba451cbc517a24be458a47759cee399c20a851b8a36080c731451b9fb208447e043b9883e10547af43a78b22162c5f340b78d925c9203fd04f1aa5016603f83db00b20f743ed94bb0dd501fe05b807f293e0e9c1ee805900ca02dca808e7108550e9e05b807f00b23be428d83dd00ca0dac03b83a70492092c11a8d8d07710e9ea808e71074e099228dccb3131d0ee605b80591df2340c03b80652a020f6c1eb83dd06d607441228235266600c41dc84bf824a17f21dcc23304921a8425f83b911323bd40c09509160512fe30186b8874f1e8c3a343a18b2a59e41a1949710990e7634d869d0f7904166f7921f083a404a02cc077097e0e7405b807f07b60dac02c898f17fe04145fc97b90386527c2ba93530f9a1e8c3ec82692a0a099460081a1045608cc1248bb1066e1b14a5f8b1e820b02dc03f839d00b22a0c5ff84bf07b60f5c1c78105179a0e846b09051117e0fa443f8b6917b65404a4f43a1816e01fc1ce8059020a2f345ff87cb150606ec4c7838f06d614cc29c8bed17c60e9c1d0811128fe2f6c0599777180216442ef979311821e64471959b0ee9041605b807f073a01645418bff097e0f6c1eb83bb08ca032c2388bdb07422fb429990132cc223e44d24059897e0e7405b807f07b60f5c1ee838f2dd6239c35a897b15022a1c53b859100b2592c1d086c914fa1bac38785330f42501c0de88c31196228c42994670a3629c408282e7072f0bacacb405994ee1ad454396eb150224741dd838f17a629f438785332dc246249709299118618fc31288a31bce519c28d88d900b20e5a4bdc6b5016e01fc1ed83d707ba262c0dd897b2a021b2cac693972f1e592c124823317a62e445e88bc7175614cc19b8f3e972341442998bf1175a16443ab8337282925ee35a80b700fe0f6c1eb897b12fe09c472e8b94932709c45c7498384e22e424bfc271173925ee3e581bb0d6a0e3c1d0964b17a6260c4bf897b132602cc361971297a70e841d386ad0d661ad4b75836b0ebe51bc38f93b50972595c2da8bd9178a2f4cab28bde97b314e482892df0b1a2f424c5d6eb13162e6e1388b9693172f2c4c586b517fa1ab435983bb06d654043659505272e5e3c5ec86eb048a0924119845b0f422ebc8288e29066e4fd488e924724de18947724a79950229e46588a7691cf2fec5e78a85037611c453588e7272e300c3e985910466177c5d988c116630cdc9b44a6b950a26261388b9a897f02dc535824b272e010403f806506d6383c25f94b9011202b225fc0b700fe29ac125939707ba0f6c4c48e0f1b561bac3d387a50f3e094c032804104a20dac19684bf1b9a009cb99810f02422cc26e6c0ad290605ea25fc0b700fe092c9cb83dd07b6383c37587a70f4a1e7c3d086ad0d661ad403280412dd60f5c1b58dcd074637cc056817100624ccca3781b1088a12fc2da971b2e31383e48e827112f537ce0208027005238b26e6c24b04a60cb4032804104a20dacaf28dd3021604840888dcd077215cc30985bb015200c26e9d7332dc9373605b89151c9e26da6d5ca6b07ba0f6c4c486eb0f3e1e8405b824b04a609440ca81bf024e0cb47b4891516630a344db4989816e29ac12593970d5a1acc12980650082094403f83db0f621b1c6c986c9276a5794b7a8989024e26da4c4c1110d921ee43db96eb2d1e5ccc056969702c604ecb87898312fe55944c44a6b816e01fc1ce83db00ca01045358bf9150609441eb83dd0496527c4c783bb06d65404a77826304ca383c5ed8031033206bc3d8864b0c42119498a8b3094d7070ca4f9353049629aa67dd699161d29ae3d182649437180caf6439d8db202dc03f83db07ba01941ce8dab161233ec6598a6b14363734119824b049201dc0928dd30e0a2d1493886dd25013736032950106d6098c13280bb2eba3c3403b803094d70c145354cb1aaca29fa535c0b71b56540403f83d707ba0eec53596610dba32c45d3921111f244526d5c6d91df1) (q (ReplayFast.packedGroup 6 0x44bc017885f267a0fe42a5915b1f020df41bc8039099635ccade8fd09f0318a48af4f7b86da45141b4912f082610548ad8fd104a63d4c88f8f61ade641527afc21f28153d4e015801d2c01020601b80809e9b104c20f902a9e7f5e2ca708341066627ec7a089cc9e630acc9634f2b91b64eca794cef513c91a4638e86909e4f0bb417c89c11a0627da78cc609003a4d0a789c62d26213c36820841525b13be63d4879f0e953bd61b4836f28064aac772d0cb09ba4bb275ec1730a093ade0dd93369d47143c2aa4e8586d60db469d4e7181fe4f8a2eec595036e1f142958ebd29961772733c36b06da1b2424484488cb72614517865b1461347e2d18df29a3b347c68e4e6387ca125272ec7b104c9393e1b6836f139a34a44f64e3d829216ea716d163054a47ca709cfe1208937ce1b6836f2c6137be6f7859b0b2a28b26f7c9650b1a25b20abc09d02ad379e26790289bc703cc38596ce9b9b08cc12a41878af2061a6ddc09d266d36ae2d28d2e9afb1b546be489f872251ac298889e9afb0dac1b680c308a135a638d96f89ac74ba495384db25e9357e1b5836f2c39354e1b785370a7614b452a8899147534ee36484489a5f04eca814d018b2e15fc5274ca592ca2236446813b145204e44e881a10256340451689390fa606f43ad8d2f142e11946528a009a5f0dac1b684510daa1b244d4c9a904ea28ba680c93904fa36345174cfb81864c0a47bc41514012236a66888d14660d04446950311ee28b40e096cd2f424c5a47bc88d1466540c514857b24fe1f142bd875504a21dec890890b0566214c779488d911a1d8ca9f824b2959223630d802f052606fc0bd817d04a204944db46c5860250fa326d32d2a0110d61758128864706fcaa040cfa09a43dc154912480b3193402c8323086a2234a1a8653016e56341b5946f151208dc996872711ee046ca3097ad06aa0194362934b019e34e2362c06500fa010c00c824b09121ba43624b2f84ee2b6a55cc277159d29e613b8ad49147166c5ae46c58e4e35a435986b504921b149f585b5114605fc0a349939572264c5fd853b17c1264e29e853717c9260e19b947291cf48c48a882ab24e110d632680591ad20c8c05b8a8913265404a548065076a2df40cc81a7272e08cc21a807d008a011c02180410c9e02ec0d087d70fbe1e7c9cb82330456540437482491e0e05dca3684471306239c53c8cfb1a023caca768b2f0a7a4142680cbab17a22c545e5938f1e3133eea998eb6930739dc28d8983232110d63278355086a1ef435a848f276217ac2ad852495135134a80964c932702dc4d287db1326030ca54874693274d64a308cfb2659193619180590c9a1a3432394a92b4a540406186d5285a518467d48f7802e50ba188c7570621193602c832317160d546b480650c9a54045be964d076a35f40d08199034e183c32782652872006402182330526356447b8747151123de54487dd092a4c244f3464d80b22e2c4c9864c9147046c69d93870a491936032805900fa011c02180410032005ca26932d02361c9c19197ad286619344468b8b06aa35a41c788f70386226c094852527325184680934f1146051c69785e30b5e0f42697c24902fd31466288bcc9147539409d855d0bd61f644514d01886e357a47bd46119c223dc67dc899270e5022670cb75257923dea3088f717232fe413e8a8091ef2c2447b827d14ea06f45c848f7977a2ec417c833311ed228e03f8b45069e228c7ee8415083e49925efcbdf057234725efcbdf20b20a8c8244bdf85420aec8834bd9882a499a5c5c045285d2df6a808d7d04d129fe3c287810f79111e22385be94df158c0a3499394de09e402c8993289a4cb408d872706465eb4a19864d0ca6073c1aa8d6900ca0dac03e8aef002e010c0238233046e1d04a948ce10a125ddc9a7876f092e178c3de4a6f80b2264ca26932d02361c9c29283232f5a50cc326888d039e0d546b4806506d629bc0d880e301265afc65b804702524e641808b090e0e23445be8d5294df049ca328233270d264e191835500b235a403295011afa09a40d081992872010402391910a3639dc2488982880f448c10590d686470c8c2038a9a92ff10dcb17440780b24d54032807d00820114191897f008e39dc8c8851b002e101c4c1c9832315101e35684071cce105454749838792032c20d8aba92ff25fc02c94a90c8e02dcb598d6906d64ff4373862f0dca26946b1935f1a5e0e749978b8a92ff0c8c032805900fa011402380432d660dac6e080551536082c1018e391b76191c64a95a509d2129c3a0946e86470164191949f016e1f6c4d2806500fa011402080172d6635a41b586ad12fe3a14afe82550f7a1d9c192899292ff0164a4f86b512fe019403e8045008e010c020833114fe068c0cd835100aa37245378e3d0eae0d3c4c1817894ff0164191949f016e1f6c6b489a50f7a1d4c19886b50d5a019403e804300825acc53f834f037e2e2c09d86c502f2191cb8a898297174ec43b795a50df622624c1c059293e1ad44bf806500fa00642ba8de7130606f4a0a4a7f8fb61ef4356836b0ece0c7c4c9d7b51a021bac093812117be06c2191c32314d50f46bcc84c6864701641c78a7f0646260ca4f86b512fe2e2c4c98b8d0a7a0f441ab827119f50f4629e8591037a1f2c23885df1196214c46088e307a2) (ReplayFast.packedGroup 6 0xf4015835f003a0dac1b7837304fe4b04af3903901060fdc1fc80a501420e5409887590aaa06cc3f188b901e24fe213fc6ef0a0108be1b6914505664b62077c357002603bc117835904fe1e2c88f427f82da00e41af81c50c5a083c988881310364d1c46687f310be09fa1acc16d00260de4316803f06b10de6015801d223e579c7e8435980261e2c0b6803d004a0d7c1b5911f24b2400c0e2820f077a0f04988926b24f2204c3a888cd043e19048bb422f81de0d5c0b68013007a00941af836b045e0714316803f041e4c44409881b268e23343f9885f04fe0d6492c9003077a0f04320926b24f245dc10f875086b30d641adc02b0c2e0da400e836b06b6579c677903e86b700ac00e836d2bce37821acc02b003a0e04af3836f1cf50b0e015801d06d6579c810427f82da004c2ba803d06d60dbc20a8083014a02841fc83f703661184063813107261b0421992c11102380cb81422f82da00f430b836b22720ef41e0914b19de4572077c3570d3203bc117911e81df00f4009816d06ae1a641f886930d2e17cc1ad857506d600fc10793111026206c40c889510be0acc14c8f31058603bc280838107de128c2e3851711de238c3bd827e81df0f041ab869907e21a4c34b85f70be60d6c1f6838107de0de425185c70a2e1cdc07742c38c3600bc1618291239e09248cc40ef85d615d41ac88ef11ae4e2c46380ef280e1844a2185ad12c9184652a8f2313910fb61de835b0aea0dcc1f68a0d0b86176c45f82ed05f2234c28b87148a03132c77a8f8f24f50fc61b79273049246ca1f6cd1f1abe4c1a1bcc37307de12a213fc95104e226fc6be8a2507da28520f2c1590366509a0b6c369225e4aac15e82b307e10216733894880270da41b6836f010a004c94892a10a96079427f816c83cb0dbc1b492a109ae4aaa009c08506de004c26a84ed25d9004e00e803d0776009403e8201010a0db41b7801325a2454c20981748027007401e83bb004a01f4100808506d60db400992b3228a0f04316803f25ae4c4410f881b230a217c02e8641112232ec12c902b049646c2009c01d007a0eec012807d04020214209801302eb18b4b3940138776009400e854b02da0dbc1b48501024a01f430d802f0c220dac89c83bd0782452c8ae821f21c601740ba8fd10072020c0099101052209fcaec41758a9605b41b783690a0203fcbc6416d86da0dbc5148df32a0634bc2b58a33032a1e7c2f58dee810b00f41dd836906d6456c95392c307824bcc1b492a7007e18b41b592c3004a00ac30b801d00fa0804113821f262248e48c7881300ba1904448933904ae46dc0f2823f058a47bc18b835724ed00f601e83791ef605b40ba882b04a6021493b482b9a5e0da41b7882b0af2162c4cc8a28905734bc41589451282510c2c28950905734bc4468d011e1a50ec3d087dd10565be45188a332f5e289a786ca570b0a291a446cd2f06d20dbca21834d148e15fc446899981fe14020bac16d1ef605c401e8f8102da3dec0b88175007a425c21ac2bd24f505b67bd8379007a186c017836906da127c7868f4d0f1605cc0b68cb1052610d42ba89fb139a1f1ca158909118e501c4f885af1e5110d6304861706d20db424f8f4d0f161ae47c984530aea122c21a894512a206f47ce44359f26182430b836906da127c7a6878b0d72122c12484530aea0dac1b781b9133250d40d385231f4a295c21a953a9f4b27bc7ce8a3b14aa2754ac9940913913e76a9d82b3115526660dc8f9d04e226ccaab89989f3b09c44df4f0d86f200f415c836906da3c349554f7b86f20da41b78f7b09fe5e347c98f9d1e9a3e942d686b509263ec66be89489f4b182430b836d06de1ae45a294e11a525bac2dd4f9d86d60dbc1b48505023a148c092812309fe182430b836d0f161ae467785fd069e34a42dd85ef13f627a44fb97af12593e4e1b4836d1f1b378482892910822404a7bdc379005e00ac00e81031dea25940568f7a9f030ae415b90ca9ef70da41b6849f06de0cfc7a6878b069e34a42de4f4d86d20db4bb0480fadd620423fac7f50b75127e96a8f4d2522105c8094379807a0de4407836906de127c7bd81250a093dee017801d1402040c77a480f901e283424f882b14022d660928ef490570da41b785af09fd203e1a68a1506620da41b7849f05d65b049bb941d14011fd6694834e893f186c017836906da127c159829923e24b64955829303da0c1c18b88571e5646ea24fc61b005e0da41b687f5241a0a4c0f68307062e215c46d849e8feb4724153923c893f488c9d991a286f300f41bc927b05660af48ff8125212d0fc61b4920d024a428a1bcc03d06da0fc41bc82ab056e488c09290b487e30dbc15582b7246604948604379807a071430d802f06be0da41b5836d06de0aac15c82b706f2428c5ac9087215a18b40f682930522215c42f8d292aaa0b4c9a28a09140a417c24f864107360fc44074379824a48f2042c2ab056e48e409290c6807b3dec1bc803d223e0da489780851fa21fd47c6882a8feb1fd44308f8106f93e361b69145010603240929054810b021412590f0807b447c1b4912f007a4154092882b86ae44421bcc085045f092487840859ef60db48a280850d320de44158f8d045d3e3e017801d1d1d3e3612b825921c6502c03d978b12590de61b691450d3202141b7915306d2))) (q (ReplayFast.packedGroup 6 0xfe419a83f713a10fe60a4836d06de14ac19a83f713a90fd60a4857506da0dbc5138a411476354c4f483f5066a274c1fbcd290b6d0fd63e9836906d60de450c80d507ea28dc0988b6d08a6118c1f3867d147d0fd60db836d06de34a44e9812f27f6115c50240d586d20dbc26984e9249102866af857506da0dbc05080d5147628dc0db8d290b4e274c52183ed85863db206ac0a1025a0dac1b783ed01aa071c1fa850d1f920ae481243f59f9e0ae481d40d5867e03521f8d28f0a1a4a0a1f7c36b06da0dbc89a850d22850dee1b6836f06f614348a182b925a50dee1b5836d226a0ae495b40d58a6206dc265857506d60dbc1608083017200e420a837b10ae21749a3889511d60fe41fa85f30bf61a4c34b80d524ae109ca0a870d24e903560db85c7099615d4286850f0952034c06a81550ffe234c92e87c50e1902e61b4836b06de02e21f6c36906d60db41b78a471a52169c4ea8a0d14ae0cf416081c7082a02e6924850d248502866af812d014228ec19f81c7128a027450640a18172357c050838194320de649e8d7d04e226b2050c12d0172028419f81c706f224d404e89fe86f335f4491809d13410286138833f014202bc3e981b7026215d41b5836d05864fec229844b1269071e1b5836f1ff6143480040a186f20b0429887d3036e04c42e28273101a1fa49c588bf038e0d8c6b78083006a104405087f109010de61b5836f0a22145492b42e386861f4c0db813127f60b0e07693e2832717140c9880d11ae22cc75140b98a9205246af812d0aea16ec1188a3b141a0fac1608131036a0cd44ea86b514a6116405c8dcd13650b061b5836d06de494c2869260846304c41b4836f036e08c428280ed0fa60cfc9fd8465126108c622b81310fa606dc1b4836f0a0a03b419f93fa81730fac8a686c3017222042eb88b30a22154a0b6c3eb274504b66af812d0c3600bc1188f8f144e0b04518878b05860a44180816c85870b0c17182bd06f10c5e29889e4858304b41188a270e56301c29989e5145a0b043c597a085835bac30d802f06de0de4149807b060e0c5c410865b070214349784231a7c608c40b982c112ce14cc29a896d12b616b440743958bde2042160c23102e603b4198857505f21f340da835d109e2144419880705820e4c1f68533072a0d645274231846204949f143ed86da0dbc9ff839313a634a451b4395866215d43c488ed0b4e25b45238393836a04c40aa435f8eaa1f1c3bc435986da0dbc69485a9069d08c6096861b005e0db41b7835b06b20a441498d2904622904791871d2ae616ea118c61b005e0a4c18b830706d20db41b7823107021434969903b22b246d41af92a487030da41b5836d256e4094945913f235e0d7e0418415006e18b434c8395070108c61b4836b06da08c41c9862b056648547f4919f06be48121cad5f310ad0e4e1b4836b06da449c89a90ed07263f22118c36906da0dbc2868231056644b48a18fcf21de0e4e314835fa5ce3cac42b423186d20db41b79221221e3fbc8d0920b0106105434c8231077e4dcc0f6435986d60dbc1af82e306f20acc1ac437986d60dbc8f6850d23c50d7e3c58a412812271c096836906d60db41b78a4305da472c8df8fdb238647048e3870925ce0efc766435b82e64f8a1acd1c10a1a471a171c36b06de43fc28690fa85870dac1b790730a1a41ba117c71d2ae505b61b5836d06de55540878a27025206540e181bf127228b42dc853104fa14cc2b989e5145e28c433e93b6825b132c0178369003a0dbc7478c2081df06943de403d8e3a0b8a009c369002600f40b68221241a4aac157824f249500f601e836d01de498c127801281df00f41b692d9007a0db40098609057642d409682af244500f61178013007a182400e836b26861ccc1008221042e093c12282c301de215c42c88db0fce0d6446483571c6d0d668d691b9234657c48dd40ef882a00e497380ef06f90b0e1af836b06de49ec939925924f245dc8d486ef0c7a096464b422f802605b4112882e82db3c6400940f182720c9a01ec0130c1200749a1801306d200f41289012807b00f403d8013042e0884496816d1e7e03c20b6c217044209347938ff081e33c9c8ff403d80260884112836906d640fcbb68357007a029692c83c124f100f612680138056007401e801302da02941ac822f05860f0407891111fe2579c7a991ff056e0d6a078c02b06d200741b58227024a03c481f90c92bce0adc93c42c386d644e490c82c3024a496415b90ac86b302940b6836906da0dbc1ac9145222210540928d7327c628021acc03d02da0d641e080a50776009400e836d06f24b5c321922286f300f41dd8025003a4dac041816d082a18b41ac80391e26204c40d93390fe6217c05092e716b2007401e83bb004a01f4052836906d65db410f917104e258e21add087044e43221acc0a5007a0eec30d802f004a00741b59139243201f409282fd215a0a4415291de84ff4ae41de83cb258908be1dd8025003a01f2078d13907824572077c36906d60dbc41383c11b5a4baa052c36f06ae08bc07780a522a61bbc8af40a58bea08bc0b6801306de00fc10793111026206c3f9885f014a1e2c93986ef24f502960b6803d0c2e0dac0529259077a0f049358cef24f102962fa816d002600f4052838125ce0d6a052d3470bfe17ec0b680130aea) (q (ReplayFast.packedGroup 6 0x24c413b89808327064cb758811025a064cb7587d91a3e16b4bc282750946145449c8941126a0fac28844a38bfe128c50b45158b5a510c1b4836f013a0e5428a89648bff04b42fd83eb094628a213aca1104fa24c20c9c12d014209d44ee852d032616b450041938502277429a85750bfe16bc2d0895f1426282450a94092bae270c229893102121d5409881b30c2227fc6be8e671342284435f80b10f86064a308c1b302121d5409885c701660e44637880b12122224219879306861dea2ffc9dd07e314b4500427587e204b413a89390a5a24b2288c3ef06da0dbc24d84e725a50fc60968275058616b440843ef86d20dac1b6836f07e10b0e0e1861706d20dac1b68e670fbe4d4c49689350a5a0e4449c85ad0b4225041f59283079a33bc95a4275825a0b0c13a85110a5a17cc7338811288616b41f745f3942e16bc4b1451192b62784a218e67102109d6161812d0c2e0da41b5809d0a2216b413a846d0be61434805901d079a33bc81145f386d20dac1b7901f077e404213ac9e11afa399c4ce827513e91446096809d058617cc2968a171afa399c4d442c3825a15d41b6836f058634a42d08d1f1b560fbc04e85110be7128c4f24511813a06cc05985c706d60dbc296839113a228cc80f812f02ae1444a2f43ef92b614b44b242c388b604b40e180a106d20dbc2fb839507ee0fac1f785f30bfe2794161895a8bff0dac1b6852d072225940b982a5215517ce212836906d60db4265835b0a6a0e442f992832562558c1e686e725690fde4b585af07ed17de22d836906d602742fd83eb13da0e442fb900b203a0f3437390228bf70dac1b6836f2036143481445f784fa292a096cd5f025917ce51885af12e90d6e4f285af12b504b61b4836d06de04b4513835b147617cc4b38dab038228dc50285f51cce17bc50c89e907d60dcc94784d1252d17d6a2188108be704b451385d7927a281404e84a28a2b3e3c6104393add628fc13e893c86b704b451380a1050215d429c8537148227a4a0489c706b6259c19f836386f2286403d893d130e1194179969286b704b45138539148202841409409138e0db41b7835b1a520a0c4e9435b8ba60d6c2eb85b486b7289c1b4836f058705cc610412d825a0cc43c582c314820d641b1835b12cd0d8e51d8a430f820db41b78e3d1a52274c502812f184e24f21acca430f820cc42ba85af0b42259c5028a370eaa04c449e81b3013a1c142cf42c3825a1e2c52183310aea0b0c51d85af0b42259c5028a3707ea04c450c83eb274622e4404958312790b0e050812d0f1606f4521833105020da41b78359146e0b0c14e82a90a0a565c0b9885112ce201c1b142c3946e290cb29940904630bb44e3412d846229040968a430b5a0b0c3e58a3a825b08c4096896701420a045028a4106d20db41a287051fba49441c0c41524d10b0e09689670b5a28ec1618a04846304b44b380a10aea0e4c52185ad0b4e28ec51b823107010e4e14083932812271a1c9c7c706860db41b7828305da274cb3d8d2910a2213451b880711c61d541c982a90ef104b605085750bae16bc2d48a431476281451b836d06820de450c845707d65a4c14c911a814304b46af80a10a2a02164b38e710bae02141a08a42810b281451385f30bea36ac51b83eb143235f404245f386d20db41b785f28beb175c521857506da0dbc51d85b5037a0de4b118a190ea6115ca0a45d786d20db41b785b327ca289c5028a370bae0de450c83eb0be7498426792448baf186ca218a3b0a7229043ea802f0666274c7a0834b05221c741808d031ebe1d3a28ac12d01420e5428a85d71ce2257a2ebca0d0a5628022a9ca570a5628ca28ac12d01420e541b6836f017214542a984cb0a5616d452b8d29066e27522a9c515025a02e42a983411465154e09680a1072a02e4738837a8a2f0d0452b4515825a02841ca80b906f616cc2808d530a5627c4287c07b128a09dc4c64501945a14c44f284a980f624e41f6c27713090dee4b6852b12ca0d044bc85a712d60dec1f589630d6a3ec21cac3ed072a510c4b2852d0386256c2f7891b04fa25c21cac3ed095225e451981c10a5a0e544fd44a987da0b040e18a010a5a0e544ee43f7945214b44f643ed8b5e16b44bc895f05830d0405c40a181420fb4297812d067e02e450083ed025a02e41fc80a107da04b41fb81c7867e02e616081c7082a02e21fbc53314190fb60508d5f025a0fdc51d85390f96289c5028a3b036e05242ba836d06de0b0c52185bb1a520fb44e942c3927a169c51b81310aea027423882c3121d0fde1b4836d06de035452187d91a3e16b45028a37144e301c4f49785127a286404e83eb1bce403206ac93d01aa09f451f40d5868a281404e8e6714320da41b58c1f1ff63fe424583bf13d102866af812d06da02841fb80d5144e16b42d08a05148628dc1a283f514320fac7fe809d12790fd66be8e67135a24f413a8a3e81ab052419f84cb005e0da400e80d507ea040c84644a386d20dbc454901109a24062240c10318410fde19f80a1025a0b040e380b9082a0fdc1fcc5a10b5a0da41b7850501da28240988a150eaa15d40da87c70e750fde0a480b907ea23dc16043f5805e00741b784cb07f102860a48d5f025a00bc00e836f01420fd41fb82c1038e02e420a8a0107f30354267810321290fde0a4836d06de) (ReplayFast.packedGroup 6 0x134c951423181420354012956f01ae0e5403d8a3b1a5e28dc51385770462271c4c382ef024a00941b4836f246a133c907423180f6261c180871d2e6e09e451f40d7804a55bc697823101ae00941b4836f0a5614b452389f1093601ec4c6827506020bdc991923484eb2634012836f13920bbc13a8125246909d61b4836f024a4c8a118c0252ade34bc1b4836f01ae14ac97e8a470936428427292a281af009406a8149194a0d3406a80252ade28b429889e5029232941988d2f1452154c408836906d619f41f3893908a606ec98540a181aa035c050412d86d20dbc61040d781aa0fd41b180251a5e0dbc015852f14aa29349ed8a5d2f425a42015c02b14590356012836906de2662050ca41004a0e4c6038a3b13d200ae9ed880e804b08c413a8025005627c46a98a2d05c60352015c02b0462357c13a9747014214ac29889e501ae04b42298e852e79035e06b82f70d2225f2096c5750fa606f42ef88cb10a65a4cacb94e10b6627ea015cd5f04ea0284015853113ea09f4496402b8462294c096823104ea294c24b82311abe09d4ba3830313e20284012802b003a28342358317015a0d64161431786d60dbc90b850d245109d60158025003a02b417184a90462357c050852b0a1d08c613a96eb004a09d47338d5f014200ac00e8f53015a05246d583f7062e27741ad823113c10c5e012831706f20dea18bc02b003a0c5a1bdcd5f07e202821bccd5f014214b413a87df1cce009404d802b003a02b40a485af1b5651441fb85f31272114c1f580b3072206e43fb842e86c70d8c4fb852f13c90d8e29a87fa862f16bc0564275804a00ac00e85f5015908c61b6836f09360fac1f784e921650356bc680248143009404d857504ea28ec3e980a10726290417c82e312ce08c4a6480d514850b8e0b893e2814309d451d80250aea186c01780a105c60a444e3831706660cfc4e9834b12cd0b8e3ea83010e3a1d2a050ca3b0aea186c017836d06de290c1a0837914320c5c4e39409052634a451b835912ce16e405082e308ba27a21acc17102d61b1218bc37914320d8c17689e905831174b494275804a0da41b7978d02e216bc6108a2684630d0438282f90f9a0db41b781b52992129409581310ea615cc51b40a180f6261c13b893c810b3a4c27384cf246d009605080250ba6357c042837b2e89064e0df81770173067c094408581720284304801d2686357c1f6807b010a0c5c1f680250a62256c2d989dd058227ea05cc0a10c1200749a18d5f004a174c05c81930c3600bc14880a10c1200749a1802b0e3a211c6d940b98142182400e93431abe009405c8359281201ec06b85310461035e17689c081730284304801d2686357c01285d3032602e4304801d01424d0c6af83ed004a09d406b8a430a6201ec4fd40d781420fb418b84cb068a035a13ac24527ed035e304801d26860c0c06b40b9862e132c1f680a10172182400e934306060cfc06bc36906d60dbc8fb91bd23f247f413a93bb0a1a035c37a8e4d06cd02e66af83ed1482276419c80b914250c5e012831707ea357c1c943f58a5614cc5184393944e14e45204317804a174c6b48393072a14ac18b4395944e354c4f4439381420dee304801d00f64d0a1acc0a10c1200749a180250ba6357c0c9c07b2e8d035609885a7146d009601280d503262832161c2ed139109d61e683bf0e66496a0c9c193004a03546af8a3b0142093c28b80b88327009406a8d5f147616cc506851112d903562d785ad032609d46af896701aa290a13ac1930b5a0284304801d1abe0d649a18a410726575c18183f50922071e33f85fc8327028412785a10b5a0e540c980b907f1064e1ca8193068a28520c9c3950c12185c35c8e672dd60b0c2fb8343144900960c9802504ea0dec1f681c714010fb612780a086f70094050824f072909d601280a104ea0e540a4802f06d200741b7848084eb00bc1b4836f1d2a3082012c0a11abe289c13a80250bae259a012c9e9004a0da400e836b06da36ac2fa8a37140a399c1b98a1907d64a0c1e39295044a01f213acd5f0725064e0c98d5f1475064e516852f14aa354c4f8836906de308425f867d0d06294c096c27913190286050837b0326143a050c37b025a064c28580a105020db41b789f12e8e354c5169409139209d414189d51a5216ec0df80ff196109d61bd819313e2354c516812d04ea1e2c2d980b9067e25b21bdc12d04ea064c28580a10a5614c41bd974713ca0fb4280878b29c202e2280c281281227042dd85490506393a1f6c281281227040df80ff19620a0c4e6437b825a14ac13a81930c12185c1f686b90f1602e428a850106f5145613a812d0c12185c1f686b90a231e2c0e343ed825a14cc295827501420a042ba836906d614441f38453090e0fb40db85151462288c4a680b3013a4cdc2fd87c507d629742d38a4c8a2b0dac1b483e708a6145404e81b70fa64cdc0c6833f184d1456a04807b124e247c17997a287db04b413a836906d614441f384530a560fb449c891b0b6601ec4a89441123d0fb61f6807b04ee254a280c5b30a010fb6096852b00f639c41f64511825a14cc2958275032615d433e86e714623a144a695431446144404e89750b6616a407f81bf14ba2934658943d13b114461b5836f2062143480e44a3879e4a2213ac193025a283429889dd00f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe61a183f886d7138c1b5416d8b0a05b232dc3492931190e1988bde8c53106c73c461b882a1dc230bc03f2c1d18465ee9786850b04f41424609807e3c4a2ffc62d143d17ee2e586948bef0144b6d45f580063c6a2f9c0031efd175e0018f788b73000c76245b1800638922d3c0031b3915ae0018f548aab000c7b7455380063e1228bc0031ee51456009825702b65032289c7c12d4914463e38882839307249ea450f8b323272280c67f2dd112a6a19964281e303c435a835b82b609c4bc4815a862709c40ad42c98fbe543a078c1c101e2074c0e689b681e30b241a0835b02b60c4c078828304e20bf449240f181e2056c138892886b70bac1a0835b062607340e8815b039e12a415390eb04b2435a254d67b109a238c3e3888309521dda1adc3410606056c0e781d106b625ca25fc7df26c912a60e981d10ea61d5c19489ce8937074c0e7803d85fe00f21adc70522f609648d5431382b6074c0e781d1232e09648b3430d80063bc2185c13b0b525122164c15b04e2253a163c13b037e547a0e0c15b04ae09b4707418782225bba0adc18702b60c4c0e085010925061e0ad82c9030e126c18584650a02251a0c3c2c902b60c3418981d3039e0744ac6939704c61ec435d87ab128e02bc0d081a72a460cbc3e781bd125224942e18187058e12fc4a7835b05da5a4c2bd858d095112fe0de834d12320bb4141812f2d264cc42c7857d127612a649b9529127d0b1e0e981cf03a247348d382c722e9061e4948933066212a419b8c0b129e579449793e5030e24fa186c2c9097e056c186827d0fa60c4c1858501131e143c1988337066a296c4b78c0b2b1a579450786bb27ca061c524450f816606ec18981cf03a2563413187b10d761eac0d081a72a46272c28782eb05ea591c52c807b29525bbc4f9889f1479143e3e98ef32d2621442ba8887086610c41c783e90a4e15c451e8a490e260424289430d82b609f40e981cf03a256349cb82630f565c5c4eb430b8626073c0e8939714410b260e0815b0a02294413e8942858f0c2c18682c705924f1a280c1cf03a24e5a25fc15b039e07449cb84be899b14e4b5044bf84f209dc4a3449b8382056c18984bf0936250a25fc1c102b60c4c23d8467143912a649483351231126e2318932885f24cc04e896087ef116423989328627030c36a86da838307440e7815b04c656340cc87a3272e17ac0e085ad102d07060ad81cf03a24e5cac687a304c606642f581c10b46205a0e0c15b039e07449cb958d0f46098c0cc81c10bd65dd42de81cd03a21e2c12a41c18f4650ec2d8881682b707340e881c112aa06d41fb8313137a1f1c1a1825502b6026c4d7899f06c6557c4cb415b839a074412a809b02b50fde0e08313137a25541a7842f06c626ba189c6b50625070618983f7136207042ba8d8c87ef0704189899f0b221ad44de41c181e2265c0e0834d137a24843e381b907ee2cc442641c181e2265c1898921037207044d887d3133e11c42ef88c111c61ad4a5889bc8383004c4cf81c10c3a182c30c8613003636342d785b10b4a269c1c689bd135e291419b849b0bde266a24dc46d06e6491c922848907d6268a240d27f22420a9c8e8446b83a607441a493f688bb1d843c6442f836a0fdc42688e310a22124403884f107210bc1a181cf026216243aa83f9278205542aa89b9055212646818899132a53fc4d5442f839e0be417689b91a0626521fcc58906bd0fde1a081d3039e4ea417582ed27da2652078c1d303a20d1c0784313936a09f449042cf86260b3a1b1c14506c50fd63ee874687e31dfc3c7877c850b0a1419743ef8daa545a1f6ca8514fa14cc54043958c92087c9e94053a7ea014a1c9c6cb16490deea01890318423b921bcc199034202ac0bc436f86822d8a1b6c0130ece1dacbda436b89ce1344951436989c6138426692a486c7074c0e8876d065d0d6e492894f1252564c49d4359836e164c2388dba862f2a6ca4f42ef8ae615b43b085be85c7004c0d380bd018232dc09442c386820cfc5b9427b95de09f413c8a7a84eb3c3c628401d8c5e1ae2009c01d002508c6314837e825b51840d088f481af1f6cae640d58f561e32068d2251fe502863ab81bd130500be3ec88ec805706f417c80d0804b0d0417c8ef2803b357c012836906de13fc00e80a1005e09d4012802b2f7e28b406a80d714ad035613a802500565efc51680a112da00bc00e8df3148e160c06a40d79bde0352015c12d004a0da41b784ff01ae14bc13a802500560d8a096c0a1005e00741188a31020604b213ac0d7004a0da41b7852b0a6609d427f8a3084eb035c29580a1004a0da41b7827509fe259213ac2750afa08c406b852b0a62279403d89850142186c0178609003a040c9a182e305860a44180871d2e6e24e413d8a2e85c700941b5836f05c6143486182a522a90b8e85782a522750b0e012836b06de47ac28691e084eb06dc06b852b0ba600941b4836d06de13fc5148d291be615ac4e885531df20c04ac989c481af00941b4836f01ae13fc513423186de0094b8e40d78142259c012836d06de035c51d81c30bd65b343df879f0fb206d4520856b148628dc1a1859b0e063124b6840d7899602844b3802f003a163c06ac103004a0da41b78274814300941b4836f1a5e0354050956f01ae28dc5138a3b0aee08c413ad2fd214a) (ReplayFast.packedGroup 6 0x7160e2858f122d07165ad857716ad016e00385cb0b9a17446728ce70afa2d52003c5cb0ba2001cb2c805b038a0d9478b84191cc63d5a1b2ce5f00b5071600385cb0ba2103c20b841306ca12340e243658826103c02d8e5f07ca3c7202dd659000e016c207841306ca3d1478e4365acb2016c207800706ca10cc24e8f3c8867172c2e8843286cb596402d80070b9617441b2843387c212321b2c40f04de1e943d98f751f0e1d1c39683651ee22decb3a800905523a6a1b2c5cf0b9a152c6ab405b800e016c78b84191e8a3d5a02dc0070b96174402d848d1eae23f420e8d9880b7001c0d785cb00b6183430286150c320f847ab8f5d0baa1fec629405b800e15d43d687a507c23d5c31a841d0d723664129878c800f0d943db87a50dd6016c2e885cd0866100c0038e7f1e2d001e02d85d10b9a10cc20183650b96107c6cc848f04de18942e885cd0806361436c83bb04a23884108803f000d0d9602d85d10b9a10cc2018e5f1e2e10643738f56838b071478e405b80b6104c20b840f0b9617440e2848f1e3907162e585d111fa123c6cf405b8776104c20b83650db21154373826f1b0a11ac30783e11b22094470b824b00b63cd40e282111cea199434c88d9119a1bbc15e8f21104a0022235c4550dce105c2358e7f19a511ae22a86e704de361400d83bb08260d9436c825107c2385c12581c50c4e084473a86650d321f9c46786ed0ef51156209840f0f6e1e9422a8f1c88af2ff43828bfa88ab0f8c37544338c1a185430c877a80b7188c3138e4280af016c02b442f8e321c5c3bd442382620fac211887b10fe22c421887990aad0fde36a85d106aa3052106c6b30f9e19c43bd4205840a08321c8c6cf0fed0d8e04981272be90d6e17c83138e0a1442165c5912d2507961388277172d07069aa8e6c804702f4060874e803707041ad801b004601ec0ad81e504e2252a0f2c0f106620c4c49581e5128632cc234892e83cb006c10a835a839b0af483441578e361d2a011c6c90cfe569c2438022823f06fca2480ff017102c62c488168037047c058801b02ae047c00d81cd023e006c0f289fd08da5bac4ef41e588b61184b7589da839b07344fe84651415073622d84711439055e510845b141d05560d9859d02ad047e49980b1128e006c497845708aa250cb75892a8163006c1fb892f08ce27f2015c4ad0a45006e0ad8271016200ac00d8919128624a41b1893f0afa04c4078833108d6253c3e99693114a0ad45b640b182b609c4015835b003624644a186b51002253a015c01b02b609c4078815b03a6073c4a1826d068e0d3448e8929129e1d5c05889251ab2126c49d894b0e0a00aa058c0f10662056c176828305963bca00dc35b00361f7c078878b27b1006e424801a80530efc8114023839a073cb9a96b28037074c01181cd0c16184c00d802913ce122cbba8389076a01fc46a80b1023e23441e0892b13b627e44ac859d013a384a08fc61919dd02c60e681d30052008c30989e709160ed446a801b0c160e2403f97750c3202c467788d1078224ac4f189db13f2256438596fc8163074c0e689e70bca15d40118613076a235400d860b071201fc30e802d0a0a168424c84c903a6073408896b302520bac11388d1078227ac4fc881712b100a63ef85cb01e20cc40ad802d0046184c00d80ed0206070cb759775076a17ac2ba85a109f22164058961d0052280c4fe895d13b6281c1c886c3026206cc219880502a900a60ad80b10046184c1da80ed0052095c06280f10662047c4b0842f03c9047e078833102b621a48a696d311024e2c45988e3023e5e6c4bb411f87d603c419881d303a21d540b685572782255c095897306a20cbc08f8ef890d3074c0e689eb12d228d404e83911fbe3f24153902490b3056c49789191266253c49f94b502d92126078860b00360d6c3ef8313125e21242458389125653f40e981cd00fe0dcc9b28936909303c40e981cd2d5a5222036c06d195d211e33c86730c3d20de3c98178905f09f453e482b818200c2413c1bb28e5208619781b104b6507a163c5a9058d206605580a9023120464089574902f04c4a0d96712cf52046215875d0e89110e34f86350c8e0f541c48015002e0ed41db840908861f8c3b2935f0f7a1a143ea8892863f0c7c1a7480f89f24f32335c5a10bd6065ca94417f869a05fa334c649043e0f9434445f18cd617c4334480d8c965b7a405c64100ba09641cf93492c71202617c8c572b2d004e0098ee08ff7004c7a447f78026541233bc0130ced1fc60098d408fd7004c65b43f380260fca3f4c0132eed1d9600987648fc7004c3f5413f802604fa116c01304591f3e00988688f87004cb5f4793802652e23c7c0132e111e260099778826f004c09b477f802651d23bec0132f691dee009946e8ef3004c5534777802620da3b8c0132979128600984a08ebb004c6d3475980264e723a8c01329051d3e009952a8d9f004c367473b8026536239bc013279d1c5600989048e1b004c9f747098026244a0b3c01302cd1bd600993a68db7004c3ae46c180264cd235fc0132665046600981188063004c018461f8026187a34bc3432cf652141f8404f890a013cbc242cf909e212c41c883f059d1a569a88d2726565e0a349c6fb0ab61322348c70b0b1a1de2106cdc11c72083470444e38f561baa077c1a301dd)) (q (ReplayFast.packedGroup 6 0x4410406d800201b23a2c00110190d8e00083628e77000440844438002110a389c0012f491bd60008e9e8ddb00046e9439d80020e721e8c00107a10c8e00083228d9b000453f40138002004a31cc0010c71130e00084c28d870004bcb46b180021b3209bc001026d1a6600097328d0f0004bcc465d80024c1232cc0012871187600095068c330004bde45f980023a222e8c00126c5173e0008e6a8b9b0004a5345cb80025502071c00101c51706000873a80c30004030457d80024bea2bbc00127a11536000891082cf00040b3454b80021d12269c0010de9122e000935e88d700049b640d98002036222ac0010f7906c600081b0801f003c5f24433825e1d5c2cf42c1837e3914094426f8f121d2a0d7c00100da0ed20d5d54d08d5069630786f705d25d54a2b419d80c6087ca2a418b86865a4a05ad54319d62b642328d0e8017183c3038688801314c46a14007902a1f9cb0140058c0e1a1a000c54d0356001c00081251bd500060058007000206ac2e885770866122c6fd8dbf00121344a54821d1bb6370c02e8641016a14146eb8005007e53ecaae40b59cbe0022005c1ab024a001c6f585d10916002428694a91bb5001e00085d101da11542e0800b2952397c28280070a1a3d4415e8e1c800f000422a84d30b96173c2e88d191a7e001465c83e517d215f2002c5cf0b9634fc2e88d19033a0cc400280070581002e2e080ed0002002cadd87a50f661d1c13785cb0b9e14142a5807b1695002e05a87a50f661d1c0d281af0f6e09a400585c101da00042e585cf03162cac28283e10dd60c5a2e0cfa9057a38c22becf87057a389a0d2c19d03561eec0d78e3e801702d40ce81ab0f7606bc10081a50016018c6c5454b87760f342a5419d8a9a06747218f0b056e15dc6fd419d8afa153470882bd033915f62a682b9057615dc6df421d843a19246ee4577824a06aa000c0070002126474b848a8a9b06ac27ec2212cc106ae0028edf09fa3ac415c82bb035513f600284fd049e383227ec4fd000a3b7c2e680070002172c15e854d1b9d13f6003878b000106ae70687330bf106766e88005024a3ac20c5c5cb0b9e062c029800f9d3a2fea002c0050e660bac0d580051dce0672002c2f70aee001c00085c11c860abc7088173000a368c74b8e2b0afa037417587a50b9e1ecc30c874b0a1a1cc43b48bef09fa385c1df800e8b8315dc2be80dd000e000474b800505660aac7cc86b11e1605cc30c850d0ed2132c27e8f350c5a00fc1df837f10ba22b417c85428afb15f42e08eac800b001417581ab033b067409445778aee390c15a8dbe8aef0ac41598dfa800b18642be800700023a5c00285771c56390c70384d1055e1cc406e8e1102e618740218e1709fa040a30ec5d1295238741df849b1bfa4eea2bbc00700020acc1558ead1e1603740b98769000e000426584fd1e6a34941dd83bf0aee3d42002c2eb0f6606ac0ef82e70afa001c0008e9701da09bc00287350cb20acc6dc8f991d5a05c406e92ff0522132cb36860f1e6a2f541e692c90c3a3d4232cc26f0e6a03b4002800700023a5c17587b30356077c1738e2b1c8635ec70384d102e2037497f82912cda183c70b8bd5079a4b2470e861d91ba4eea30ccfa9056638c22e0c2b31c0d15f614e82991c8515ee32486888aef173c2e888308a971dcc2e785d12c9a3c4224dc50d0fc9122e2e685cf0866598c22a8de487a714f42998ccc86cb009c26443158e5655e2139c6590cba2c820d2c20b04dd062e2e585cf00a62f92099cb6f16d614cc5b8405b8a6a34fa02bc1bd0a661c3c40440078aea1eb43d280570f1a015c09980070aea06740d285cd08d6547c24d40578266001c2e6805700b60d1c1a6849b2cbe06f40c58d0b190e564c63481ab033a03fc18081288317016c1a6849b035606740c582eb2965062e099857b00b60d3400383312cbe06f43e98347191a1d6c0c58c7100ae0d74425883f26e20a04a04418b8e260bb4141818b06b9016e09980070f6e06bc2e6848b0d6a09249a6805b0afa2d7c1398b2880b7341c1398c2a80af0cc400385cb0b9a0c541e9813300ae122c02d80070b9a14cc17c953b0d6a0d9218ac3310266001c2e685d1069a597c2bb81bd0a661c3c17c88092a7633b42328ada826704cc18a834d093615d40d29526862b001c2e587b7035e122c37681338b96001c18a8c89066604cc2e68d050ba23bdc2a596571dd90c562e58007062a1606616827115a90c563d681a5108208ccab4848a8267172c00396750c3a32242e78cfd0c320ccc34c8d0f0e1e1f34099884b0b020d72099c5cb0b9a3414099875b0ba2339c0d785c1107e234c18a86bd0d8608ac686943518591a66b3a8619000e172c30e8c890aea1eb43d286991a221e342e580072cea187464486190d3234443db81af0ddb1ad41248d0d269a09cc61646998b96173468285cf19fa210ca048c6a8c3b1eb40d2832b06920d1c2454619800e06ac2e587b305d60b941768c6a8b0306e456a4577aab2345a2abcbd10af62f2224ec01f00f9126e00385cb0b9a126c6828d110b0233ca24dc49b0b1a15dc685449b99f215ec678448b800e172c2e6846b1a2234142c48b5c88d7118c5b1857b16b5118e2be85951a1511567cc82bd1c5510ce05a8dfb1b7e0a9c6e540b5816a3ab41528e4286cb118c5af857d1a0d) (q (ReplayFast.packedGroup 6 0x103c9669035082a4a6a207c40f12d50bde17c82f7179d283e27b84c48efb1f6c0e986e10ef928360f9935894174434692920894130844917480f867e2e023e0c5bf0b76157428244a58f8212922b8c573101e15c23bfd7070efd27de176974c883b26a44fb841d1fcd281e2179640940b27cc5c0859716dd280ea9d8bca847703c411d832c939326f40d8499b81ca06c24bac9c92d262eea1e1c3c312ea452c14c91e692eb25d414c91df077a47621e1c3c313360a648eb83bf23b90f0e4ba83c907860a648ea4a018412370202dc05b1a9527464e88dc093ff2c4c1a18bc08ccf009c0a0866693fb0d045e849fb974e54ec4f849f9822252dc3da86c293ef26a490749f5995631ec65682f118bd27ce2cc859d1a9927c65d18bfd17f60bc45d749eb868227aa4f7c33713d527b61468dff051d27ae3e38d5493d31f1cb3b93a8929f5ea43554105820a40f496f841b254d0a2e4a78cd8847708ec145832a8ac7158c2dd49e593ca14f4b9c49e5969214cc5a849e3823214924f0c093047d277e0168e289397174caa389ca93bb0c8412a40098a6e14f400446938d261422071c0e307a1272e0c1858d0b1e2d8a1dcc055077237224b5c9cb252625aa4edd4a9030d0d661ac84548e7b1c1429e873d004927660de853d13af0d044f748d591aa0efc03f49d5839e1ea4390854c93a71e2421549d1840638224e7c31b0d61273625c85b480a71d1402941c1838235624e5d29b252640524e4cbc11776165458949c7833e026436049c58af2164c58d44a38b22128a4e1c4c506f527060a181410edd26fe1a986c1006206c407282e8937b04fc42d49ab971226ac7e349b9881a40ba207c41d081e10648064583838a3414679858316b9071658181c48b1726e458a858b162d26e62c79728904b2fcc2c38b1c8947167458e427f904a128c13f9287078a4aa2251d0850786128a4dac41f08363dda4d1cca3134632aa4d9c3c9079a3df2361c6c32f4e187a4d8c3c926c126be3918654935b16ec75e85b493572e2464d49a99a1248b420d8ff2934f1b2c7e549a38a66329a4d0c3510361267e59082f51621036606c80e30a09267635f803101b204a24bac97507860f24893499ba26e44aa349c6930a09248e6518cad1956015c65348b9924622e415990be8efb17343be42e58e420b924ccc72128c9265e0d38ed2932b010403e498f8e420ba24c6c51d08a90ea61d48e291995211e3b58767108d261e5d7875717f926164ab832e930713948664981811a11424bec6870a0925e63d887a30e9524a632397a688d70d4422a846b125125de3da81a90a4d25d689783bd227125ce904872f253d25c63c4874692df0c0c2fe496da4760f2c906496b881a40b24b4c0e11111259e3b695da81af1e2406b4965a6ce51324b1c6872791253e63f894f18c5138e3cf84e280a701b41db400f80a6003a32ec06b03ed15de2bb865c92c31c8422a495986aa09949a6806712b1257e03381fc910b007c442495da22e43d4154904a92b701641f349598aee07f2211c5870845255e34e89298ece187a442c01512510d6644287230c3d06360c6835890f7234403f83cd0d571aac43d96f122bd2556468807f0796279a014c02920160f1c80b4029879a00a24a9c953224e0f1c8984953879a0efc89e49518376209c3cb88fe929f0bc466b494d95e62bc455282f11561252ea31832f0ed6187a4a4c3550e8a4e6a4a3cff10e5a3fd24a2c4f309e24a9a272c4e909d6139495647258e8a0ed2390c7250e42187a4a1d39112851a9e3538454928711c457249418302587249fd15d225e0f0489c493d8d42187a49dd10b222613bc825493981d6145249bc455065e173439449358f061e1c22a4933aa02123a496c08f01891cc6496893325021cc493c49338e5e1cd493d49319262493c1e3924292630efc1e6925a925f2c04813926f078249523a4c7890e9124b690192010e5a47fa116c1bf045924ae0ef8dc10b9a0b7c1ce861e92330bbc2db487d90fa2464923492980421f0a493c1a1033205ea492c16b02c606c2491c8b920a5248603297ad16f9247e90182bd20f5246643e8918923b0374444491b86aa0974324891685170a2c30f488d911a49c248cd26d0826497a48bc68512271e24269491188a2124a487c07b00b1242609381210d31241609381210361240e312963d1cc90d8e047836291ef0b4c7cf48f5ae1a1d72477c2b5224923b63ed958f0dd523ae3c981b091bb0374018459f82621d542cf48d78342069c07548638d7e218a467caa105ea2b22466c095036122fe62c97490a6a4c0245cc2b1056a4542459c26d153122b61388ac091530bd463148a5812a02442e8489f951a09b453a488d857a424a444c5cd052115c63b28570910f5efc346488386a20db422a4881a70e511cb31487b8d560af415291f090d30a9415891c890bb42e48a582a523cd21660a08849827a00c238bc74b0e2e0a42402c049023a048c34c8805015a057403048438c5e392a412d2852571044e08980ea90430d4c08781b0902f0bfca7440cf9a3a033a408c23d02825242406c6e70c5e5432402c01b0d3201243a880ac90031f64a3c47e583861f3e08881288f7b1454135406b80d6019c0d847bb81d21bfcb0f47b7a7da4f2c26247b39e120a9c74347ad85da3bca3d2c6832c6d1dce04981b08003) (ReplayFast.packedGroup 6 0x1b0a4f9d649152e27ca1b5cd6306d64ab426792ee93e70ca419386fb2d0515fe2c1857f0b322de22b6c13b0ad90fbe5d783ef0926103a0c1c9f3030528463d487b106b1016e02d8b4a890328442404c979f7610548484c8d882a452230ec61d003932260c080ce964b2c94bb14a119422458c14f91f294b74ed44e4c7a90f621ed41ac49b380aa26cc64a485b8d3e216a4d0c9a10521016e004805a8deb0d5424986f519f5135e26b92a08deb1a7c21d89c887df1a7c48686f507dd16de6b285b7081d22364468a5b22a20aec8294b7f960a02745bf416b82d6058c3764c878c0618343078f2f133131ce1b98a2288eb2eec5d48bc108ea2c4a2b9c7650ae52ce617c82ed18e522a64548cd6933f2ce44cf497593fe25d263fca7718be11dc5e54b3985f60bcc59c48a39396228c6884c7b9ed24bfa63bcc77056a0a748354c77a13a0a6c8e941af80da06c40d780bd006131c617682f918ed1dce3908914811f023c3b94c6f81ba1ac21d8c3b107661834b0c483190620edc00f80c11aca4d2a60bcabb04e2305a635c43b036131a61a08bfc8d530c8435443ad875a16d24c0c0871301293e04b8a4e98c7297c1a18a8698bf11b42348a80938f069c4e34c57812206c2628d53f2c92599a60ac4b51ca1289660a8a2498935a4c5404a918d3202b244fc89f15212e364108ba693cb0214bb244c18d0e1302407c9e5101d2bee9928afb15ee14bc5824a438d96290a548cb8d14e909b6511826d152130b636587f698435a244184c1f85f22fea57dc5390a562bea60ad64b1cc22a02354c6a90edd2fa6bd68be89817266c14841cb83962df2488c1111cda5e9c0fe447b8c8e11421c2c38508f50f661ec8910980f37a45424bef8e420b9a5f4d3cb0762392432782e6975f1b545d74bdf976a2f7653a847117752f56390846a975f030c13541f98c9207e25d1c62f27e52e5e22a87450e51251e4a38ff697270ae48fd4b89a8220fc25c1c15f00d50396072832c8397072c88f82af22bd247e48f910896fb44448ff82b9247926a64cd8292883b10744d4920896f711242258b6f8f6254825b6c2b7054243f25adc4a10891159e2b3850296b30ccc1a08c8c89e313c42724b5386820cfc5a94b4996b60eda54ad0c507924c6a52dc2b929bd2236446911c92d711cc54a440f881e25ac5ac8b488a1f143c5b74319972a00c216ac2d5063206c2321c6af14b5134692884e709a24922067c643019d0dbe19f836e9373106c4dc4b6ba48a491c2088ff896c71b3c3664b5ba7621d123f0c6d52eb90e763f0839c96b3107c6b54a35833e28d2264c509099214125abc69f085915be3b2856e826b04d4281499b81c2266a363c6c70ca9254e3d48e54927f254c49f471d8e3a1d1a577c2032305235646a86aa81a348940688aef08263faa360c2111a4904d61a986c1085206c409a85ba9343039407089a1051d13262ae84c88d471a8c2044b119622452a5aac20f11f12d464bc951a8d4f0924384414b82961422351c6a30d4d294e4e186aa88cb119452942e985120ba25a4d00f082e4a32232d39115ae11946744385870a11c42378a829683032c28d4b318426083c8a74b2585460ae487e4b1d8c4e58a252ed29d14ba4b3a504ca0922192c4647c929890d703744354b03938609ea352c44b089254e40cc81a70d492c061a9871d07391b0ea2286c295df48947f34ab1aeda2a9e5539211077e48723a4c6b70e912a9e1e383cd24092a962c98b529533295400e4407880e08441019178951f1f543a44a7f873a1ae253ec97706b125861a9896094e71f541374a4f9e0e293a52ec415206d296e35b89d28c9b1934a9c4a59a7920dea52bc5bd2cc61412283c5670a0d290611b8a4094ab1834302868889e74aa486484f325ed294e56a8ce708ce3432058c0b116bd29461ca932d07cd293eb1583ad2bb90016307800489ab13549764a4d833605da525d33f2b61292697992a707824b0a139c2731706197c58f4a479b424e0a23dcbcd14ee11ec5e54a458f521eac32a4a43aa5a1d62520c1f30c3d28fe390877e8de3142428285a1099102c668a80b11a0d072637881c8947b1a84a7c4a3ba6aa194c25449c38996270a51bc2d30b9a1c321bfc6251ece0dfa51ac19702ed240e1e5890291071f6c44144f58b3613d2500c10f2e3d1a463e2869085c7066417147fb80361fea09bc1bf026d103e229840e93ab1e844ea494589d625124b4c1a912d123d637088f4834b1bfc0d244638b26118a3fbd58d0fed1fc630287f08f1f1e3cb90433d8b3a0cf2384c01b0e11274650089d0836f06dc9d0481181762042519c03f2ab928c61eb9430945f0f746624a2d837e4e4a514c3451bc50e860db83a0944f2d04736433b8676542a19ec33d29e1187634d861c8ee3074c3b84a25ac962f2a386c6b300361dec386865493e7272c4f98b6e94472a3c5394a21a6ce07ccb7a4a1f856e0ae48454983818a06c211dc031027b04f411d44f189c2260a272c4f109ca3a0250ec1bf27c2218a278d2a7255613c48514a19ac92598a50bc08f012617424c1c4e71305129e2538a16917322e4ac34a1794f609c45c94a15a412420c2799230913f09dc44f449d802e1272509cbcf0e0a2f42407c341101d284615c82a32205279619f89e48dbf03c43a894c285cb0b940e782e08843108436f85de92d7)))) (q (q (ReplayFast.packedGroup 6 0x1de609f85728e0308d468f464380ca0f6ca2c44b78f4232ea254c4fd0952243c03c806514360ed425b8643024a016410d82fd2a022314325ccfd12a9190e092837b00b20bf42bfc18110f512de02c821b2a024c02254c3db00ca01e450d8401076e01641ed8491086e10fc0938121024a006c032822104360bf403a95250952026c6e4889b0d321e4c3a644a9803612a4147887b260112a61a88b951092226a1d4d5cb04a901e603c86af0d6e006c25483a913a612da1d4c7a30776543c24883a90daa0c5a25bc3bb092e09fcb9280590daa045a254c01b0c86049c092801b00f20eec35786b7095209fc24b84910fb200bc4008d0f13f229f465588c48953049c092801b00f21abc35b84a90fb200bca8785eb1aa60d5402a8c95079a37c47d984eb118912a602c86b70d5e01e41dd8497136612a4092850916ea088417e8955111a153c0c0972f069a4d5c0e2448d8c9656921d4c3bb09221b542bf40798036190c03c804112920ea4a21967c875301e41d489492602125c12982510daa049465b407992920ea403c969d26010fbe36a952e80f30ea44a4807907de045c5a143ef84f2086c11082010daa123400d87b90f461abc35b846f096e09243c582630332069c1f786c313462c4225bc2210daa123400d86cf0f721e8c12a825f046a0494090812700e201d40d887790062039c42e84b714b50ea6685944312921ee4090812700ee2a4403d83171a164f6c68b8949024e200403c87b1296e01cc03b802f00f60f9c1d486d300361ee41b1825f0f621adc2f288fb0ef21c02685c94900f20f9c24986d5197301ec18b49499972252403c87d92a1e124409388011a1e4c0265cc01b12921f6435786b700f64f6c3c08961060932ae260837a94fb006c1aa87af192a29f465c4949929211bc24b812504f24c04110821b04ca0924446496b84aa57f43b18d0b0655252603c83e7003601ec090812700ee01cc37a83168f07088436dc21b2e6901e603c801b0c8517b6a92930089531e2c0788d4a8753598412a423b8d5e1adc3c1878712c201ec18240798d5e1adc02c822104361b6c03c8ca70fb2006c3f093011a9654942f6826880f31f6402c80650d5e1adc03c944307b64d4c2f3801b0332066c11d83a9095108ee3c583db00ca1abc35b8949047611fc9a546db921e016410d8ca70db609244b54ca780b25c94a8081168db7329c3f086da994f092c4b5c46526011f861aa93008db70164110825508de006c6aa821b04021abc35b812505fa4c0454482350466540436d89ed194e32ac588853912d51b6e1348f070db6103a254c64b0952045a1d4c7b1022e501411a83a90fc125263c0878506b21d14b0b46db8f021e141ac8948847709541d195010db608ec9a580bd105604f4afe4d5587b6125a6a9c06507b651646a5c7810f0a0d643a295a49a8711947cf4c5b86060c5a54fcc5b153d1196a19846493bf1c24a318d1e88cb1194bd686032c7d12a61328d1f09521ec44ef4d4189ce13a485b84151f7d34fe3ec88010ec2066c2e745ed833217b23f1c7e3296d34be49496ef2ef5344668885871acd28e66928a389a535774352423b81e2577404b823a9a4f279c2a7951903892db66298c590a72231258aca5f2d522a124b5c96b16da2c5268fc51504c50a8e151909324e20aa48e64ccd98062fec2ca8b2088df3334986847308de2b12049c09304a92e3e9a88254961f2c3c04e8b8e9a3b3f4c82186c120293466590809d1509345e0e187d92f612f66bb083810e5a401c5ec924e9a0f4df42fc8e8b020532e662c97490a5e231226bc68709ad02c6058827d2ba90e061c0925093c31f744b8417d82fa4f0c4f04a7f8bc629fa268d7611972134213ccd0704ee09e45634d0fa86658ac67d4d0b8ee20c12684c0a9015600c2683ca7504fa2ef22bfd4d1022d143ea26935d1f3d07160e2857f0a1d341616980ce98231c846654983889611240608c10928701ac16c898288cb50ccbd687092d1a098a151c2a320e20aec8f442a385420a8c85f445988ca250c22c47018fd21b6c380417f8b6605fa49cc1a7127134060d0819902ed0ba672e82e8997f2afc13e8cbe99fb0604282473984ca1c2413187b10f56145406e87389707077c0fb8dc117064df267cd4d119e314549a64ceda76a1ed45084ceb812258ba174c70904c6069c174851499cf0d445a24ce589f24ed2572c82b08a125ae84f8d2520a511664b58ae308b22b92415c0bd1055334e07f817e96770ccc59d4ccd96ea4c4c65447c9911a3cbc3e440d58f460352412c9c51049296e52d8b4a999758d41824cc58a7614b46ad49af875626ba635c42d18d532ee4e48524997339ec26784e7082a4b4a61cc381192e0af461c4b25a3ca10547f14381870240223e4cb250f9132de984888c82d305a40b081b091871e0437d88c2931b191436644d79bf2156c4c684d6995f286c7258572995b139c2678f94991b32347eb4411a52a104480b4ca58802124c1d293cc9947544499486fd2a7d2c569238d25223916662ff862b0c4e4aba2c1d12511f2494226bc68727990dae1b5859b0b322f421b5cb230b2e2c521b4c36906d5105e20b841f248913561a0833319250da61b484d509da135a26ac36909aa4aaa287c1c50a1e160a64ec89926ba0c12508c1110a4a1e845084c9b83be4cb46e085270f42) (q (ReplayFast.packedGroup 6 0x4e7c26c4085936e2df413d8a97010913669ee80770eed10d603d82f9161110ae4cd828c8383289c73688f703810e0e1c18f811ec10f7eb9d8d1082ff18d4438817e87ab06b43dc934a87470e8c36884488707425c21a911e85b74d2c22586d1076d0a8eada800a8097002cada823b0016012c73f95d681632b6c13e8d1480a338b4866404b801608ec025824f049201440928e7f05b60a8c31a86b90d3a100450d87f911260f541c1850301620d1c9c389e68163126400d82eb069e0d44a23854b07be314c058954d0a9d0f7e384934d19f21eec0d0894a87ab1004449824f0c6a0e3400c83d5068e0a4c4f343d5869e2174a2381c5098e136216dc63507ae1b5a151c0510802002c31a87f9024a08ec0258249112656e41c184f70fea0d1c0b28c5b0e124d345b0893880a3012c11d801b001618d4357878b0f12014443983df08550146025823b0faa1abc124801b001618d4028845928660c5c341897080a3002c11d86af0faa014431a804b0f16093c09295b90a061fb4b7a89e68097002c31a839d0d721a84025823b024a0a8ca6d82510a060e7411d812505b60bfc64442e99cb24d3449380ac8547095418181dc80a3006c31a849707be25c2025c61d0476575c0058635073a1ae4350869d0802286c3fc88930c3a08ec092805129b6094402584f7054654fc17482db801618d435c86a10802049400d831705b6341438442e985fe0a3c06742a3803657243bc85ba80a3095402881dd05fe0ba4680953f26960a3c22c82a285d3028c174829105450e7630e823b2bae002c30e8125073a0d84237888c873b002c31a823b00361abc3c4861d024a10ac1ea868303ba0c5ca9c845911190ba600d80a3073a116216dc6b9143610043f8979f0ff50986031959484771a9c092800b0c6a56d40238e7f071a0c1411d82db062d08ee0058635008e0e34ada86a7146239fc174824f024a006c357823b19060d243c58503270e0294130953908b2279a174c6a70016077417444b5804e03ac25a840885d3002c31a8047071a56d4039812702421a9c5188e7f07c61bc400d83052b52137c12a82e915221a6416387930062572c3768b7b05122d6a26fc6a7001656d41f18635008e049c1c695a9060a01cc37881250036092c35083630d72029439089bf00620684074828909be25aa37aca9104a91bc635381250016077468283048d4f56ec005461d9cfe002a250d34f26aa260a1cec82b09424d2a16dc3830c6a1ae43508a1b0ff20d4c132934d05a60b6c16c81a103321c541ce80eb09ee17a21cec39d0d71137e5b1850288df2dd423744d989b24b6c26f90ba89b342fc96e84d925c9160ea31834e8af7008c22741ff83d21d6206cc75903fd002e03c8733044e0484092862f2a1a03641dd868d001615ec6978301062e1a9c4d140d980f2089c13c807907ca089c03b80730b06575c18083950c5e1bc41248733024a0c5c1aa950101b21c24a31861d0f160d3422c85091a4d1bc603c8733044e0494317950d1366160a36bc01b0802392c5ad84588b07006c03c8227024a18bca86868d060a20a49de951b00ee39b405289c3062e09ec43587f68953125c13f40a598220c1203fc931014a492a03cc58300fe12a403c86f50492286c378945728661b5a37ac58300fe5984254807914361bd4378c6f1062d1bd609280632c42033a378d5010daf124413f82788bff2d141198b848b07160c11084a90dae04942ff46d78b0601fc98045ff85fa253c67e81810b330dec46245838bfe01fc10d85830492098c0928199034209943d182530662540425480790b320d1c0bc94d104fe15d417582fd26a64c24b49828a8b3317fc254827f0436160c12482650f56098c0d08079069e0cbc03f81250da61ec4a8082fd2aa6270c67e8cbe8b07086ca80822100fe160c12582650f461244092950f196d160e10d822100fe12a403c8255046a08cc2ff85990dae53442c146d7824a293a2c1c21b2a020884100827f190a160c2008f070f922f64a9e459984360884b9a8125043654041108201168a24bc2c193511291160e2c185990e0a1a6e564827d19b517fe10d950100fe12422cccacb04fa33722bec5990bfe44cc311913088832aec13e8ca884c3086c7e540d9803600c41b18d1e80ff32e406c807f0f46006c2548121024e01cc03b93d90dea0f9a06cc07f29a201e403f869b1436006c25481250242049c039807707ce098406c86d684c31ee4242844103621e4c3e040d989520f9c03f87b1296e01dc03d8073024e048409280790ff218dc2008a1b00361bd406c82610a0a1684b318cca84c301e403f8a1b08021fe431b81250242049c039807b00ee12a43d894b707ce006c37a80d9296e09ec4e18cca81b31ee43d587a30f62006c13096210afa033c09f81650b7a036437846db86aa0c5a03fc07f00f21e0c127824914361b6c039830103fa07ea527c26504d2092c6804783824a01fc25487832cc226ce0c383011347033c0c089c30a0a09ea3c1c78300fd2556415844e929330e45b5407f89fa01e41dd8a1b024a01cc03d89490492094c03f81fb84ca0c5a03fc1fb2c4250ccbc78b0904ea1aac468807f1a821cb43608c8c929301e403b807b00e604942548a1b060a39b4067962113860c5c13d87f7121f21ac06748fb949e095242ec1830b7e153a424c3510519) (ReplayFast.packedGroup 6 0x39e55480e6850f0bac1438c492d262e6a143c30523160b4c4f3423f944611c45cd4113824a006c35986ad009208b402880d7060a1c8437483530dc611540df834704a60924039807707c20f6c3c98837146e224c282837b022633c4253422d8d6a012a028c04b0092092400d80d700a23764271834f060a0a1403980770062050419782d3050e01643864133a2c2080c8c940518dc61ba4b7586ad0d660124129824f00360d3c182872112c211ac43b831b280204942dd83bb07c2142435585bf09e22bec0c181331a3a014404e8c048357009c09e823e82f748048fb91fb1fca45b431f890282d709c4615413f8946137c591413587be06ac5ae8b810b0a2de2052d389171d012602480a50d6a0212073c1350a66039a09acab315ea2bf456f883d15a103ee5388a7b15022a1c5428c070e2206f447f40e795fe2b8c56a8b07107a2ad2052c38d073a1acc024807b027e01dc03993852dd605ac0908127060a0d4c37a830506a6049c09086b3270a03ec00d8363006205ec73f8a3101ce397c00d86b30d5a0c1439084e3026a1c3414480a4826b0d4c169822c81cf06840738134845b06c425a832b0d4a24aa0bdc5090a0a3d0c2dd855b014505ae024839d071a01ec09f80730d664e1449780fb803604940b5880501f609520b5c35319ce2e9c757413f80f60e341ce8049003608b412580ab015201cc07f82c7027e06fc35f879300620c140bd835302d61bf43378e5f0dca1b844be877a8dfb006c35986ad060a1c8437e8a3109ee03ac14482d30e191bf61f3886b0ebe28ec052416b80361acc356872106a6092c37486e30dce121c1f083db08aa28dc0b5897d275a255c3b7422d871a006c03b807301fe08b2210c1bb0841137e2c98bfc871b0e3449884df073a1acc03d93850d5a012400d8937060a0d4c390805907ce19bc245877b0dfa033a49bc6b3125d24c626f839d00f6012400d86ad0d661b8c37483db0dce4e140e583052b521c8451b80ce89bf0e74359807b270a01cc03b801b024a24dc4ad83dd0dc2137c3a880a900ee006c07b8955126124de092839d0d6601ec9c2807300ee006c24384df0ea202a4498c25526a2048c08e812500e601dc00d80130ea21e4c4968b951042118a47bc82913310f6607b8166873b0214024c01b01ae012435786b70faa274c13783e3001503ee50b874e80930f64341966107b21a0c3178673080221743fc839d07c6095400581cb009223dc07d8f6891ef33c418b43d9809617f21cec3d911ee1ad41ce48f7803623dc06bc6b30d5a035a47bc8f707b2002ca6d81dd147a095247bc3d900361a0c02586b30d5a1f6c4b843d980360f6435786b714e50f661ec88f70bfa18bc497d38503950f661ec801b0ef223dc2fe8ef90c5e19ccb3584011f5a392c42e825518f6513c9eb836904f50f6600d877907b124ae12d892c8ef31acc356867d0f1259021ecc3d90bfa0f94aeb43d987b21de42df43d9ac4e16d450d8401003624ac2fe862f0eba32bc2b883d92e82276a1ecc40107b2069c652492b908617f21c6c63500ee0e32489c6af1225249e59f847114d910464dc841091af09ac46b87bc923f48e47f8841f2419246e64b908c91ef1a0c2fe48ef81a2444c47c920e8e931abc3c2874891cf17fc9f54463aa6e072a1efc46307bd23769a88c508f931e7c3e448c38da226ba449c69d118521ce2d48c148fe3006c3f841d383a6237242ec1d11279216e1a889368ae31d942b8459f839e246a000c351000116262c4859e9053074c49547fb81e21fa239ec2f90e791fb651093ca8f931eac4e74771938e2fba072c29101ca0a3a367c2bd1f890f6600d875d07b111763ec85a308b9135e42d8c571ac907c6367934c812754b40f887b10efd021602580850036024c12884d70ee1024e0498401010a06fc4db81cb1e5e037499480fd027201ec41087c18a2a0c5a0b3c1df1b82059a155d3e117a5072e0e582ab0f8223bc82647c1855e0ab482c41cb923e287c88b82bb2095024e0258d97039602143bc835501ee03f40494779837e006c9f0807710c51dc60df93e12a9e01dc03980308bff1e844e445b38b66334a0e5c085039609440c984d780f659aa0e5c0852886006c0e58c5318b21dc45b642e185c2239c15782b3223904fe03b8a1c810b01ecb30808482034f9c0028708810b01ec042804b020204fc3bc8317161250cc2ff82f9123d04fe03d831702020214039807700f60d5435b86af0096006c02c89b70ef250cc36a95011a1e08cc4ea813f270e1b349ab42e191ce2e4c886410180f60c5c26b804b02020b847b4936f0092021c3e042e18802095417082331e5d04061a9801b0d5e1adc4cc80dd0f920404049c51501251f2603b810289af01ec18b804b09ae54da3e0c35301251eee11989f28ee314cc3b897488f07255c19647798926116445c44b793c6046425b4771a8021d043f442ab85620aac159909c8de325cc94e46d78aea103a353cc772e9d135e408823326de0952170c04b136d0a564e382e0852713e426b40858096021403d81c3080201cc03b9661052604a40d381a9021e302c4db429389be03e44db829105260a543b8880504a9137e08180dd136d10d672587768127006c03988050ba2024c018408580961adc35787d900364f6c01797852a1e168c201843500f60f840428251048a))) (q (ReplayFast.packedGroup 6 0x510c024849708de124c0ec817f0c620b820bfc17f28a5124ea2186b5069a012423784970dee124c318822505c11bde72f86b50c62014437b45618ac201520d1c1a31499222602483ac82ff23f40bf486b959e11dc679485b92861972424c0372b8e1aa241ec125019d20de021812886d3132c9e483688e4f1ec439384508feb047409b47e3804e218a3c3c045044a50ba3c1c1812aee54623bcc1cf27a62c040c6475f87b651322f4c5e90bd61f7c248470d807231d4a4e46fd9b02107c76741ab8d4209240e8895703551bde34686898d6e1a2432295748deb18bc48b466b8b4212b433585eb0f525a7a379c449089e069c26b405b8d0219fc00486e70591002602d8b4b00123312354c03726211a969a78cfb090e2a22233cca91576119c64f469d9b8239f46ba8f628ac30d542b0889e8cdf0064010807c8c631ad4005460b80be03122bdcb2904e229922bbc3ab0a4d15c64568c1a8ac331cc2534529976a2ea45898a75067a2f0228eccfb08a206840cc81a715d215da283c8c30ec9137e1d588e689bb1424449850489b34dbc9bc943a82a706cc04e8152896312b409a44938c620e22242c6f30711104631a800a87db1734354845487cf147432786f70e510f5e3a88128875b1a3452a83d70c5e2fac54c87890d990d2e1a583ac87c715c42de43df8e8a0eda1c9c33f16750bde17b8a0281df114404ac095072603ba14bc2af052e476a1ebc6130c161a221ced08324121374914439981e21e0a1c9c56908110e362ff8528865f2a24687431bac56158428342d380b209fa135d44d04d62ebcba842898d7e1d3c0944287979e14d45e341338266084410590e481d7069c075882a83c32aac54e81e115090a160208a9084db009c25889e284cf39b44a0423f8fb60402116c1e72a0107ee4358140838326d46d484191b3505064248888822750d44af82648203364c37540858f16021205ac0b52ba903ee2088a5c81b74c9c39b40b584fa2c2a028c07b001f0124124801b00a202d4317800f0d6a1abc3c3826f0c5e040418b400f816a0144024807300ee003c33e862f04a6092400d801d1c961fe434e877701b61fc418b40db82260672007c0b5001e5bac445400f816a0f741f2804900e60f8c31780510492093c1dd801b11161ab433786e50dc2187c3f18141031a0e545d380db272e003c07d823f2455063647b877281b7132c00d8ba701b6282c0d6844f1449050600d87e30c3e27442e6868713320e549cb8ba713ca129c06dc68712fa03fc2bd84ff0e9e1fd41a78141116e216a05ac0510092092400d80b501b61abc3c586b727b6274c18b9433092611644dd8b0881b701442fe80da8227004c678834f050a0a1a06dc0db0092044ca8787a30f42014405a8249143607040fd41138226036c05a8051070a26ecb5c411381b6012405a80510492093c00d89d112f6044ca8787a10f460704301860d29f206320e0c07700e6515c0fe8d5d19e2519406e93dc82270124127805101b6039c4bd80b50492044a0c6c3e714a24d5451d87ed1421044e50d84592866515a073cb311411036e0248073016a0144124801b1436036c18b8013034e357413140db8092014405a80e7090a070c1f0807704a6092400d834f062e044c0c689670b7a595c2f584d90f3e040c06d832e831b36543f28b0282270d4403b807302261a7c6758403137a17440a5411389b203e43a785152eb1039e02480b50492124ca19831681af063461340b5816a01240df8073068e1ab435980510036035c08781c10ee5035e35986b50d5a02d402496eb003601443bc8331049e092412983470226039c11680ff01ad08b64f88ba7037e0b040948575034e04441169693286a08fc1f6422d974e4ddc4f840e7816a01240df8073068e0144124824f003627444bd80e7021e07060948013190e515a089c1bf2dd601cc22986e90dc60f6c4fc81c1045a0d4c089422d974e27ec4f8800f2d2615d408f41c1837e27444bd80e7022726640878c6f0251039eacc8267034e004a05ac07700e6014402481131bb25cdc27186b5069e5bac1298249049e006c05a895b07ae039c0878393050a255451289bb117233345e78d192d0e40d2073c4e31bb21ad400d8ba7050e4e5c386946301ce2894364895481cf09b40e040b58092092402886b52dd60d3c0898dd92e6e01dc03984e3049e006c4bd89a7045a0f5c143828519e2255413b80e7160a2c3405a944115b10a1e1a8826703fa06840cc81a70c1e0cbc9948128845b0f9c5289355050a290a089c6b500920144b7586ad0d66094c124824f0776006c22986e90dc6121c3bc83e10226070411687a90e422e9c4ac826d9312251c1388b0e845b0d3c1a8845510ee0c6cb3385bb026a26645d388ee83832a1c58a8a8082270d3c1a8897b13aa115443b831b0b7604d44cc8ba71ad9039e13689ba80a3012c02480e700a218bc116825300361ab4b75866f0cfa1b94370877b060a0d4c4b086870eca04940df801b07c601cc03b89ad106d039e02580510dc21b94356862f009208b433e866f00360d3c5ea830480a3012c09281130d66014406bc05907310146024822d00a206fc00d80d7060a043c198824f0492094c1a386b30d5a044c03b8073106e15d41a9879303625bac2d486fd148620ac0e08287144a02d414482d301ce4642144c0b50d56) (q (ReplayFast.packedGroup 6 0x20ac496819d276e54fa04bc17301fe03f407b81bf00360cac41585cb0d7e58540b983510522328c4bc860f0c0e1be404b83208657006c09c817306560d4446e834b0522328c4bc860f0c0e1be4190c4d306410cae3ed83690e2e0caa1b4c36d276d0d2e09c801b06960cac78093b7108e1242190c18105220c8437c95732c490c660e7899b06d20c644d44369839e266c16e88cd0061083642c93c483db530447441c1867e0ccc59e41438332069c41b40eba86e09fa04acabf194211c465e405b812a089c04a81c10dce1b94370862f00361ab4106868714221b9437380950036083437080eb0286070434385cd1d561a043088e5f09fe016c91592e3053a479a0a1c0eb03821b8437286e7012a006c10686870d5a19c4340862f145e01d40388d3b137a15bc0f640eb8dc2070437286e7012a006c10685cd0d0e1ab435a86710d02050c216836903da0b241bc83ff145e01d422789550d7e03ac22680f90b7d0de604a86e705921a040a181c1044a58bc30888a511710da635686e10dca0704373809500360834343862f1421050e72f86e7012a19c4370862f0d6a0704372801b041a1a1c2e682250286094c4db414380360b241b487650ae658940ca81430e6d0da62dd85b5135a03fc0c941ed906236f4b2b409580a2070437386e50dc218bc00d86ad07aa1ea404a86470ef61d9434393b510610256370809506d21b9c164849d0cde1ad4317889f0f862214a9c80450c220de40f69397045609241198a4f168a14a48ba820322390de637286e106f2265c9ac43798c5e19243bc93f286d3127433780430f86227a04ac1c10d5a0f543d486b51cbe1b9c37286e100360da4337849d00862014164811d024617043e181a1012a288c20781690ac50da602c81c10d5a0f5435a8e5f0dce1b94370862f003619bc24e82c913f215844b183790e9a16fc2db88b508860da4082818310d64b7a2dbc5bf0dce1d343d481c10dca18bc00d866d0eca1a8c2db813506f634ecbbf886b25750de637382c9093a19bc0e086ad07aa1ad472f86e10c5e006c33b866d0efa245c3b285b506f6129c3e1837926b119de31793f3116a0dec25387090ccb092452745618dca006c31786e10d5a397c4fc866f03821a4c1ea448b95922b042998ac488870b2400443d58dca18bc00d848b0b9e19dc34541ed8c925884bbe94092a69070672f805103821b9c372819b26a632540d683550dc201540f6844f0c223cec1df889e83db28bc02881c10dce06a4370801b12ee24a43bd947f03da15820e0c6e70382089c1128ec31c460acc7c141c18d6a006c338877b0cfe1a0437386e503364d4c64a81a906a206b41a987b50dc2184422783d503da01541e48a2f00ca1494a3f84bd09720fcc2da81c113e907b6323862f0712514c00a9637076e51fc0d381a908864d2a065d6e318b101e608d8d42807707b48fa80cb23d2222c03c88ff220e00dc7f1803b125e41e203cc07922d607b48fa863f11fe441c10380cb23d2187658e8d4e83db224c30e807922d623fc8838665114207b443088ad903a185a450c0cb23d20f248f84665819647a420c840d083623ba30ed0790c3a132ca1488b723b5187630e80cb23d201e48b588ff220e3aa41018e5f23b605d4206841b23ca3f8c51794a900b21114046847f003628b230ec8ff220e032c8f491e300f245ac1018893077a3492065c61d11fe441c03c916b1cfe476c30b88132672236c06582030496466c12c96391192478c0f191e48c3b23fc883807922d639fc8ed861710264ce406582030cca092c114919b00b20964b1c91e2819722848f880cb1fc601e48b588ff220e185c592841f102a47cc3f388ad23ea4b2430e48ad8d3e33bc3c588fa914339fc8ed40cb80f245ac47f910704063aa473f866523b6472c30b88f902ea20543f391f1259213841df84e9099e47d48f991e320f247b437386431aaa178c149407980f209f449c4079927223fc88388ad23ea0844313894123b600fc304881b10be01e48f480cb07963f8c360837d083210348f991e52b7e1a7cae088a080f322b48fa88ff220e189c108894123b6182440a87e72ede478c40d885f00f20f6c3af93671a5a350c8f2824b1fc6351c8f849419cfe24e48f480cb1fc624f602888fc927322b48fa88ff220e01e402895b523b622b48fa91cb00a247c42fe8735079a2b22456c21f00b224e445691f0927324f472f91db072a24e40e788ff220e23e4592862f0cca1a7c4cc493d91fe24f4883493991fe441c72f893723b60eec8f88939127b083c30ec61d239524e647f91071d523494274880520f124de10f893180c62652497cea91009245ea048394920701445c348ff849e474c3328357239523be7f191f32b7e479245bc4e923e122b68f183c7077e47d4449ce5f23b5199627e861d824a41e48f88051220e187402c807923c647d43178e5f23b60efc2748d25040645ac1ca83012a6901e6313812520f2084403c461d824a41e4100822723ea189c03cc079294659ba03cc2110c4e195c30e916b043601648f196070c7a47c48f483c71cfe199436c80788c3b18fc30e91e91a9e222e1e791f08c3b18fc10886271116199436c861c911739fc8ed83cd23e10f7e1ac83de90331a8c01383d08def03c440c8a3482ff01440bf444d81ee1132249c6bf1249012637b86b5069a) (ReplayFast.packedGroup 6 0x2b0c46388e3099a2afc1f884ad2772174c2ba9577155a0bc42138aa08ac71ad49804431a60209c421885618d6a3092218c3410e0a009442688e308620fc22abc89f2602140600d84c7885e1402221c2ed154110c62c88c16884f4ee4bb981bd084e0be4382959700ae594c42885711586231c26694e5157d109e13882f90e0a0d0402b965312a215c460e94e518310f56364848e82a702cc09883eb02a61ffc43f88b108621e6445e43cb81fe218a1d7c5fb12650a16088828487470d0419f8b2283df4c3c30f81ef05210e6e02886b508810e5602d86ea87171494291864f07690df63e88ef319a908fe84683cb213504062658a5881eb0104114807c81471b4422480590da24d2c05e81a108920eac1d786470ca60e8c9a7861301ea08fc08086b509c61f7c1be822903b20d84122824f04a200c419686df168a0644051887d026a49f49268923079649b21bec647047e180c30781010fbe138c3278653044204947238fa306fa094c12580e5019d0df61be84431f1a248c6028a5310d64b8a1bec201099633f41268c17147226aa07ac6d1089203d4323896f047503d69a783a30da24d2c22486530c8e0eac05e896f034e0664309860d0c0608a45f781d90e6e0e2c45f930118b2032c4b689ba813f54043299538802300d41be88610ffa1c3400880f4801f141c854800f219e0e6c28390a9072a416401f862d084e4c4402883d5217e003c867809f0016422c40a87e721961cd49df95b10c7642c426395a487ab003c867809f0a0e002c84590a9072a416401f862d084e4c4440a87e707aa1b742ab85f08a9710dca1b45078c6a0872111c22315b5027e028809f0a0e56d48544507884e0e5482c800f219e432c1e688f8884f003c86783950422416204fd5b52152152c04f90b10402019405b942f0a0e109a04fc00f219e0e5482c862706e2152c8588065016e141c7df8041285e0e6c04f45078036106c85f86e90a0d027e1ca9059007e003c86786d91dfa20543f3809f0be2418c10d908b0aaf1cd4865454b872a4164854800f219e1b64249c03f0c4e084477e94a32edd0236046801b0082124c23f45079bee107c20a90cd216e586c34f84f9886e23841ef43d58796003c867439b879a432a1cad6610442422c1278357213908760288e46833b227c6168278801f003c3999058801f397c8548395217e37dc1cd819d083610642068fbf219a42dc34f95cb04a6157c00783d51111067610e839b1cbe42a41ca90bf00b242c4a9c83bd033a5c2c47c442780823efa10ece5f215218b401f81d5072a42fca5490b1077a13e485b840d084e0df442b9345268e3d64625906320ce2d54845821d0492033a27cc395217e397c85494a921620ef41cd84f90406418c324805100b62e1a27cc8f9083657947df439b9cbe42a410f90630c2e204c99c88db0402006c6fb805b09f23efc125906704b258e446490b1216e0f747e686470d3e0e6a27cc21f1cbe42a4831861710361fcc11381d5072a42fc31490670492072a1cac3951cbe42a21cdc62f0dea1ae21cac39b044e1b9c1f290cb072a42c451784c78fca125a1cac39b044a416410f90630c2e204c9a286e7077e0e521cdc6e707ca01648588279077e432a1cac3e5092e1244212839b20c60e54baf84ae89030a6401d447b918638bc247444d8d3e1564753879d004e131c1e886070f0a1ba472543a9875216742c88b4c87532a9466c429f8a0e0d62135c62f2f2a1a144c68a1a849b016cada812504420bf4325424784e22c9a111c271186505e60d0819902f10816b1583a880d351345d7806904d5046608c838c83c31eac7288df483535c1423d8684833720140bac09b040a05d41288dc482eb05d40ea829e82eb32540ba820500aa1e9c0cd85eb0352120465641a983361e9c0ba85eb26a6081402a81d509a6182440988db048e05bc0f087b9035a1ed41aa8d2507760f34adf84912b921a7422888c519ca56ba0bacc9501360814111824d1b8a3704101817500aa07840d487b509f256742408cad0a4a34941dd83c9077e113227cc17503c206a43da83550a96149427c8b6c844705d40f081a90f6a0d5414f8481192a1494111854b98a65d242998c5884475684ace82230c65120606f964e853f081404d8dc51ae2120401d829f1e11120615c87b282eb094c0ba8251040a026c6b8848082eb081402a835503c2152c04d82511b8a1e9c3d7878d18a62a7c2c6859102e9152e10081e10db5134e09289d0840b07841aa831700f623f20f0c05b03c204946e081df04a208a20f0c05b04a256a410287a71b820d4c3da83550e8e3b244c481e0898b02344bf444d945e125c79d43ff83de1dca1b4c26709890d8e3ef942086470c0c11285fc827b06fcab14097837e006c1a88139012e1b141b483ff064604a4acf80610e8611342698679108e19cc03b854b027a1454018882b06c65c34333413d868e04f2269c1bf02720d4432c80411961113600d867d11061b24365849d01890ffe04b836c86f330bc158829920da133c839436d837e006c1a38cb127c202ac35f4369868e06fc04b813902ee5944bdb434b86962ff42c28bca869715e42ab4097824a03dc09c8351037e025c19085d1010e0d1c98e43218036170204bc1730642025a195c13919460c9a190c0fd01ee04e41a881bf0036340c410806b0a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x91c13b88f9209a0914006826485d309140069396847f016c11f426da11a023405a8275088208fc1de821f211e5404a54408d80a256d4846826d011a426420f841308323eec84890932b9611fc3c88496811b023402895b5001e18c483d82e906120acc82642e980a256d4046863120f6003c13680f121361d2439782e9212608fc36e8cda85d30144ada808d0c620c5417482a112350c5602a80f100a256d404686310e92426c35386af0d6e1e143c0826d211a1b344b083590b9a2e5c394908f0ca20f042f642e98f3a10e42d1848e84db1ad4046c0512b6a42340469099083e104c20c8fbb2122424c020824b0d3e13147c582e919de423c84d83c1048d0236046904d04a20154046904d0612426c31b80512b6a42340788fbb1236106c34f8e4b21261b6437186e9048a0034832905b04160964136908f00ca13e2136d68104d90c2602a804500a256d4078822504a20f741d68beb093a19bc48d86e712aa58ba046c0512b6a4234184808d1f76246c20d869f19de424a046c05500a256d484689370496416c83282030c2e096440988db26722324b1c9091211e5794222808c8613426c02895b5211a425c1e68eb30d810b161e69096854309440e542438466277a0f6c75d2b1d06b61198327034207b209ac13506de49b20d1d379001d05d6028849681930f5424b40838c4e1aa202ac50700aa026c0ba82511b91015602a824500aa0d441aa824900a257f4064849c80ab068c0418dc1041601547008259035a236499c96391c32032402c41ad9b8206b4041820b048501560d680831b82082c02a8617102a1f9c121c0c91b82020c31f805506a60c1418a8c94835b090c0d180831b82082c32b81df045239bc6c08e0900b209640d642438346020c6e0865700aa077c1aa82eb0be208a402c8051048e0f042e586011c3106b6040805d1d71068eb3080c986aa032403d82468193262c041c05506a20d5416280830192068c0d68daf082a3d8caee82550c6e3b641ab8ed4835b068c064809b02ea35c46f882a11d49068e0d183550c65068e0d1830901060b1402a8351035a1ed41aa82550c265774317805100b62bac24b84912ae606a20d1c309019235c43998e051aed03261628f0306120b14781808300aa0d441aa8d87082a106c7748eef2bba1b9c314825481070b140d185511cfa090c6d7835506a257747b18f03010603242698e392bde0cfc42440c9834615441228e7c81070b140d1855106aa0d4473e95dd1ec6090c6d780831e0601546e08df101921fcc40d8617048a38e2121c09b02ea090a184c09b02ea1ccc6e441a38c121894184835104a2068a304c625058a1822319c05b0c53089418b4625861208ac1628dc901360952184c22b058a05d412a82c5061218263998f028613370412c961106a20d542a88ea50612303a162c609058a15461aa805b01690ee6038807500610b1631286090c52372404d8055082a37041a983550c5e184c1dc805b0aa20b1437e95f91d7d184e02d800a8773372402880550836107c3da861307722bac3c586e71436125cab9977a8c2718bc3098ea12bf63a62309c62f0f721e9c1a98141004e35943c1878b0c25189631286088c531ccc30446258e66016c31281752c2201541a983550aa218cc20f800b0c5118ce1aa80b48c533704ad58d7e8c4b016c6e0835306aa154431482c50c660a9c3128e328c67002c76d4629ac223a84312c35119c5184e02d8e4a8c1318241278e388c133ecc3049611054e3a92304cfb3049e38e415e8df08be337240ba8dc5056636d22e5cdc100aa4b2464a41a38662068c0e0444b9056112a2e0cbb704ee2afa13dc27b185a129a2dbc4e5128a13c427792f48b3f09dc5574589877650bc03f45798ab21e7440c457785da0a0c15f439b809656d4357839b0c5e15dc1258247046a167c783950109222b9a2bbc62f048e1f842bb860f0c921c222bbc6af0c5e03c434289790de915ce442807c8ae3016c2fe456fac222472106c0f1041909b6312976e80330064136454b87b6152a2b1c7230aed019e033892a88231ebc3e443dd87ba1e1a0fec6b3082107c60fe860f039e180c0f881f685af0b5c51b4561839e326a2abc9770d8511ce02d8d2e8863184c643442f8c8e30820e8c1d11481109e239845b1969091e9808247084e09c42b04427a602091c35a8aca86bf026c75b4247913e4c0400d8341084e5dcc3ef8c17086210bc12382710372158c60c8c1d0b2e0d7c4858853098e565c17c93b8848f4c0421397730fbe10c42178c1706822a3455f85970aae4ee417c950f042a114c55e8247036a298ca258ac306be5b1c8a64247a772305c55f8597094a091c3aa8ac288634c042139773182e1f7c1a087c726ca10bc21882710372158c5938c1d013a1622217c89f2602006c38293b9085e19fc3a34431a602227c00d8431098e2b222b1c2712602227c00d8563098e308a2b1c271260215849808271182e1f7c382944b0ac62c9a123d3010fbe070c400944b182e4ee42b88271048e30642b78c248ae34ee498087df03862004a258c17157e298c565856f8e06158e17c851088634c0421397730fbe10c456184cd8b424f62218c70506820be498084272ee6305c3ef87550b0a12940da936514c5109e0de855727720be4218856315960d04382802500ae594c428884d0ae2) (ReplayFast.packedGroup 6 0x32cc29b8d132a761cfc1768c6c8393000405a8acf15aa0d04659853715b254ec39f81c8814f11bc220818b0162000405a801b03f209f456a834119662b6439f8aa305da01d410580a7004e0f2c53241f988de11040c580b1000202d400d8d0d068232cc689873f00ea082c636802705da0f2c0538b5e831707e405a827d03160cfc1998a651e822aba0c5c18b005e07e413e8ad5000201ec220849708de32cc1118ad883f3062c0178001016a34340fc807b0882125c2378cb31a26088e19188b883f30cfc1998b5f1e82322a0e4c2ed1545062e00080b500f611040c581c9092207fc105810b1da607e2105c07500e2006c01882351a3e085c45c41f980aa000403a80710036009c0fc899c83ff11e422f8acc83f302d4000807b28a6072449084910882070c22c827f0e6622e20e4c00100f601d403880b5003650cc36a9501046a08dc3e182170d7e07240e1849708de22e20e4c05501861b5400d81b1085226f41978d0f26961f946aa418b800201eca2980b519ea062c6749433045a54041198c6d042e322c17682831812060483491bf21ea13a4434418b99ea2b5c000807b0882514c05a842508c212440c5873f03ce1edc68982f90739062e67a8c6d05da28520b5c1ff0fed000600082748267016ca10400182d604cc0288315000229e435a8b2f0cbe1cf2099c051000205ac3958a7717962ed429e847705ee1ad44fe412d821e004a053c59503150006028816b0e5602d4000972717465402000c6b31c8e02d435686b30d6a029c000830704161f7c36580590cde15cc021805b00224f4c2a689d50c1e4ec4a5b84cd279204b2053c001060e082c0b5872b00361acc35687210cde029c45a93f31401029e05a86cb0ae6011435980430fbe05ac18a865f002207cc41488d08003082c05a87df0d96006c2cf823328c2099411181a10332069c34a8001014d04b61bd8ab8814f02d4365859f046609940b5872b18ba029c089828103f218ec096824f062a0c1432f9241026644548d2862b0391029e05a816b0e563174365823304ca119408981df0ca20c543e682770cbe2a8c4728835296e23c45688535014d082e05a87df0d9605ac3958a77176a2f0c0dc820b1756196c1198bd104ca11940ef822317921d541628c5d1742044c3888651057606b414082cd107652dc453828728d22f1a15dcbd106620aea162c0b50d9651840d38199034208cc132801b000307cc00087670ef500060f985fb05be0002111c2650eda259c43b82df12b1082e1058bc9044629dc05a81b90fbe1b2c0b5872b00361ad435986ad17a21c844b08757066e1d9450681f3034e0b9c17582bb942627a2111c16b17421ad41788bd0841705ac395875b041631740e185e90aea29dc0dc86b513de2f42105c549060e29dc05a81b9176a1f7c365816b0e56006ca9686b50d661ab45e889610ede4ec437d83b52aaa0a1c4eb416b82d62f3c13b8ad882d707c413a40b5816a1ad411182c505f2082c38282bb0af612fc2c0965302d60b1c09d85a92a4d0aee162870505f21f341059695109a238c1fc816b05520e842c042a98fbe13320b5c16b15a5082e35a82bb024a082c60282a905aa0b1417c923c85ab0b1429d8051048d0b16105958a85770aa41058c05001e03cc2bd81bf0446288cac582f905760b14b6085810fbe5baca29837b247a512c1108a970d550b16154820b0a763cdc2f782468577082cac582f90f8e0d0415481b912a20d742c0884f109a5bac47988e3048e14ec28942a998522b3a105c0b50036131c51142038cfe281a0f8c6b30d5a1f6c02d801b12e1067621b83b08267489c107914681d301540e78961029a1152069c82103e1024602a804707c23264aa4849d0cb21814204842d0acd00d600d8a1c80230044105803509fa39da01ac20b2dda00d409288d100aa00d4100820b024a004409996ed232218d40238bc5033a034c09380590036099c15d84070dfe4e1c0c080e906d2598c1c88d4905aa13dca238061012220ac06240d384062f14275820100b20aa48ab80d30dde14341b3889710ca13ec24d419d857a439a099c201214e077499d40118416049401a8371002213cc27384e9001d0046100820b024a00d40089661267500460088041006a080402c825100a2464415483bf0339004602a820b06e20b141008121024e00d402c966923220aa428d83bf002204cc028849d0612462c18a87750d3e31acb17431584ee2aea184c41b16822aea162c6211db215f2154caef227900d601a820bacd225ea0cec66f033900d602a8201041600d410896691f822424020805904260b1415480510cde092c00d80311a3e01cc12342c5acd24642154c3c7079a436c8b796ed22f900d6b34820b0422084c86a8125208e00d487482110416080410990d5024a411c02c90db0c7a46441e384eb0e5a0aa473b837f0db2002a154c20123221cb4108820b04264354092904709d6188c02c90db0c7a0f1c73f90df0dba198446f88af0a8e4eec2a182a90baa438428590d3141e04ca0a6c7890609004620f814d002109b602a87a10f521ec41968c6e847f13b4007408d811a08fc849826d07760b1484d862f0dce19a4248950101690b16136823f212639fc162908c84db08fc8498e7f0612423211fc507211a0144184823f04d90c26028808d048e1104365808d1576)) (q (ReplayFast.packedGroup 6 0x43402d807f2dad04362488b6b14365dec8428cbe80d3006c263813c80a706fc030810d07c204a408785a50b5e056c16f8091288601a403e805306da166405ac01b098e0dec01282711299014e030810d00d206fc1f081290216006c0188053016a022c72c94352d3502d602980610b4a1a540df810d07c204a4085801b00d200c411a877680d3018402981bf021a0f84094819f0122510c03a8041298601a40b48f0105921a3405a416989220924a1a406980c204341f081bf02521694022807502b6043c2d782df0122129c1b6840702d1014e03085a502b608540298075065e0c5a029c215037e018408683e10b4a16bc0ad82df0122014ca2882db0f4658ac22780690b31014e030810d0036510c10a85e300a6025c2d2815b072207b20b4cc0918620de414c886920e9014e03081bf021a0f84094810b003600c405480610bc606fc08683e10252067c0ad85a52886006ca618169086e0e44029831d0eed05a60488061021a0f842d285af02b606fc16f837b042a04a40878b3902d212bc55882899a1e091a0b4c061021a0f840df8129033e530c00d816904921dda0b4c2150122018408683e10b4a16bc0ad81bf05be0dec094810f0bc61e74b15896911ae2312086c01b002a007c086816910c501860df85eb0bd21e8c14483d705820194086806108a204ec1e842c1837e17a414483d700360f8409482c1021634221f0c01b01fa04740e443d7837e006c0d3805f017a0f5a144cd8d0095047e00d807500e20722048c1bf28a6011c14485af2a8a4d9408f85e90f46048417783e100e20304048845087c306fca2985af0512140c02395450bd2047c09082ef2b0212fcab883610036072421d80c3110222fc35542ef803610fc03281c8851303fcb3f42858d7e06c2101c4912a0223120f6c40103da17f4421845082b716942d7801b037e04443f280f701fa0bbc02f882b071637e4307871f2db9047e00d81bf0b5e55149b280ff0f9e047c3d1812900820434144850907c217a42428980804b009423c84a7004a056c1428203188111e618184a688b337b41ca4025894e01ec5498459186a30642308c4308f230fc3e581bb0a7a17844658853118a1ad40128c4488f3070c5498459188606e42f4857505f211e459694430b4a311461e87552d920d042524479988611640e188c50bd215d417c84790d6a311223cd6c90d2d117e088852305c6114222cc8c508be30fc60c8c4308b2358454944598d6a116222fc285042a310222cc34118890a964b08140839b25740e6800f054a00ea0e6c2a703990a1613e8a9280ab0154142445580aa15e2226c0551209110602a844c853f015414f432180aa0c8218cc055063109ae02a826a885b0154452408f80aa023a1efc05507bd10ae02a885a8853015437a442580aa1bca20cc0550a390eb602a83ac87db01541f6440780aa10aa1eac05512250f4602a84d6878f015453f429380aa0a4a0b4c05502d10f0e02a8d068763015463743af80aa13021cec055124906be02a81ae872301545a440e380aa038a16bc05505ad0dfe02a893486b301541ac405380aa014a1b4c05513390d9e02a897c86ab0154392435380aa1972035c05500d501b602a806c86a301543a2432380aa1cea18ac0550e250c2602a86ec860f01541e842f780aa1b32177c0550c710b7e02a84c285ab015435842c580aa1a6215dc0550d0d0a1e02a865884eb01542fc425b80aa226a11fc0550ba108de02a85ce80c30154030422380aa11520d8c0550361082ea9484ad1b8d0646277823e826b010c6ca40b580a2286c24880eb04f1029e00b802702d5000605380b5026a00049ac80bf272e036c365819100361d4433240018436000206dc01701b507e61a381ac832302c409ac04b014d02c605a8001014e02c4119821b272d02c602882230fae0d3c0fc820b13ea02d400080a7044608dc0588a890222000405a8223264e1f7c3eb879f0f42029c3658075043605aca8083af1e0e111c0c88611026902c63cf87a10d96086ca8083af0caa02c211bc2270001088e02a8001016a1b2c05381f90d6a07ac1a7871304364e5c122883c83d71ab435986cb003608cca309397034207ac30f846b0df22612105c501000107e600082fd014d07160f394e9046a1dfa053c00100ea01c405a801b038a1fd405386cb0fc605aa0e2c0a70d6a015405a801b000207e4053805b034e01d40cc8a91038a08a40f5851504b61dec2c1825483f3000405a81c5014e016cb5194350466092423141e980aa023c4ce41c980aa06fc47541c5814e000405a8217048a4e5a06dc0270e01029e06d8001016a01ec03a84410922029c013823519e2347c369821f016356d407540a780aa036c000807b0922110405a80a700e2006c3fa8123023a01d43a787eb133a074ca29838b03422a2413f8733043e3c1c0e28c832bae02c20e2c46f05de24640e283c32459036e02a80a7000202d400d94330186540411a81e900ea048c4ce40a7800202d400d80a7038601ec03880db092250cc061823500aa01d44ce418b83861cda06dc001014e01ec05a87e5151211040e1818b0036575c05880db2a1d02c605a95390162072413e8cf51a2633fc29d97ae83932b5c56c81ff2b09029e0e48497014d072603d8000814f062c058844108de029c0e48001016a09f467a8d0d0682) (q (ReplayFast.packedGroup 6 0x3b5c0b18ebb086e100c7658559079a223c7634173855e020a0b4c1650006026c000841f006e3bfc1ab8ed08137093c0b280c5006e00cc04d8e0b1dae1b041e68eca813705940018001082a107c12780c50066020c04d8fab1eca38ec34f820f02d23494409889509563e442ac8403086e3e841df8f4a813705940018001082a107c12780c5006e00cc04185c90b86084c397809b0566387c71a8e1b0d3e10dc20185fd1a42168469b4165806e05cc04140c580a21b9c3178003006e03140b297950d0a191c324864500021ae4135952506fe091c0c4841f1f360efc7a341899d6a0d5c7714165818a1b9c31780370d721f543a5801b0f11031602886e7000600dc041869f0d4229540628eb51e2a39cc1fd8879105a2074464816904b2385410c8e52818b1b9c0288a5500021a7c00180370106105476082250566387a001c083000600dc6c182b31af2093c1ab8d8881370f0452588ba806f00cc001808303fa002c00086ad0136031437186e70dd200dc6c78db11db235e40b286c0806f006c36c81891e5a188c76c8e15006e084477e8813102a22543f384ab1e3e0aec30f863b03c50626000841f1f5606243608ed91c6906261e68f9a818b169c2eb841f0be9026e00580510d5a000401980030106026c2d385f5082a00e42b580c50ab21554447818900b617ca0c4c3cd0a2d03162e285c32c56100ca1986c9072a1f7c6a28aff199e09340f2409b8aea002c02886ad0c6207f4175803300061e6c2e281890b861b9c04d8d8f033a1b9c0018db10dd21b8c00d80830b920314b9389e10b42120c6d240c5800636c400d85c70b86123c0628cc702cb0f346d240c586b20a7c2af87650ab6031204dc03303fa002c35686e30dce1ba404d80010c620bac04e85750f3617140c485c302ca06760ce89eb1acd067600d80830b921714b9389e11a661c1469841658b920594b9385a10b4a2d920b2c5750f3606242e1816513d635320b2c0830b8e170c2d48b8116ee1c14ba18b7e8137006c2e485c70b86026c0b28aed15ee2b8c2568359053e157c3b280c58ca603120b2d7270b422b7204dc5c90b8a170c57f972715c100ce001808302ca17d46c78033033a002c373801b1e5a07b412782491c2a39cc01b885510264d1c1fd8f15057a0a9c6ea809b1d1907b6041800302ca06740fe8ee305723b6470a41e38fde198a0cec083000605940b9ceb502e60abc7714173849e0acc70a40338006020c0b2803282d318ac10786a882cb34f42738da509b6139c28b84cb000210547ad84411f11058e1e08231103e22ea04dc6e90dc607f434f80dd0ade0b5c152843711c1000e12982510136092c00185c7127a002c170893d0016014424b849128660464ba4415b8fba055a08cc19b0fc9026e125815b00a2026c24794330dd21b9c37185c70b861acc356816302322bdc1388c468233006c1ac829f0eca194c4c0874d0156046425d856515c9058e2e285c315fe09c4627409b82b6014447e86e90dce1b8c00d80830b9217142e384890d661ab435a809b15c2348c717835904e209dc2a28c3717ae346c05381eb09b2137204dc6b50d5a1acc129825102b6122402880010dd2092c04d85c903121e542e396492896058c5b38c8f2abe34aa0b1d5c90dd21b8c00d83590bfe1d940b18653296d058e373816282b7020c12882530b620ae4186410d891e23842f18354810705942a98051021a04f47da80831ed639fc799815b1c8200fc1258e8307f6584c43c41659b6e154c0418f6b1cfe3ccc20a800082c7014c0e1874d058a048407a413d8c8e1b9c05a880d2ef6089c4d295728107056c720810d0aa639fc79980511a5a078c2628e691f6a36dc103808310363e9c42f83cd027a28ca0adc10d00ca154c32180510b9218dc022815b07ba3b6403e8f6b1f6a3b7410b869f033a571421b854b1cd22434741847b04b230ec39a8fa6821b01447a7810d1c8218dc76c8edd001a17242e38e690412202c1228e8282b7154c73f8f3300021054be2410d9e9e154c73f8f330b92171c0868fb50c5e1b9c3348e6900ba19041cf88ad10d904367a785531cfe3ccc1e088bb10ce4d1443a88571466056c7b5810d07f636dc1258e8282b7154c73f8f331f4e04f6265855309c2133c7cb84411f5d0436316861a818b555420c40b587ca125a048c3b7088a096a034d6d7190a0e02030c01b0a2a08d4142405380a2014c09280610b4a16bc0489443037e01a433780b51962031400a804500160b243ef86e3060e0b5464e837b072223542e040c580d2598403081bf00d20a1c0b2807d00be018c05a8053024a02440059359055502d60208163050d01a6029809100d20854005406980c216bca2180530242047c17e821b00e204942d2809100d20d1c08680c5004e002c16487df0dc60c1c05a410d821a4e5c005410d84be1992034c053024201c400d80750f26086c09281bf02ee0c2412593970095014e03085a50b5e0244a2181bf0036056c02981a1034e017c1eb8129002624b407e817102e61d44b32807d085a01a4086813d13ca091c0b48b5906e607b4a88829683db01f412a801b001a36cc136829482d301f4a9f832b0f5236cc12a413da88604f46609493198504f6b269443027a1244a28931909a904f600d825500b61ab4359800d15621dc459c410dac9a0004bb084d10702) (ReplayFast.packedGroup 6 0x64a10bc74d010e022c22980010dba0144123934f286a085a14bc74d00a21272014c029207d0a5617c8c0c8513392c207428584d20b640d8426d8b1a5a4a12cc40f0001030638c866d0d8d028e060844501460eda0ffc46703fe33a42308ad6846f1b2c36496ae843b254ca3e421985960002104c047048d07760ee83608327447415891fa81e30c0c337405f80ca017a020c0f10326010443142038046265a0eec07b03b907265658a63158a2b2438283a082871adc0a181f700f607240eb82290f161e141018829136d080e0fb81d72d46045a0ebc62f041107263c2878112f218620a1c1f70c6e1e2c078878502861abc0c64143821e1ec46d9400580a2050c3c586b5000a125c248845d03920a22002c78b00a2050c00280f10e921ad434d8c83010b11bc4dd400580b6075c04281d70f0a1e0411b878b01e21a0c00241d78f16016c1cd81438f0a1e041dd814303ae18bc10c41d787761adc0eb8e4702e9075e1dd8033039239fc55341c98f021e2c3c283510ff6072438f95a483931ad417b843d092105d601994d313620f3c90841438bfa1e143c0862f046e1e2c078897907a904f63d087a90f6254fc16a405d855e0ab4007404780a2017402386cb0545011e02e812500a201642b982650cca011c11582330492002c318805b002214a4071cb4500fd0176028814300a256d40288beb2b1e1b2c0288beb00221ec448a805d039209f459a405d8d96014413c8beb00b2240436580512a4900ce00081d7043a00cc888920d04da3fc448f84150836488c91581912432017436c805b092648ea019c05d00b6014412882452b6a00347f89397241a0004123891f082a2ac412c8033244501760eb817501c60eec723920d04b21244000805d1562019421b9223082a3fc412880f50232513202ec17503ae038c1dd8e47241a00041bb837506e609642488669027a45c490c805d0c8254041018a9b062e089488888911c6e092cabe85ad123d096691582591361038e00081d701c6087490640e382ea075c1b8805104da3fc448f841b082a48ac91184910bca178c725843916ae10ec4008781288616b43c5962b01c627941968c7d168e0cd48ff426d84a2094c0cd9111143e47fa0bac1752456097e028846e84b3096472f920c84b3016c12c922b04be08048b882252222185c409933904da014414292190c8e28bc237805b02b65dea142c3bd048d09b68b882572a0258e4a54921884bf016402883172a721a34aeb930884b3087c324890280f301e4a2640378b4200da11dc60d0c0a0822118c1112935086e115833c843308dc104409b887e026a10bc427158d05ce1a58bc902e62fda10ac3a717fa165c5f0421398be2f72105c2b3090100163f486b716a20f5400241c9980e0bec0e4420980b61a120f4d5391a510456224934b085e0454415417f808605fa089c05b0225050e2b9814304d1044e2fe81e90d961f6c00d86b30e3a0c0c08941e98fb6006c306860312e1079600d87db0d6625c20e4ca8505e62aaa0c8c3db006502de01f80511cbe064483e820117d6072437380b721060004123841b0ae601047dc41c983ca0eb444341918392420c0288e5f20fa07a40c8821f000210341239081040f036c783419180a207248418e5f03d22ed40c88bdc8393014431786e7092219a40289501048e02deada907d03d2420c09e907f077e421a01fd089007e41fc05b83c50782420c73f907c816f0144ada907d016e07940e18247025209e4085801b00e201d435f8759264e0fba05bc03f20fe422402886d90926091c174904a807f00fc028801b00ca50dcad2805902221f9403a820703ca02dc35a824708ca030ca30824903922d1483d420780a256d483e8207211100fe8448051007e41fc3298059045256d4122907d08ca091c103c3cd210d00fe31d860f0c064224028820720960844ada907d0782124c01f861d0d821b6484184cb143607942488c090fca070c3ec88010da20eba103d08900a2003412287092b6a5dac12341f78036180c30683fe83db5bd417241e9a0fa0f2484341e5892e11bc84141138fb6044c3508970832b014c24740ef834203ba05cc1950171078e0f288b31501067646a82468323575c164868c831319340fb417f81ba1d620b9c59117e505c6247849d00a61d3202fc05f08a105a63f88a3e82cb048c0f4416384e22bc2086c9f72a6211dc63840d584fa2982062c2771311000e00188d28093340408f403580020d3402486b5006a04340bf801b28861abc02886b7151e11bc123849718b21bc4170837304a216cc4624035837e00d4062834d00ea0354a6e816a806b16ac06281bf00ea00d40b8816101ee0c840b5851500c21b5434a8098806b031408680750f1600d2086c6b504760c0c062c34d0d6a05fca2180c5021a18c4028966b08de0b82086c6b5288605d2062c34d0d6a510c02886b708de125c9c2888c815313c427285b70322431a04ac09510d611a42368aec81370e2c1d94039815200e2041c9651a8500e600d83db00821afc3a6805305de123a01bc66b0f421e7c1054033886e019408640038a0e000c04180370b720acc15785b1049e0c32001c0370106000c0b2809b000210540198ec1055e3baa019c16902ca000c0418033013600e406280370b8e170c34f816302e63c143978efb079a14fcb2d823082c7)))) (q (q (ReplayFast.packedGroup 6 0x5b60db889d09e901de01b8be30e160d142c78a83036614e4455403780ee30040b98345006e2fe403b8c0102e61f140b68a8282e72c7c0b980c500ee300401b8bf90e0a0be402b965317da08745fa40bb92f2518405f899701761d3a0b9ca83179a01dc600803717f205cc58f87c50686035a0b9ca83006e2fe40dd807718022f341c281751196214c03081bf012e1b145d88ba5066e1eb20b6c0d7179901de0288bcd02e600dc5fc8ce1006a5e8c58f403782fa014c0178b1f18020d0c5418bcd013a01dc5fa85a1006e40141248051177a0c5c2369433092240d203bca83179a30041a1814902620c5cac187ff107e22c40b68bdb01861b54a1994610456523201bc1491ed22f3401b8bed150602741a187c703665efc9ec80c50f465ebc38282710a6a10cc5cc8bbd176208cc03b8cf0833f00d458f417d80d62f320b9c2eb05f20bb40628f23174905a69ff938d280d059e04b8c8482cb0cc4642949503d5035606a8a6882c32a2c6098271156d057e0308d9482bb0a3411b8406827f53a411a81688273010c08e8164826f17f4062411984c62dbc13240ff865a29141cc40fd8c8a075a07bc0050f1903d60e680f505660462044c9cb140a0222035c0f7006a01aa039c061294901ae07b806b00a60852035c57501ee01ac2c880fd02e62a040dc801b01fe1e5c3a98987289e21cc72a8097018a2024595830b00e60fca07fc0fd00d616446348b91150206e407f8457183e27a207fc5910226078a07ec05301ed01ae07b805301ee15d40b98a8717fa11c467b8c0117fa2a1c00d830b058e0cc41388b9d0d9601aca9d82eb1cb202ac1e5406b80d62fc429981f1018903de09b80f7027e03f4591858501fe2c6a07ec13701ee16742c380fd17ed04de07b836b162e16745f340fd81ee04fc07e80ff94be0aa413e8b1e81fb03dc09f859d150e0aa413e8c0081ef03f407b8a810d6a09f45fc40fd8aea4f6a07bc58b138a164c2e9857514be11c407e80c50d6a014458980f704e61a34b5340fd81fa13fc281863500a221c207ec4b300361d8419187b10e32060a07bc0f700361cac29e8af90e8203f441284a328fa2ff439187e881fb03dc3958af90aea01ac01a817281ef15d4bdf802f00a6031429a80f70002161c2c28b2281ef03dc07e859d179200dc5e340fd963200dc58d40f797ee00dc5f840d38c0e185430796050ac101060df93e1008102be057835f1a0101ae09d823080c301440df80fd026e0584069806102ba1b2c2b94061837e03f407b813702720184092806b0342145438a843106a5034e09b80f701fa1f0407e8061026e03fc069825d0ae5034e030806b87b2059c12a8137037e057c03580d281ff01841ec816102ce04dc07f81bf02ba09540af882117050576124817c80c304dc07e81bf00a201840af828680c3018409b80f701fa057468f831682bb018402880fd01ee07540b38139026e03f40df8287093a0574afe406182c203dc07f80fd00a606fc0cf8061046a057409d8051185a54042028387092a09620cfc24902c206fc0bec24b0d4205f20b0c13701fa06fc0b08051050d059e09b966a827b2e9c0194139824a04e409b80f7037e59ac0cf834701ee095419581670279067e11c832082df545448a4137824a05bc4b7813682c70bb417c8c78827b03dc9f6813d122904de07f816f01ee03f4029801b00f601c408e83e1026e058c0cf801b10562fa400d882b2cfe123c13f419f80f601c400d811d026e091a0b1c247033e00cc0f7802503ee14f40b141f784e22bb20f7c53b0a6e31520cfd53104e20a520b7c07b003603dc0b780711a1105be0cf80f7037e0c840f7816f037e069c047822504a907be0cf823e82df00d40cf80ff01fa016c07b8053037e006c198816f0c5e09240f78435036107be00d851510564c2454f88c5048e314c38587c50b1a14dc5c485da833f06840cf811e83ab1b2c3de4093802a024a0a9c45b02a500b62368426803300b400c41cf85fa07da0d1c1cf03dd064e18c89a0830b11c421041538b0e054a075c3bb01d5060e35b83d482330a7415a904881eb003c01d829b039903365ef821318fd031658480c517f603340298b20819b2a140a486b518060d0c5e78d1914d61b2c08c80bb017e069c05787c7150a03145fd89912dd62efc23680f50e9e4f7417580cc823351849a6821b1765031608c8c030f8a03145908343150a035c5e741198d6a2c22062cb09030600d4601899102322a145e780c50d9606141658ba72a5a04b20c2c3411805060e5428471179d05d63e2886e82332a140dd803518061f145e784710b22177c4658853072d03d65f280f516422efc05d800106e63464283859b0e1603cc95681a3203103d602980bf17f6264c4ca8bbf150a00d460187c72ac2232c4298991017e069c0d08013026e530c17583311de5022e4dd81848113228c0c1403f88fe00fa043c27f048d00fe14b803f044e01e60cd8253054100fe03c874d0112021c129819b089a00fc15b920080f3064c1dd893d0c4e195c14b82010e9a066c04580870112113405b8ab102ea00ccb3783cd1026481c8ce88db1192095c3a68089010e5724226808b0036075407a875f0ca63e7c03c850f023206943bd849683271d340448087089a085c12981d50cae1d34043808b00a2066c01f8247286a50cc40884910726) (q (ReplayFast.packedGroup 6 0x29cbc7834f011a105c110874d0d9d0256025805b0d6a0224b93800105860144a29809504e2009204ac04b0d6a017c0f5978f069e49a420992508123019c02586e90d6a0b0c000805f05d6029404a80c1013a09c40b980250a220242060cb7307e206e423e40a58096000435a805f16e235440d9809d0f8e51741388c9103d6009204ac04b00021ad402f870516e602741388173004a024609781eb1925019e028804b28a61ad402f8221059216fc04480a9012a153a016c02d03fd017e02580a5003607f4033805b016a1b8c02f87df0d5a02443d497270d6a01440e18053063e0d3c24e846b0856044c0f98304814b006c0fe806700b602d4371805f0fbe1ab4048972704921ad4028939700a60c7c24e860b0899019e02d80a500be1f7c0fe86ad016a1b8c24480ef01d2014402f9661126212743378121024e09549ec806703620c9453740a5816a1ad4028805f091203bc00883a302e2017c24486ad00a2598405295b500221b8c35a82550182079400096bb070103060288121024a56d435686b503fa017c3ef801b05520d9c064877b060a03044d283f481df014c02f40c98e420fb44c7405f809603ec02881fd0d5a04ac064848f0dd2049402f801101d21ea4ada96610cde049c49881f1022a0c1443d824700b2030c077828480bf04940fe8ed903e204ec09586e903fa006c356805101920c144b08721091e56d424e866f1a6a017c4ca8115029a1a4c26f94b6829b264c355413b80a2031435a95b5024a02a42848bb717c227645f3412b816a03ee02d804a81cf1f541818156819b0d2447440b5816a0bac35a80511bb256d416482d301ce03345da806b177604ac4ba81672d25039e02895b5093a02d43598ed90d5a006c008893100c6039cb1780011356084407d40e785a612840c48d39048e54e4a198a8903a212e467640b58d661ab40288dd911da56d416482d3025600444d3800d00c602d4073807d0c22010c4cb844e82570b24ada8bb5048e082402c86cb2a725e3c49894b716563e3208ac79f0822277416a4105a4de491c88e849324a902464b0814d044501b60df934f0d3e4c84036809082070684a5040dfa6fa09d408180df013502d69aa932d289a1fb49ae40af80b6002a020c061008101e60c0938727962862005c0510016089c03c862f12f25c1203cc07900a2002c11382250c5e006c05786af0fb210a41378d3f0c8a01dc1bf85eb0bce08140cc81a9092102be057807900a2002c113862f003a286c2008e4b0476070cab989a502b6006cb6695d3092211440d0899704060f8a057c05300f3002c1138079001602bc33d8227043e006c05a87f114e6007205ac01b0016089c05786830cf6041409580b50002397c629824702761fe4abe8f8d0a6e14c4462974900ea01c43bb8473022a1e9209dc6750cf61a0c113822500361f543c5818300ea055c12a848d11ea112c0d581e882571a7c5398e4a820b002c057867b016a089c000801b1cbe0a2420787d50d3e09ba057c0b50016087c0008e5f00ee103c028820718b2314c123853d020901de028826a8017014472f800b00ed0286030876880ef1a3452a86890039013e0ae8314806f00dc5f1804f163e014c5fc807717ea2a0c0508c010eaa02bc0628341104d02be0508c0100a2013c58f80971762014c5fc803717c62ef4670853706750286027819e80ef2a0c0278b1f00a62fe403081bf006a300409d8077070a05dc3e2803717c6163400d93e101561afc05781b080ef00dc5f1804f163e014c5fc8061037e00d46008331062e396c5d8875701421a44062890b10a61b143d68ba4809f013c5f68077018a1c3c01b8be30a5e2a0c0d98707067e0be4748407782a600dc5f1804f17da01dc5fc852b029204ac60085dd02da2fd424c83fc8257054c01b8be3009e2fb403b8bf90a56163c54181b3280e0cfc460938b062e4ebc0958dde82a700dc5f1804f17da01dc5fc852b0b1e2ec4079816880ef01dcbaf95f680ef5efc3ee804f17da00dc5f18153006614b403b8bbc82a75efc2ba87dd0386013c5f6803717c62a0c1808ba5021201dc5de852d02fa30044008bcd17ea02740988519299101de19f803717c603cc2ba8a832f0a2f6c5e68153013a2fd40ac85a327163004426967a809f00dc5f180770386013c600859b02ea1c6caeb96ff05d605f6385869682eb031417c81751506013c600803717c6166c1a1967b10a2201c0ac809d179905d601b80f317c5013e03b81c3006e2f8c541880119062f345fa8453013a05d40be80c50a762ef40278bdb0166054c274842282fb01dc0e1880117ea2f343ec803717c62a0c44c80f302a62f6c1fb831682eb2a0c03b81c3179a02744008bf50292015464193db0fb200dc5f1817511321c6c0c3845520560fac0798bdb1f7a063c149417580ee070c4008bf502622a0c5e6809d27b615d406281738f9a0be4a644077950606cc01b8be317f2163c03b8c0102e605d4b4280c482eb2a0c0d9803717c62fe42c78077180205cc44c803717c603cc2c7816917620c5c1a487ba82e72fe4088803717c62a0c00d85370a722ef406283a50f1e1f5438d818717b63134111838f01661f4c35d8e5680ef2fe43e2803717c6163c0888a8303660d1403b80c51132061c24c838f02da14dc5de83a517b631340598e571e721e6446088e30d21) (ReplayFast.packedGroup 6 0x6b4640408784f20c0c63282ed237a021c049c061169d021e563802d003e319417680ed037209e40a4834f01ce3324b9593311076031c0a84081850604bc19f82ed04f2080412382570d365d2c3889767298e213c42582cf107220fc08382cd01020c3a010c28104fa241c632974b0d36091c00d8181067e5a54016884f003e0a3c1468839025e5cac30786150c0e0084070803f19920ed41c640058036079c11682fd27da036c0038093010e0012034c281066a04bcab58845100e0554000402d84f209f40dc824704661194016806d00d2205c632809519a205140258ddf03020a0466e82ed0f8e0d74427883929fe14846644095805a01b4034827904fa06e4123801b026202540d6834919ba1f1c3aa8a29197e0c0c05d4095805a01b4098827d04f2091c1198069102e3194a718cb5016611940dc828105da0246998808d830e3322016c27d048e538c65a83471082396c408876b081633440008491005a5b2a034d74b0d36091c119846504f209f417c9695109e213441c88e3002a53a4632806919ba021632d876306921e8c07b406985f21c141fc8cd100960a0413394ff1991015617e8278807f5404a1981df0456516c472401f84fa3202002c019048e0014181801f0692072a00fc00b2d46563c00f4005807e089c002403f803200fc0058228807f006401a806d048e079c4fb80b701e632fc0179309092a22e200fc7d5003d001600a80190d36001401784970109001e0ec81db03ce04fa002c019197e000401a82472ee2514c4fb8005000e09440cd803f1275006612386cb00b60064b93978f00361ad400a81c72ee227dc04680010d66029c029807503160d3c056838900d100661238015038e016c00d86cb0d6a5dc44fb808d0116000435986ad014e025403a86bf02d60e24010828b003202443d085ff0e9e015418a86a528660c6c25a408d8002091c0f594950dd20d1c04640958c22538c0458471051500664fb801b190a022c04880190432337c1e9953a812332144fb809119be330c29c953a803300641dc409193ee02441368cc08123254463e82f118c1019e03388cf01ae22a2033cb3714c60bd4033408f801200ca045caa115922ab41788aca811312c404440878086074a012c5fd004a022a039cb4504862e1202fc34f01c5001e20e800700bd01b65a7827d14c5001e003841d01a2002c21b8ab100a210ec21c8247040e4d34a718249001a09e400582472ee2118a003c41d01a2014421d84370db21b9c558806d1fce48149088073221628ac10880070bb101b637386d900a210ec21b806d00e700349ac824680db01b420f8fc31fd2124c7fa406da226486c249923e80bf0144027c491091e1ba49ec404b8466259a018c031011e347a024c491190500e60918043024a006c216843b06d100ae00581250086048c08e866f00fa018c0308769009217f41a4802b02de04f2015cf2500fa018ca178349007200ac0088b2a8093048c33780610ed23c94092966108de125c17040398cde0a1c24e8146804b249c0e0401f862a03d200bc2d12cf5005602f8303002a0094028819500be088402895b5002a012c028805f004a007c3ef8611007200043d1805b09c6005c35680350db20bac13f82472f3a21040b286d7020a0924b49939703ce0a2a01cc01700960094028803500be016c36c8251127a094c13f810502ca091a00fd45100a9005e0288015004a017c00b824b0492593409286f70091005e00a804b004a014402f805b08ca014c17e80612b6a123c11081212c9a3764292857f048d00560128061002e009400f80150072007c00b8015087e009402f8a35023d005e0288253009d0056012801b002a01b40cb93e10d7d005602586ad004a1b240818015002e02ac36f406d80961ab401286c90206530c0fe805100960e24356801b003e1ba42ab80250d92040c02d972704a207c4039801b073a20ac48780090705007e025805b00a2007c49e824b2866021c0128051003e02ac129804b00be016c6ec9727006a006c032879300e60244090856300da1dea027c04b0a0e017c012801f0dd20924127806128660d1c17e81bf00ea048402782ef033901b6a3f89cd0a49007e025805f00b6138cb93802500da007c1d580918146048408f406d804a012c03681bf0d92016c212830b28a6021a00fc04b00361dec01280610d5a07f400f803500be0edc4738111023e05e42a085b509725892036c09f00da54e200fc021003e006c1dc805e804b04940124055891e1162012c055004a012c35a805100be0bac12680b1011b016c5a9824702665eec1b187bf03920ea403381b506ba2144463808d08e2177a046ccd90626335a033cb4d08e25a4a02ac50700be009402586e90d6a1b8c11082fd03f601540f5834f019d0156012804b0dd21b8c02f822105fa07ec028805b10f6091a012c04b0d6a0144a2980670dd21b8c01280910b7e02341bd81c31ed2015415d810081230144a2980a8811b017c0338025011a0bf402586b50dc61ba402894530d5a07f400d805b0b7e16f41bd97270aba156c05882bb0882088c1ac844d07ce0404b5781eb069e2d1403f8068811b07c4025402580961ab402d81e50096000435a82eb004a2bcc5338af12f221442012c06700961ba435a82c300021b8c028945300be016c04880892e4e0254138802503d6))) (q (ReplayFast.packedGroup 6 0x5e5588002801f0054002800b001e02e42b8843b002e06fc5c64017801e1a7c00586e9000e006c00284870d921acc4fc80150ae256d424486e70026000400b8b2b00d6053c52440178022083c006893e8027001400584870005003e34f800b0dd2001c00d8005090e1b2435989f9093a102400a85712b6a10ec24486e7047e00e40308b570ad20514031896100220314595800f168a1f3401980011492019a007c06b0001001600380150a0e002c373800f00262ac40098051001a07c400a86b30d5a011400b86e700220944122824f091e141c35a80070036014c00f8071000a017a00fc5070d6a001c2c48c6318ba267c04e8028802f006c3b9400f80a2000c00586e70a0e001c00a8ab100161b9c2838007127e002c37380170d661ab437186e9002a08a403182b305620a64007803b076205fc06e81a2803300540e7818c802f005400586e70a0e001c2b88013156224fc10782f90189004e02880028017141c02880070006016c13f4007800e016c00d86d9002a1ad435980510d5a15c402c82010016138c6ec801304521dcc1648041048a07741288065002e0edc307941301ca00940bd810d263d005e02082c900361dcc36c811119da111c044807906522d14936810d02f5004e02d80590016376435680510d66006c00a865300de5134bd6877b0d9201d40098ced097a0362009d481023606949ae400b8dd21b8c35680510d66006c005865300de51343bd83df0df633b2005c6e90dc61ab402886b3003601941ef87a90016183c37d8b688017005402c805b0452091400d825100ea014400987770d5a1b8c35986e900ca0f7c23287730d6a0e2400380410ae21dec00b800b02461d3c06f401780361ddc03280271382050404c8327033210fc04d89970ede593425683c2802710dc0c8804e801700544cb8251048a0104028897f06d2070c24788c300163acc35381fb1672023a005cb4506de203cb2485bb093d001e02d8007016a01ec003805b049e005ca26800b1bb24ed2003c05b000e016400a875f0025001e02c805b07b6005c006800b26ba001a00bc01500b6004e12782288017147c02d8653002a1acc00386ad03d9001e00a82290492350a002c85901fd000e00a8003048e006400d800526b24e5c0d380bf045608cc003800b0022004c294400b80b6000a003c6b5000500160018019000e19bc00240078006091c365805b0d6a044c0ef801b0fbe5c9c02986ad0d665eb44fc800703e623da003c0030032319c00580071596298c00b8ac0800f09dc0dc80c513fe2ee41689766800b091c00181130032006c0038c670066001459582770915001699680048017000c00c8b9f04ee2a82003c0030032016c05a84530d961ad4089801b148654b40218045025a265ca1a946100b208ac736847504ee122c52340059222034c0fa877a800709e4123801b0006001401080070466119440b8aa10886002c56583412b2e213c4288839100e025c18180bb030e01b465f8ac10d1e53fc56182810095001e0028021158e000c13c8247155a0ccc0038465102e2a8422187d1109e20e4b9581871581001e0028aad0456001c5508443003e00860de81b5158a014c531401f85060ccc0028ac7005a1f44565884b006a20fc187806c800b000c13c8247037209f401e8005003e0084115873f066631941768283005a337401a801500da02dc18780f3107e32fc425802f06f900b614182ed06660c44acb4021800a007c13e81b9000609e412384652866205c65a8c6501660bb40108b4f006a3374ac9808c80433194141812f0121001613e8247005a0d5c01f400384f2091c001802103ce0014119802d04c6099419881a1291d001612382790042079c001827d03721a6c17c801f06665d9c425883f000a337402a81191ab208ac664948b00ae2d3c0298cd480ab1a6c17c8003037209f40028cdd0e0a007c1998757094a15d4bb3884b107e091c13c802103ce036c1168281270e01a49b896c5169e3344115856d03c20992002c24704f20014010c00304fa06e434d82f904f20804123825718ca015400f833305060bc4bb38cdd109e212c01a8015107220fc03695892e560c3c0108823045611948e04055800609f434d82f9048e00b401fc00b06823372001c0150d36091c17c800300162b2ca49834700da0d6c000400b802a0212001c69b000e2a8400182f92e96091c556808b06660a0c01a801500da02dcb4a812f01e60b3c01f8cbf021200bc5608495261227b48e2400784f2091c00d8055000e002cb514003808603b413c824713ee021c049827d0ea61eac550816b01ba025434d871104fa5d2c1239695109e212c419800301021af455694e31579024eba5869b008603b412389f7010e09f4550809305020374a88851504662104131806d03be5a54ac888e481272a844fb824701260256531803503f2022a049d74b0d36091c0da9695109e20cc0408aad0096033456188031595020619f81b5010215da043c9f70d3603b41238ac718ca06e40438095005a5d9c00f884f05060bc44198cdd057e00d4040806c810f2b1c021824700420374a888b4f0a2a41da01ec043158e09e4123803d01ba14540b587b1010e54440169077067e01b2043c2ff038900f613c8247010e079c01e4087958e091c04a802d003e31941418087025e024a04ac3310666) (q (ReplayFast.packedGroup 5 0xa3400081c327a62ccc00c8075047a33c4a1987a300920082005c0dd01c200549ee8006800b014400381c300160b740038015003a0004ada80630252008c0cd80dd00863c9450d840103260684009800d09220012005c015004a2eb408795b50002001c9a98491002a009c2f593cb05ce00a49b285a114ae0f44005872680530054011c0530045009e00380150fb200942f58f250286043c094866f014100960e18006804704d4094401d802a08bc000801503ae03f411d864905ce065c00e8077295d008600085eb078e4d4a00bc083003d001e0038015015e17f2003c0510002001c3468001092e009c0014007804601440008015002e180c31786350c6e007caad849700c6000c13f80eb1a86030c12480070395005e02880150042008c0288001092e000c0578075071209fcbd6944d00de194c7cf8d43004a036405386a110ba12f400b40258daa5c8a011c0510006008c0288001004a125c013c2d3003609840234025802a014401197710002097c24b89bb18b1008e028800103ae073c3464021815e007e00482288037000418b401980360ee200bc01b096d004e00d882a801f006c676400d803606ba005c01b004500260048733002a17f2004c00b002a0024399800d0002003a006c0150012265c006824504c5003e0018c590e62017401988bf0a7a1f94629400b80161ccc2fe800d001201141108ed92dda049c09080f11716181c14396ef0202132413d400b802a1ccc0048997001a000c0ee8001001e002c0cb81c304d2314c62c853d0066032c5ff84a880171ec40078197001a09040058ca70a4d002e0068009132e098c3d889150015003e00480b9008a003400d8129050e1afc00780db022d003e02280090252042c05c89971042096c00687f70017032c45f80328013093c004812500c2011400687330d6a00ac03881db0d6a17f41228739041a03540b08c5906721cc2004c12500161ccc2fe800d002203e4091811d008a006c00780090e6201c4000803118b1003e00687330022018402283a303b60004039400b801617dc00181250246018408e8045001a1ccc9be807d0002076c0398a9500fe037c98f400b809a057a004c731026d001e00d8138800b09fc00140018d6a00143648007001e114405e81a10016121c24486e70036005422f83d705c6080c3a695b5123217f40008009093d003e002800b090e122437486c9000e006c00a83e90d3e003c00b85710d6656d40098001003227e4038953118e2058c01c87d30b2206141b98b391e86052c282836706c9005e002800b002a003c24386e7000e01d4ad98016801f001400584870dce001c00a95b5001e) (ReplayFast.packedGroup 2 0xaf00a2002400a8001136e141c00382490006006c00b8004800f000400a80510012141c4db824908ca000c002c93f04162ac2000c00500160a4437c86070c2a183c0c08001002a001c028957303ae003400f8011174e031401b8033000614d4007882e801b001c028800500160a4430786f90c0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38020 : (runProg 6 (evenMask 217) (s38020,get4 s38020 0) p38020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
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
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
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
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h68 h72 h76 h86 h88 h90 h96 h102 h108 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s38020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,Z6986,(R u1 Z3 1)⟩,⟨Z970,(R Z4596 u102 102),Z7640,Z970⟩,⟨Z1917,Z5311,Z1917,Z1917⟩,⟨(R u49 Z2524 49),Z6174,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3682,Z7110,(R u1 Z200 1)⟩,⟨Z1235,(R Z4780 u72 72),(R Z7731 u122 122),Z1235⟩,⟨Z2053,Z5669,Z2053,Z2053⟩,⟨Z2692,(R Z6346 u122 122),Z2692,Z2692⟩⟩,⟨⟨(R u76 Z500 76),Z3873,(R Z7222 u108 108),(R u76 Z500 76)⟩,⟨(R u76 Z1430 76),(R Z4895 u72 72),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2184 u108 108),(R Z5805 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2961 u122 122),Z6520,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z723,(R Z4220 u102 102),Z7359,Z723⟩,⟨Z1737,Z5189,Z1737,Z1737⟩,⟨Z2354,Z6054,Z2354,Z2354⟩,⟨(R u118 Z3211 118),Z6644,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,(R Z7004 u108 108),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z4638,Z7661,(R u68 Z1010 68)⟩,⟨(R Z1945 u54 54),Z5470,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2541,Z6204,Z2541,Z2541⟩⟩,⟨⟨(R Z270 u22 22),Z3718,Z7131,(R Z270 u22 22)⟩,⟨(R u26 Z1294 26),(R Z4828 u72 72),(R Z7754 u108 108),(R u26 Z1294 26)⟩,⟨Z2096,(R Z5754 u102 102),Z2096,Z2096⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6434,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z3990 u72 72),Z7244,(R u76 (R u68 Z599 68) 76)⟩,⟨Z1491,Z5071,Z1491,Z1491⟩,⟨(R Z2236 u108 108),Z5821,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),Z6548,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4336 u102 102),Z7428,(R u79 Z748 79)⟩,⟨Z1796,(R Z5238 u102 102),Z1796,Z1796⟩,⟨Z2375,Z6079,Z2375,Z2375⟩,⟨(R u127 Z3249 127),(R Z6679 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,(R (R Z7030 u108 108) u122 122),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1107 86),Z4688,(R Z7686 u122 122),(R u86 Z1107 86)⟩,⟨Z2013,Z5491,Z2013,Z2013⟩,⟨(R u49 Z2610 49),(R Z6231 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3759,(R Z7158 u108 108),(R u79 Z344 79)⟩,⟨(R u26 Z1311 26),(R Z4862 u72 72),(R Z7782 u108 108),(R u26 Z1311 26)⟩,⟨Z2130,Z5772,Z2130,Z2130⟩,⟨(R u63 Z2823 63),Z6463,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4032 u72 72),Z7265,(R u79 Z658 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5135,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R Z2264 u12 12),Z5840,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3097,Z6580,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z788 79),Z4432,Z7569,(R u79 Z788 79)⟩,⟨Z1821,Z5276,Z1821,Z1821⟩,⟨Z2401,Z6106,Z2401,Z2401⟩,⟨(R u63 Z3265 63),Z6901,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3641,Z7065,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1174,(R Z4753 u72 72),Z7706,Z1174⟩,⟨Z2037,Z5610,Z2037,Z2037⟩,⟨Z2668,Z6280,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z446 65),Z3800,Z7182,(R u65 Z446 65)⟩,⟨Z1388,(R Z4878 u72 72),(R Z7824 u108 108),Z1388⟩,⟨Z2147,(R Z5789 u102 102),Z2147,Z2147⟩,⟨(R u118 Z2886 118),Z6494,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z704,Z4158,Z7287,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5163 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2330,Z5861,Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6616,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z922,Z4560,Z7601,Z922⟩,⟨(R u68 Z1857 68),Z5294,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2479,Z6146,Z2479,Z2479⟩,⟨(R Z3316 u96 96),Z6967,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3458,(R Z6991 u122 122),(R u1 Z7 1)⟩,⟨(R u24 Z975 24),(R Z4604 u102 102),Z7645,(R u24 Z975 24)⟩,⟨(R Z1922 u102 102),Z5439,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2528 113),Z6186,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3688,Z7115,(R u65 Z225 65)⟩,⟨Z1277,(R Z4800 u72 72),Z7738,Z1277⟩,⟨Z2064,(R Z5676 u102 102),Z2064,Z2064⟩,⟨Z2696,Z6408,Z2696,Z2696⟩⟩,⟨⟨(R u15 Z531 15),Z3878,Z7227,(R u15 Z531 15)⟩,⟨Z1452,(R Z4901 u72 72),Z1452,Z1452⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5809 u102 102),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u26 Z2983 26),(R Z6530 u122 122),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u15 Z730 15),Z4234,(R Z7378 u108 108),(R u15 Z730 15)⟩,⟨(R Z1761 u102 102),Z5209,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2358,Z6059,Z2358,Z2358⟩,⟨Z3219,(R Z6655 u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,Z7010,(R u65 Z29 65)⟩,⟨(R Z1018 u88 88),Z4656,Z7667,(R Z1018 u88 88)⟩,⟨Z1983,(R Z5474 u102 102),Z1983,Z1983⟩,⟨(R u49 Z2549 49),Z6211,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3725,(R Z7136 u122 122),(R u86 Z281 86)⟩,⟨(R u26 Z1298 26),(R Z4835 u72 72),(R Z7760 u108 108),(R u26 Z1298 26)⟩,⟨Z2108,(R Z5758 u102 102),Z2108,Z2108⟩,⟨(R u113 Z2744 113),(R Z6446 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4002 u72 72),Z7249,(R (R u76 Z614 76) u108 108)⟩,⟨Z1495,(R Z5093 u102 102),Z1495,Z1495⟩,⟨Z2241,Z5826,Z2241,Z2241⟩,⟨Z3068,Z6556,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z752 79),Z4344,(R Z7439 u108 108),(R u79 Z752 79)⟩,⟨Z1800,Z5248,Z1800,Z1800⟩,⟨Z2381,Z6086,Z2381,Z2381⟩,⟨(R u127 Z3253 127),(R (R Z6688 u108 108) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,Z7040,(R u65 Z66 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4698,Z7691,(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2024,Z5496,Z2024,Z2024⟩,⟨(R u113 Z2624 113),Z6244,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u24 Z367 24),Z3763,(R Z7164 u108 108),(R u24 Z367 24)⟩,⟨Z1356,(R Z4866 u72 72),(R Z7795 u122 122),Z1356⟩,⟨Z2135,Z5776,Z2135,Z2135⟩,⟨(R u127 Z2840 127),(R Z6474 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z671,(R Z4040 u72 72),(R Z7271 u122 122),Z671⟩,⟨(R u86 Z1535 86),Z5151,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2295,Z5847,Z2295,Z2295⟩,⟨(R Z3119 u122 122),Z6588,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4456,(R Z7573 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1829,(R Z5280 u102 102),Z1829,Z1829⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6118,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z6908,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,Z7095,(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),(R Z4765 u72 72),(R Z7711 u122 122),(R Z1180 u88 88)⟩,⟨Z2041,(R Z5620 u102 102),Z2041,Z2041⟩,⟨Z2672,(R Z6291 u122 122),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z452 65),Z3830,(R Z7187 u122 122),(R u65 Z452 65)⟩,⟨Z1393,(R Z4882 u72 72),(R Z7833 u108 108),Z1393⟩,⟨Z2151,(R Z5793 u102 102),Z2151,Z2151⟩,⟨(R u118 Z2899 118),Z6502,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z710,Z4170,Z7329,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5170,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2341,Z5868,Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R Z6626 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z949,Z4568,(R Z7617 u122 122),Z949⟩,⟨Z1871,Z5298,Z1871,Z1871⟩,⟨(R Z2502 u108 108),(R Z6151 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3323,Z6973,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,Z6995,(R u1 Z12 1)⟩,⟨(R u24 Z983 24),(R Z4612 u102 102),Z7649,(R u24 Z983 24)⟩,⟨Z1928,Z5450,Z1928,Z1928⟩,⟨(R u113 Z2532 113),Z6192,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3692,Z7120,(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),(R Z4805 u72 72),(R Z7743 u108 108),(R Z1285 u90 90)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5691,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2700,Z6414,Z2700,Z2700⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3882,(R Z7233 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1469 u31 31),Z5060,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2193,(R Z5813 u102 102),Z2193,Z2193⟩,⟨(R u63 Z3025 63),Z6536,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4246,(R Z7389 u108 108),(R u15 Z737 15)⟩,⟨Z1770,Z5214,Z1770,Z1770⟩,⟨Z2362,Z6064,Z2362,Z2362⟩,⟨(R u63 Z3233 63),Z6663,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3551,Z7016,(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),Z4668,(R Z7672 u122 122),(R Z1048 u22 22)⟩,⟨Z2001,(R Z5479 u102 102),Z2001,Z2001⟩,⟨(R u113 Z2570 113),(R Z6216 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,(R Z7144 u122 122),(R u15 Z308 15)⟩,⟨(R u26 Z1302 26),(R Z4842 u72 72),Z7769,(R u26 Z1302 26)⟩,⟨Z2113,Z5763,Z2113,Z2113⟩,⟨(R u118 Z2790 118),Z6452,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4016 u72 72) u102 102),Z7254,(R u15 Z622 15)⟩,⟨Z1500,Z5099,Z1500,Z1500⟩,⟨Z2247,Z5830,Z2247,Z2247⟩,⟨Z3087,(R Z6566 u122 122),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z757 79),Z4354,(R Z7463 u108 108),(R u79 Z757 79)⟩,⟨Z1812,Z5255,Z1812,Z1812⟩,⟨Z2390,Z6091,Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z6700 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,Z7044,(R u65 Z71 65)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z4710,(R Z7696 u122 122),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2029,Z5500,Z2029,Z2029⟩,⟨(R u113 Z2635 113),Z6252,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3769,Z7173,(R u1 Z414 1)⟩,⟨(R Z1366 u31 31),(R (R Z4870 u72 72) u102 102),(R Z7803 u108 108),(R Z1366 u31 31)⟩,⟨Z2139,Z5780,Z2139,Z2139⟩,⟨(R u127 Z2849 127),Z6479,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z692,(R Z4048 u72 72),(R Z7277 u122 122),Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5155,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2313,Z5852,Z2313,Z2313⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6600 u122 122),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4488,Z7584,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1843 u4 4),(R Z5284 u102 102),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6128,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6912 u108 108),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3661,Z7100,(R u76 (R u68 Z175 68) 76)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z4771 u72 72),(R Z7717 u122 122),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2045,(R Z5624 u102 102),Z2045,Z2045⟩,⟨Z2680,Z6310,Z2680,Z2680⟩⟩,⟨⟨Z466,Z3858,(R Z7197 u108 108),Z466⟩,⟨(R u26 Z1398 26),(R Z4887 u72 72),(R Z7841 u122 122),(R u26 Z1398 26)⟩,⟨Z2155,(R Z5797 u102 102),Z2155,Z2155⟩,⟨(R u49 Z2921 49),Z6507,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z715,Z4180,(R Z7338 u108 108),Z715⟩,⟨Z1712,Z5176,Z1712,Z1712⟩,⟨Z2345,Z6030,Z2345,Z2345⟩,⟨Z3177,Z6632,Z3177,Z3177⟩⟩,⟨⟨Z960,Z4576,(R (R Z7626 u108 108) u122 122),Z960⟩,⟨Z1885,Z5302,Z1885,Z1885⟩,⟨(R u49 Z2509 49),Z6158,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3373,(R Z6977 u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z7000 u122 122),(R u65 Z21 65)⟩,⟨Z1000,Z4628,(R Z7655 u108 108),Z1000⟩,⟨Z1935,Z5466,Z1935,Z1935⟩,⟨(R u113 Z2536 113),Z6198,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z244,Z3701,Z7124,Z244⟩,⟨(R u26 Z1290 26),(R Z4809 u72 72),(R Z7749 u108 108),(R u26 Z1290 26)⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u49 Z2719 49),Z6422,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3978 u72 72),Z7238,(R u79 Z556 79)⟩,⟨Z1479,Z5067,Z1479,Z1479⟩,⟨Z2212,Z5817,Z2212,Z2212⟩,⟨(R u127 Z3049 127),Z6542,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4324,(R Z7418 u108 108),(R u79 Z744 79)⟩,⟨Z1786,Z5219,Z1786,Z1786⟩,⟨Z2366,Z6072,Z2366,Z2366⟩,⟨(R u63 Z3238 63),(R Z6672 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7022 u108 108),(R u1 Z42 1)⟩,⟨(R u86 Z1057 86),Z4678,(R Z7678 u108 108),(R u86 Z1057 86)⟩,⟨Z2006,Z5484,Z2006,Z2006⟩,⟨(R u113 Z2577 113),Z6222,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3741,(R Z7153 u108 108),(R u15 Z320 15)⟩,⟨(R u26 Z1306 26),(R Z4848 u72 72),(R Z7777 u108 108),(R u26 Z1306 26)⟩,⟨Z2121,Z5768,Z2121,Z2121⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6458,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4024 u72 72),(R Z7260 u108 108),(R u79 Z647 79)⟩,⟨(R u26 Z1506 26),Z5125,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2254,Z5835,Z2254,Z2254⟩,⟨Z3093,Z6572,Z3093,Z3093⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4362,(R Z7480 u108 108),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1817,Z5271,Z1817,Z1817⟩,⟨Z2397,(R Z6100 u122 122),Z2397,Z2397⟩,⟨(R u127 Z3261 127),Z6889,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,(R Z7052 u122 122),(R u1 Z102 1)⟩,⟨(R u24 Z1130 24),Z4722,(R Z7700 u108 108),(R u24 Z1130 24)⟩,⟨Z2033,Z5506,Z2033,Z2033⟩,⟨Z2664,Z6264,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z434 65),Z3793,Z7178,(R u65 Z434 65)⟩,⟨Z1375,(R (R Z4874 u72 72) u102 102),(R (R Z7811 u108 108) u122 122),Z1375⟩,⟨Z2143,Z5785,Z2143,Z2143⟩,⟨Z2859,Z6484,Z2859,Z2859⟩⟩,⟨⟨Z696,Z4150,(R Z7282 u122 122),Z696⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5159 u102 102),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨Z2326,Z5857,Z2326,Z2326⟩,⟨(R u63 Z3136 63),Z6608,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u86 Z902 86),Z4508,(R Z7592 u108 108),(R u86 Z902 86)⟩,⟨Z1850,Z5288,Z1850,Z1850⟩,⟨Z2467,Z6135,Z2467,Z2467⟩,⟨(R u127 Z3293 127),Z6929,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3670,(R Z7106 u122 122),(R u68 Z183 68)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z4776 u72 72),(R Z7724 u108 108),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2049,Z5652,Z2049,Z2049⟩,⟨Z2687,(R Z6331 u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u76 Z489 76),Z3863,Z7217,(R u76 Z489 76)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z4891 u72 72),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2169,(R Z5801 u102 102),Z2169,Z2169⟩,⟨(R u113 Z2953 113),(R Z6514 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z719,Z4188,Z7350,Z719⟩,⟨Z1733,Z5183,Z1733,Z1733⟩,⟨Z2350,Z6035,Z2350,Z2350⟩,⟨Z3200,Z6639,Z3200,Z3200⟩⟩,⟨⟨Z965,Z4586,Z7634,Z965⟩,⟨Z1896,Z5307,Z1896,Z1896⟩,⟨(R u49 Z2515 49),(R Z6167 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,Z6982,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,(R Z6987 u108 108),(R u1 Z4 1)⟩,⟨(R u24 Z971 24),(R Z4598 u102 102),(R Z7642 u122 122),(R u24 Z971 24)⟩,⟨(R Z1918 u102 102),Z5312,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2525 113),Z6176,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3683,Z7111,(R u1 Z201 1)⟩,⟨(R u26 Z1236 26),(R Z4781 u72 72),Z7733,(R u26 Z1236 26)⟩,⟨Z2055,Z5670,Z2055,Z2055⟩,⟨Z2693,(R Z6347 u122 122),Z2693,Z2693⟩⟩,⟨⟨(R Z510 u90 90),Z3874,Z7223,(R Z510 u90 90)⟩,⟨(R u76 Z1440 76),(R Z4898 u72 72),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5806 u102 102),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z2977,Z6522,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z726 15),Z4222,Z7367,(R u15 Z726 15)⟩,⟨Z1753,Z5190,Z1753,Z1753⟩,⟨Z2355,Z6055,Z2355,Z2355⟩,⟨(R u118 Z3212 118),(R Z6650 u122 122),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3505,Z7006,(R u65 Z26 65)⟩,⟨Z1011,Z4644,(R Z7662 u108 108),Z1011⟩,⟨Z1946,Z5471,Z1946,Z1946⟩,⟨(R u49 Z2543 49),Z6206,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3719,(R Z7132 u108 108),(R Z271 u22 22)⟩,⟨(R u26 Z1295 26),(R (R Z4829 u72 72) u102 102),Z7755,(R u26 Z1295 26)⟩,⟨Z2104,(R Z5755 u102 102),Z2104,Z2104⟩,⟨(R u113 Z2738 113),Z6436,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z3992 u72 72),Z7245,(R u76 (R u68 Z602 68) 76)⟩,⟨Z1492,Z5072,Z1492,Z1492⟩,⟨(R Z2237 u108 108),Z5823,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6551 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4338,(R Z7429 u108 108),(R u79 Z749 79)⟩,⟨Z1797,Z5243,Z1797,Z1797⟩,⟨Z2377,Z6080,Z2377,Z2377⟩,⟨(R u127 Z3250 127),(R Z6680 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,Z7031,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1108 86),Z4692,Z7688,(R u86 Z1108 86)⟩,⟨Z2015,Z5492,Z2015,Z2015⟩,⟨(R u113 Z2621 113),(R Z6232 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3760,Z7159,(R u79 Z346 79)⟩,⟨Z1341,(R Z4863 u72 72),(R Z7787 u108 108),Z1341⟩,⟨Z2131,Z5773,Z2131,Z2131⟩,⟨(R u63 Z2826 63),Z6466,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4034 u72 72),Z7266,(R u79 Z659 79)⟩,⟨(R u32 Z1516 32),Z5136,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2266 u12 12),Z5841,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3106,(R Z6583 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4436 u102 102),Z7570,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1823,(R Z5277 u102 102),Z1823,Z1823⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6108,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),Z6905,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3642,(R Z7067 u122 122),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1176 u88 88),(R Z4758 u72 72),(R Z7707 u108 108),(R Z1176 u88 88)⟩,⟨Z2038,Z5613,Z2038,Z2038⟩,⟨Z2669,Z6283,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R Z7183 u108 108),(R u65 Z447 65)⟩,⟨Z1389,(R Z4879 u72 72),(R (R Z7826 u108 108) u122 122),Z1389⟩,⟨Z2148,(R Z5790 u102 102),Z2148,Z2148⟩,⟨(R u118 Z2888 118),Z6495,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z706,Z4160,(R Z7289 u122 122),Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5164 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2331,Z5863,Z2331,Z2331⟩,⟨(R u127 Z3154 127),Z6618,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z940,Z4562,(R Z7604 u122 122),Z940⟩,⟨(R u68 Z1860 68),Z5295,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2494,Z6147,Z2494,Z2494⟩,⟨Z3317,(R Z6970 u122 122),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z6992,(R u1 Z8 1)⟩,⟨(R u24 Z977 24),(R Z4606 u102 102),Z7646,(R u24 Z977 24)⟩,⟨Z1923,Z5440,Z1923,Z1923⟩,⟨(R u113 Z2529 113),Z6187,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3689,(R Z7117 u122 122),(R u65 Z226 65)⟩,⟨Z1280,(R Z4801 u72 72),(R Z7740 u122 122),Z1280⟩,⟨Z2073,(R Z5677 u102 102),Z2073,Z2073⟩,⟨Z2697,Z6410,Z2697,Z2697⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3879,Z7228,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1464,(R Z4902 u72 72),Z1464,Z1464⟩,⟨Z2189,(R Z5810 u102 102),Z2189,Z2189⟩,⟨(R u26 Z2984 26),(R Z6532 u122 122),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z731 15),Z4238,Z7380,(R u15 Z731 15)⟩,⟨Z1762,Z5210,Z1762,Z1762⟩,⟨Z2359,Z6060,Z2359,Z2359⟩,⟨(R u118 Z3223 118),(R Z6656 u108 108),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R Z7011 u108 108),(R u65 Z30 65)⟩,⟨Z1023,Z4658,(R Z7668 u108 108),Z1023⟩,⟨Z1989,(R Z5476 u102 102),Z1989,Z1989⟩,⟨(R u49 Z2550 49),Z6212,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3726,Z7137,(R u86 Z290 86)⟩,⟨(R u26 Z1299 26),(R Z4836 u72 72),(R (R Z7762 u108 108) u122 122),(R u26 Z1299 26)⟩,⟨Z2109,(R Z5759 u102 102),Z2109,Z2109⟩,⟨(R u113 Z2745 113),(R Z6447 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z618,(R Z4010 u72 72),Z7250,Z618⟩,⟨Z1496,Z5094,Z1496,Z1496⟩,⟨Z2243,Z5827,Z2243,Z2243⟩,⟨Z3071,Z6558,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z753 79),Z4346,(R Z7443 u122 122),(R u79 Z753 79)⟩,⟨Z1808,(R Z5249 u102 102),Z1808,Z1808⟩,⟨Z2384,Z6087,Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z6691,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7041,(R u65 Z68 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4700,(R Z7692 u108 108),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2025,Z5497,Z2025,Z2025⟩,⟨(R u113 Z2632 113),Z6246,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3764,(R (R Z7166 u108 108) u122 122),(R u24 Z369 24)⟩,⟨(R Z1362 u31 31),(R Z4867 u72 72),(R Z7798 u108 108),(R Z1362 u31 31)⟩,⟨Z2136,Z5777,Z2136,Z2136⟩,⟨(R u127 Z2841 127),(R Z6475 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z688,(R Z4042 u72 72),(R Z7273 u108 108),Z688⟩,⟨Z1536,Z5152,Z1536,Z1536⟩,⟨Z2300,Z5848,Z2300,Z2300⟩,⟨(R (R Z3120 u108 108) u122 122),Z6591,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4458,(R Z7577 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1830,(R Z5281 u102 102),Z1830,Z1830⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6120,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),Z6909,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,Z7096,(R u65 Z128 65)⟩,⟨Z1181,(R Z4766 u72 72),(R Z7713 u108 108),Z1181⟩,⟨Z2042,(R Z5621 u102 102),Z2042,Z2042⟩,⟨Z2673,(R Z6292 u122 122),Z2673,Z2673⟩⟩,⟨⟨Z455,Z3847,Z7191,Z455⟩,⟨Z1394,(R Z4883 u72 72),(R Z7834 u108 108),Z1394⟩,⟨Z2152,(R Z5794 u102 102),Z2152,Z2152⟩,⟨(R Z2910 u88 88),Z6503,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z712,Z4172,(R Z7331 u122 122),Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5172,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2342,Z5870,Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z6627 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z950,Z4570,Z7619,Z950⟩,⟨Z1873,Z5299,Z1873,Z1873⟩,⟨(R Z2503 u108 108),(R Z6152 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3324,Z6974,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z6996 u108 108),(R u1 Z18 1)⟩,⟨(R u24 Z988 24),(R Z4616 u102 102),(R Z7651 u122 122),(R u24 Z988 24)⟩,⟨Z1929,Z5451,Z1929,Z1929⟩,⟨(R u113 Z2533 113),Z6194,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3696,Z7121,(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R Z4806 u72 72),Z7744,(R Z1286 u90 90)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5692,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u49 Z2712 49),Z6415,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3883,Z7234,(R u79 Z550 79)⟩,⟨(R Z1470 u31 31),Z5063,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2197,(R Z5814 u102 102),Z2197,Z2197⟩,⟨(R u63 Z3037 63),Z6538,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4250,Z7392,(R (R u15 Z741 15) u31 31)⟩,⟨Z1771,Z5215,Z1771,Z1771⟩,⟨Z2363,Z6067,Z2363,Z2363⟩,⟨(R u63 Z3234 63),Z6664,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7017 u108 108),Z35⟩,⟨(R u86 Z1051 86),Z4672,(R Z7673 u108 108),(R u86 Z1051 86)⟩,⟨Z2002,(R Z5480 u102 102),Z2002,Z2002⟩,⟨(R u113 Z2571 113),Z6218,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,Z7146,(R u15 Z309 15)⟩,⟨(R u26 Z1303 26),(R Z4843 u72 72),(R Z7771 u108 108),(R u26 Z1303 26)⟩,⟨Z2115,Z5764,Z2115,Z2115⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6454,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4018 u72 72),(R Z7256 u122 122),(R u15 Z634 15)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5100,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2248,Z5831,Z2248,Z2248⟩,⟨Z3088,(R Z6567 u122 122),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z760 15),Z4356,(R Z7474 u108 108),(R u15 Z760 15)⟩,⟨Z1813,Z5256,Z1813,Z1813⟩,⟨Z2393,Z6092,Z2393,Z2393⟩,⟨(R u127 Z3258 127),(R Z6706 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7046,Z88⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4712,Z7697,(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2030,Z5503,Z2030,Z2030⟩,⟨(R u113 Z2636 113),Z6255,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3771,Z7175,(R u1 Z415 1)⟩,⟨Z1369,(R (R Z4871 u72 72) u102 102),(R Z7807 u122 122),Z1369⟩,⟨Z2140,Z5781,Z2140,Z2140⟩,⟨(R u127 Z2850 127),Z6480,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z693,Z4124,(R Z7278 u108 108),Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5156,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2317,Z5853,Z2317,Z2317⟩,⟨Z3124,Z6602,Z3124,Z3124⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4492,(R Z7587 u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1845,Z5285,Z1845,Z1845⟩,⟨Z2454,Z6130,Z2454,Z2454⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6913,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3663,Z7101,(R u76 (R u68 Z176 68) 76)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z4772 u72 72),(R Z7718 u108 108),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2046,Z5636,Z2046,Z2046⟩,⟨Z2681,Z6311,Z2681,Z2681⟩⟩,⟨⟨(R u26 Z478 26),Z3860,Z7199,(R u26 Z478 26)⟩,⟨(R u32 Z1399 32),(R Z4888 u72 72),(R Z7843 u108 108),(R u32 Z1399 32)⟩,⟨Z2156,(R Z5798 u102 102),Z2156,Z2156⟩,⟨(R u49 Z2926 49),Z6508,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z716,Z4182,Z7340,Z716⟩,⟨Z1723,Z5177,Z1723,Z1723⟩,⟨Z2347,Z6031,Z2347,Z2347⟩,⟨Z3196,(R Z6635 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z961,Z4578,(R Z7629 u122 122),Z961⟩,⟨Z1892,Z5303,Z1892,Z1892⟩,⟨(R u49 Z2510 49),Z6159,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,Z6978,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7001,(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z4630,Z7656,(R u68 Z1004 68)⟩,⟨Z1937,Z5467,Z1937,Z1937⟩,⟨(R u113 Z2537 113),Z6199,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z247,Z3703,Z7125,Z247⟩,⟨(R u26 Z1291 26),(R Z4810 u72 72),Z7750,(R u26 Z1291 26)⟩,⟨Z2084,Z5704,Z2084,Z2084⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6424,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3980 u72 72),Z7240,(R u79 Z557 79)⟩,⟨Z1480,Z5068,Z1480,Z1480⟩,⟨Z2214,Z5818,Z2214,Z2214⟩,⟨(R u127 Z3050 127),Z6543,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4330,(R Z7422 u122 122),(R u79 Z745 79)⟩,⟨Z1788,Z5220,Z1788,Z1788⟩,⟨Z2367,Z6074,Z2367,Z2367⟩,⟨(R u63 Z3239 63),(R Z6675 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R Z7026 u122 122),(R u1 Z43 1)⟩,⟨(R u86 Z1058 86),Z4680,(R Z7679 u108 108),(R u86 Z1058 86)⟩,⟨Z2007,Z5486,Z2007,Z2007⟩,⟨Z2594,Z6223,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z340 79),Z3745,Z7154,(R u79 Z340 79)⟩,⟨(R u26 Z1307 26),(R (R Z4859 u72 72) u102 102),Z7778,(R u26 Z1307 26)⟩,⟨Z2122,Z5769,Z2122,Z2122⟩,⟨Z2806,Z6459,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z648 79),(R Z4026 u72 72),Z7261,(R u79 Z648 79)⟩,⟨(R u26 Z1507 26),Z5128,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2256,Z5836,Z2256,Z2256⟩,⟨Z3094,Z6574,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z767 15),Z4364,(R (R Z7482 u108 108) u122 122),(R u15 Z767 15)⟩,⟨Z1818,Z5273,Z1818,Z1818⟩,⟨(R Z2398 u102 102),Z6102,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3262 127),Z6890,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,Z7057,(R u1 Z103 1)⟩,⟨Z1167,Z4726,Z7702,Z1167⟩,⟨Z2034,Z5507,Z2034,Z2034⟩,⟨Z2665,Z6268,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z437 65),Z3794,Z7179,(R u65 Z437 65)⟩,⟨Z1376,(R (R Z4875 u72 72) u102 102),Z7819,Z1376⟩,⟨Z2144,Z5786,Z2144,Z2144⟩,⟨(R u24 Z2877 24),(R Z6490 u122 122),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z697,Z4152,(R Z7283 u108 108),Z697⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z5160 u102 102),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2327,Z5858,Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z6611 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4554 u102 102),(R Z7596 u122 122),(R u86 Z903 86)⟩,⟨(R u68 Z1851 68),Z5289,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2475,Z6136,Z2475,Z2475⟩,⟨(R u127 Z3295 127),Z6959,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3671,Z7107,(R u76 (R u68 Z187 68) 76)⟩,⟨(R u24 Z1201 24),(R Z4777 u72 72),(R (R Z7726 u108 108) u122 122),(R u24 Z1201 24)⟩,⟨Z2050,(R Z5663 u102 102),Z2050,Z2050⟩,⟨Z2688,Z6336,Z2688,Z2688⟩⟩,⟨⟨Z492,Z3864,Z7218,Z492⟩,⟨(R u32 Z1412 32),(R Z4892 u72 72),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2171,(R Z5802 u102 102),Z2171,Z2171⟩,⟨(R u113 Z2955 113),(R Z6515 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z720,Z4194,(R Z7352 u122 122),Z720⟩,⟨Z1734,Z5186,Z1734,Z1734⟩,⟨Z2351,Z6036,Z2351,Z2351⟩,⟨(R Z3201 u54 54),Z6640,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z966,Z4588,Z7636,Z966⟩,⟨Z1897,Z5308,Z1897,Z1897⟩,⟨(R u49 Z2518 49),(R Z6168 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,Z6983,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,Z6988,(R u1 Z5 1)⟩,⟨Z972,(R Z4600 u102 102),Z7643,Z972⟩,⟨(R Z1919 u102 102),Z5431,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2526 113),Z6182,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3684,Z7112,(R u1 Z213 1)⟩,⟨Z1273,(R Z4782 u72 72),Z7734,Z1273⟩,⟨Z2061,Z5671,Z2061,Z2061⟩,⟨Z2694,Z6402,Z2694,Z2694⟩⟩,⟨⟨Z512,Z3875,Z7224,Z512⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z4899 u72 72),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5807 u102 102),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u26 Z2978 26),Z6523,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z727 15),Z4228,(R Z7372 u108 108),(R u15 Z727 15)⟩,⟨(R Z1759 u102 102),Z5191,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2356,Z6056,Z2356,Z2356⟩,⟨(R u118 Z3217 118),(R Z6651 u122 122),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,(R Z7008 u122 122),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z4648,Z7663,(R u68 Z1012 68)⟩,⟨Z1977,Z5472,Z1977,Z1977⟩,⟨(R u49 Z2544 49),Z6207,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3721,Z7133,(R Z272 u22 22)⟩,⟨(R u26 Z1296 26),(R Z4831 u72 72),(R Z7758 u122 122),(R u26 Z1296 26)⟩,⟨Z2105,(R Z5756 u102 102),Z2105,Z2105⟩,⟨(R u113 Z2739 113),Z6438,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z3998 u72 72),(R Z7247 u122 122),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1493,Z5090,Z1493,Z1493⟩,⟨(R Z2238 u108 108),Z5824,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6552 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4340,Z7431,(R u79 Z750 79)⟩,⟨Z1798,Z5244,Z1798,Z1798⟩,⟨Z2378,(R Z6083 u108 108),Z2378,Z2378⟩,⟨(R u127 Z3251 127),(R (R Z6686 u108 108) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3595,(R Z7033 u122 122),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u118 (R u86 Z1109 86) 118),Z4694,Z7689,(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2016,Z5493,Z2016,Z2016⟩,⟨(R u113 Z2622 113),Z6236,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3761,(R Z7162 u122 122),(R Z349 u72 72)⟩,⟨Z1343,(R Z4864 u72 72),(R Z7788 u108 108),Z1343⟩,⟨Z2133,Z5774,Z2133,Z2133⟩,⟨(R u127 Z2834 127),Z6467,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4036 u72 72),(R Z7267 u108 108),(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),Z5137,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2267 u12 12),Z5843,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3115,(R Z6584 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4444,Z7571,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1824,(R Z5278 u102 102),Z1824,Z1824⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6110,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),Z6906,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3644,Z7071,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1177 u88 88),(R (R Z4759 u72 72) u102 102),Z7708,(R Z1177 u88 88)⟩,⟨Z2039,Z5614,Z2039,Z2039⟩,⟨Z2670,Z6284,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z449 65),Z3828,Z7184,(R u65 Z449 65)⟩,⟨Z1390,(R Z4880 u72 72),(R Z7829 u122 122),Z1390⟩,⟨Z2149,(R Z5791 u102 102),Z2149,Z2149⟩,⟨(R u118 Z2896 118),Z6496,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z707,Z4164,(R Z7291 u122 122),Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5165,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2338,Z5864,Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6619,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z941,Z4564,(R Z7611 u122 122),Z941⟩,⟨(R u68 Z1863 68),Z5296,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2495,Z6148,Z2495,Z2495⟩,⟨Z3318,Z6971,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,Z6993,(R u1 Z9 1)⟩,⟨Z979,(R Z4608 u102 102),(R Z7647 u108 108),Z979⟩,⟨Z1925,Z5441,Z1925,Z1925⟩,⟨(R u113 Z2530 113),Z6188,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,Z7118,(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),(R Z4803 u72 72),Z7741,(R Z1282 u90 90)⟩,⟨(R Z2077 u102 102),(R Z5679 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2698,Z6411,Z2698,Z2698⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3880,Z7231,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1465,(R Z4903 u72 72),Z1465,Z1465⟩,⟨Z2191,(R Z5811 u102 102),Z2191,Z2191⟩,⟨Z2986,Z6534,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z732 15),Z4240,Z7385,(R u15 Z732 15)⟩,⟨(R Z1763 u102 102),Z5212,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2360,Z6062,Z2360,Z2360⟩,⟨(R Z3226 u122 122),Z6659,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,Z7012,(R u65 Z31 65)⟩,⟨(R Z1044 u22 22),Z4660,Z7669,(R Z1044 u22 22)⟩,⟨Z1990,(R Z5477 u102 102),Z1990,Z1990⟩,⟨(R u49 Z2551 49),(R Z6214 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3729,(R Z7140 u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 Z1300 26),(R Z4839 u72 72),(R Z7765 u122 122),(R u26 Z1300 26)⟩,⟨Z2110,(R Z5760 u102 102),Z2110,Z2110⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6448 u122 122),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4012 u72 72),Z7251,(R u15 Z619 15)⟩,⟨Z1497,Z5095,Z1497,Z1497⟩,⟨Z2244,Z5828,Z2244,Z2244⟩,⟨Z3085,Z6559,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z754 79),Z4348,(R Z7456 u108 108),(R u79 Z754 79)⟩,⟨Z1809,Z5252,Z1809,Z1809⟩,⟨Z2386,Z6088,Z2386,Z2386⟩,⟨(R u127 Z3255 127),Z6692,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z7042,(R u65 Z69 65)⟩,⟨(R u86 Z1119 86),Z4704,Z7693,(R u86 Z1119 86)⟩,⟨Z2027,Z5498,Z2027,Z2027⟩,⟨(R u113 Z2633 113),Z6248,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z375 u4 4),Z3765,(R Z7169 u122 122),(R Z375 u4 4)⟩,⟨(R Z1363 u31 31),(R (R Z4868 u72 72) u102 102),Z7799,(R Z1363 u31 31)⟩,⟨Z2137,Z5778,Z2137,Z2137⟩,⟨(R u127 Z2846 127),(R Z6476 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z689,(R Z4044 u72 72),Z7274,Z689⟩,⟨(R u86 Z1546 86),Z5153,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2303,Z5849,Z2303,Z2303⟩,⟨(R (R Z3121 u108 108) u122 122),Z6592,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4476,Z7581,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1832,(R Z5282 u102 102),Z1832,Z1832⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6122,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6910,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,Z7097,(R u65 Z129 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z4767 u72 72),Z7714,(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2043,(R Z5622 u102 102),Z2043,Z2043⟩,⟨Z2678,Z6300,Z2678,Z2678⟩⟩,⟨⟨Z459,Z3854,Z7193,Z459⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z4885 u72 72),(R (R Z7836 u108 108) u122 122),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2153,(R Z5795 u102 102),Z2153,Z2153⟩,⟨Z2912,Z6504,Z2912,Z2912⟩⟩,⟨⟨Z713,Z4176,Z7332,Z713⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5173,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2343,Z5915,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6628 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z951,Z4572,(R Z7622 u122 122),Z951⟩,⟨Z1874,Z5300,Z1874,Z1874⟩,⟨Z2504,Z6155,Z2504,Z2504⟩,⟨Z3326,Z6975,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z6997,(R u65 Z19 65)⟩,⟨Z998,(R Z4620 u102 102),Z7652,Z998⟩,⟨Z1931,Z5453,Z1931,Z1931⟩,⟨(R u113 Z2534 113),Z6195,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3697,Z7122,(R u65 Z238 65)⟩,⟨Z1287,(R Z4807 u72 72),Z7745,Z1287⟩,⟨(R Z2081 u72 72),Z5694,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u49 Z2713 49),Z6416,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3885,Z7235,(R u79 Z551 79)⟩,⟨(R Z1471 u31 31),(R Z5064 u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2198,(R Z5815 u102 102),Z2198,Z2198⟩,⟨Z3042,Z6539,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z742 79),Z4318,(R Z7396 u122 122),(R u79 Z742 79)⟩,⟨Z1772,Z5216,Z1772,Z1772⟩,⟨Z2364,Z6068,Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R Z6670 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,Z7018,(R u1 Z40 1)⟩,⟨(R u86 Z1052 86),Z4674,Z7674,(R u86 Z1052 86)⟩,⟨Z2003,Z5481,Z2003,Z2003⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6219,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3738,(R Z7147 u108 108),(R u15 Z315 15)⟩,⟨(R u26 Z1304 26),(R Z4845 u72 72),Z7773,(R u26 Z1304 26)⟩,⟨Z2116,Z5765,Z2116,Z2116⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6455,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4020 u72 72),Z7257,(R u79 Z645 79)⟩,⟨(R u32 Z1503 32),Z5101,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2250,Z5832,Z2250,Z2250⟩,⟨Z3091,(R Z6568 u122 122),Z3091,Z3091⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4358,(R Z7478 u122 122),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1814,(R Z5268 u102 102),Z1814,Z1814⟩,⟨(R Z2395 u102 102),(R Z6098 u122 122),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3259 127),(R Z6707 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z7048 u108 108),(R u1 Z100 1)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4716,Z7698,(R (R u86 Z1123 86) u88 88)⟩,⟨Z2031,Z5504,Z2031,Z2031⟩,⟨Z2645,Z6256,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z424 1),Z3773,Z7176,(R u1 Z424 1)⟩,⟨Z1370,(R (R Z4872 u72 72) u102 102),(R Z7808 u108 108),Z1370⟩,⟨Z2141,Z5783,Z2141,Z2141⟩,⟨(R u127 Z2852 127),Z6482,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z694,Z4130,Z7279,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5157 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2318,Z5854,Z2318,Z2318⟩,⟨(R u63 Z3127 63),Z6603,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z864,Z4500,Z7588,Z864⟩,⟨Z1847,Z5286,Z1847,Z1847⟩,⟨Z2465,Z6131,Z2465,Z2465⟩,⟨(R u127 Z3291 127),Z6914,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3665,(R Z7102 u108 108),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 Z1192 24),(R Z4774 u72 72),(R Z7722 u122 122),(R u24 Z1192 24)⟩,⟨Z2047,Z5645,Z2047,Z2047⟩,⟨Z2682,Z6312,Z2682,Z2682⟩⟩,⟨⟨(R Z481 u12 12),Z3861,Z7215,(R Z481 u12 12)⟩,⟨(R u32 Z1401 32),(R Z4889 u72 72),(R (R Z7845 u108 108) u122 122),(R u32 Z1401 32)⟩,⟨Z2159,(R Z5799 u102 102),Z2159,Z2159⟩,⟨(R u49 Z2932 49),Z6511,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z717,Z4184,Z7346,Z717⟩,⟨Z1724,Z5178,Z1724,Z1724⟩,⟨Z2348,Z6032,Z2348,Z2348⟩,⟨(R Z3198 u54 54),(R Z6636 u108 108),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z962,Z4580,(R Z7631 u122 122),Z962⟩,⟨Z1893,Z5304,Z1893,Z1893⟩,⟨(R u49 Z2511 49),Z6160,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,Z6979,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z7002,(R u65 Z23 65)⟩,⟨Z1005,Z4634,Z7657,Z1005⟩,⟨Z1939,Z5468,Z1939,Z1939⟩,⟨(R u113 Z2538 113),Z6200,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z262,Z3708,(R Z7127 u122 122),Z262⟩,⟨(R u26 Z1292 26),(R Z4811 u72 72),Z7751,(R u26 Z1292 26)⟩,⟨Z2087,Z5707,Z2087,Z2087⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6428,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z3982 u72 72),Z7241,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1482,Z5069,Z1482,Z1482⟩,⟨Z2229,Z5819,Z2229,Z2229⟩,⟨(R u127 Z3051 127),Z6544,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4332,Z7424,(R u79 Z746 79)⟩,⟨Z1789,Z5221,Z1789,Z1789⟩,⟨Z2368,Z6075,Z2368,Z2368⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6676 u108 108),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R Z7027 u108 108),(R u1 Z44 1)⟩,⟨Z1063,Z4682,(R (R Z7681 u108 108) u122 122),Z1063⟩,⟨Z2009,Z5489,Z2009,Z2009⟩,⟨(R u49 Z2597 49),Z6224,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3756,Z7155,(R u79 Z341 79)⟩,⟨(R u26 Z1308 26),(R Z4860 u72 72),Z7779,(R u26 Z1308 26)⟩,⟨Z2125,Z5770,Z2125,Z2125⟩,⟨(R u63 Z2814 63),Z6460,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4028 u72 72),Z7262,(R u79 Z656 79)⟩,⟨Z1510,(R Z5129 u102 102),Z1510,Z1510⟩,⟨Z2259,Z5838,Z2259,Z2259⟩,⟨Z3095,Z6576,Z3095,Z3095⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4366,Z7567,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1819,Z5274,Z1819,Z1819⟩,⟨(R Z2399 u102 102),Z6103,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3263 127),(R Z6896 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z7061,(R u1 Z104 1)⟩,⟨Z1168,Z4732,(R Z7704 u122 122),Z1168⟩,⟨Z2035,Z5508,Z2035,Z2035⟩,⟨Z2666,Z6272,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z440 65),Z3797,Z7180,(R u65 Z440 65)⟩,⟨Z1381,(R Z4876 u72 72),(R Z7822 u122 122),Z1381⟩,⟨Z2145,Z5787,Z2145,Z2145⟩,⟨(R u24 Z2878 24),(R Z6491 u122 122),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z702,(R Z4154 u102 102),(R Z7284 u108 108),Z702⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5161 u102 102),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2328,Z5859,Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z6612 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4556 u102 102),Z7598,(R Z914 u90 90)⟩,⟨(R u68 Z1854 68),Z5292,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2477,Z6140,Z2477,Z2477⟩,⟨(R u127 Z3296 127),Z6960,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3672,Z7108,(R (R u68 Z190 68) u72 72)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z4778 u72 72),Z7727,(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2051,Z5665,Z2051,Z2051⟩,⟨Z2690,Z6338,Z2690,Z2690⟩⟩,⟨⟨(R u76 Z496 76),Z3866,Z7220,(R u76 Z496 76)⟩,⟨(R u76 Z1428 76),(R Z4893 u72 72),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2180,(R Z5803 u102 102),Z2180,Z2180⟩,⟨(R u113 Z2956 113),(R Z6516 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z721,Z4216,Z7353,Z721⟩,⟨Z1735,Z5187,Z1735,Z1735⟩,⟨Z2352,Z6040,Z2352,Z2352⟩,⟨(R Z3202 u54 54),Z6642,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z967,(R Z4590 u102 102),Z7637,Z967⟩,⟨Z1911,Z5309,Z1911,Z1911⟩,⟨(R u49 Z2521 49),Z6170,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3420,Z6984,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,Z6989,(R u1 Z6 1)⟩,⟨Z974,(R Z4602 u102 102),Z7644,Z974⟩,⟨(R Z1920 u102 102),Z5437,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2527 113),Z6184,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R Z7113 u108 108),(R u65 Z221 65)⟩,⟨Z1274,(R Z4783 u72 72),(R Z7736 u108 108),Z1274⟩,⟨Z2062,(R Z5675 u102 102),Z2062,Z2062⟩,⟨Z2695,Z6406,Z2695,Z2695⟩⟩,⟨⟨(R u15 Z529 15),Z3876,(R Z7226 u122 122),(R u15 Z529 15)⟩,⟨Z1447,(R Z4900 u72 72),Z1447,Z1447⟩,⟨(R Z2187 u122 122),(R Z5808 u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u26 Z2981 26),Z6524,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z728 15),Z4232,Z7374,(R u15 Z728 15)⟩,⟨(R Z1760 u102 102),Z5192,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2357,Z6058,Z2357,Z2357⟩,⟨(R u118 Z3218 118),(R Z6652 u122 122),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,Z7009,(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z4652,Z7664,(R u68 Z1016 68)⟩,⟨Z1978,(R Z5473 u102 102),Z1978,Z1978⟩,⟨(R u49 Z2545 49),Z6208,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3722,Z7134,(R Z273 u22 22)⟩,⟨(R u26 Z1297 26),(R Z4834 u72 72),(R Z7759 u108 108),(R u26 Z1297 26)⟩,⟨Z2107,(R Z5757 u102 102),Z2107,Z2107⟩,⟨(R u113 Z2743 113),Z6440,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4000 u72 72),Z7248,(R u76 (R u68 Z608 68) 76)⟩,⟨Z1494,Z5092,Z1494,Z1494⟩,⟨(R Z2240 u108 108),Z5825,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),Z6555,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4342,Z7437,(R u79 Z751 79)⟩,⟨Z1799,Z5245,Z1799,Z1799⟩,⟨Z2380,(R Z6084 u108 108),Z2380,Z2380⟩,⟨(R u127 Z3252 127),(R (R Z6687 u108 108) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3596,Z7037,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1110 86),Z4696,Z7690,(R u86 Z1110 86)⟩,⟨Z2022,Z5495,Z2022,Z2022⟩,⟨(R u113 Z2623 113),Z6242,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3762,(R Z7163 u108 108),(R u24 Z356 24)⟩,⟨Z1355,(R Z4865 u72 72),(R (R Z7790 u108 108) u122 122),Z1355⟩,⟨Z2134,Z5775,Z2134,Z2134⟩,⟨(R u127 Z2837 127),Z6471,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z669,(R Z4038 u72 72),Z7269,Z669⟩,⟨(R u86 Z1534 86),Z5150,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2268 u12 12),Z5845,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6587,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4448,Z7572,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1826,(R Z5279 u102 102),Z1826,Z1826⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6112,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6907,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R Z7081 u122 122),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),(R Z4761 u72 72),Z7709,(R Z1179 u88 88)⟩,⟨Z2040,Z5615,Z2040,Z2040⟩,⟨Z2671,(R Z6290 u122 122),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z450 65),Z3829,Z7185,(R u65 Z450 65)⟩,⟨Z1392,(R Z4881 u72 72),(R Z7831 u122 122),Z1392⟩,⟨Z2150,(R Z5792 u102 102),Z2150,Z2150⟩,⟨(R u118 Z2897 118),Z6500,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z708,Z4168,Z7321,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5166,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2339,Z5865,Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6620,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z948,Z4565,(R Z7613 u108 108),Z948⟩,⟨(R Z1865 u108 108),Z5297,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2501 u108 108),(R Z6150 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3320,Z6972,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3465,Z6994,(R u1 Z10 1)⟩,⟨(R u24 Z981 24),(R Z4610 u102 102),Z7648,(R u24 Z981 24)⟩,⟨Z1926,(R Z5445 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2531 113),Z6190,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,Z7119,(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R (R Z4804 u72 72) u102 102),Z7742,(R Z1283 u90 90)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5681,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z2699,Z6412,Z2699,Z2699⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3881,Z7232,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1468 u31 31),Z5058,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2192,(R Z5812 u102 102),Z2192,Z2192⟩,⟨(R u63 Z3024 63),Z6535,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4242,(R Z7388 u108 108),(R u15 Z734 15)⟩,⟨Z1765,(R Z5213 u102 102),Z1765,Z1765⟩,⟨Z2361,Z6063,Z2361,Z2361⟩,⟨(R u63 Z3232 63),Z6660,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z7013,(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),Z4664,Z7670,(R Z1046 u22 22)⟩,⟨Z1999,(R Z5478 u102 102),Z1999,Z1999⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6215 u108 108),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z300,Z3730,Z7141,Z300⟩,⟨(R u26 Z1301 26),(R (R Z4840 u72 72) u102 102),(R Z7767 u122 122),(R u26 Z1301 26)⟩,⟨Z2112,Z5762,Z2112,Z2112⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6450,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4014 u72 72) u102 102),(R Z7252 u108 108),(R u15 Z621 15)⟩,⟨Z1499,Z5098,Z1499,Z1499⟩,⟨Z2245,Z5829,Z2245,Z2245⟩,⟨Z3086,Z6560,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z755 79),Z4350,(R Z7460 u122 122),(R u79 Z755 79)⟩,⟨Z1810,Z5254,Z1810,Z1810⟩,⟨Z2387,Z6090,Z2387,Z2387⟩,⟨(R u127 Z3256 127),(R Z6699 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z7043,(R u65 Z70 65)⟩,⟨(R u118 (R u86 Z1120 86) 118),Z4708,Z7694,(R u118 (R u86 Z1120 86) 118)⟩,⟨Z2028,Z5499,Z2028,Z2028⟩,⟨(R u113 Z2634 113),Z6250,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z406,Z3767,(R Z7171 u122 122),Z406⟩,⟨(R Z1364 u31 31),(R (R Z4869 u72 72) u102 102),Z7800,(R Z1364 u31 31)⟩,⟨Z2138,Z5779,Z2138,Z2138⟩,⟨(R u127 Z2847 127),Z6478,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z691,(R Z4046 u72 72),Z7275,Z691⟩,⟨(R (R Z1549 u90 90) u96 96),Z5154,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2304,Z5851,Z2304,Z2304⟩,⟨(R Z3122 u108 108),(R Z6599 u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4478 u102 102),(R Z7583 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1835,(R Z5283 u102 102),Z1835,Z1835⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6124,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z6911,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,Z7098,(R u65 Z130 65)⟩,⟨(R u24 Z1188 24),(R Z4769 u72 72),Z7715,(R u24 Z1188 24)⟩,⟨Z2044,(R Z5623 u102 102),Z2044,Z2044⟩,⟨Z2679,Z6302,Z2679,Z2679⟩⟩,⟨⟨(R u26 Z465 26),Z3855,Z7196,(R u26 Z465 26)⟩,⟨(R u26 Z1396 26),(R Z4886 u72 72),(R Z7839 u122 122),(R u26 Z1396 26)⟩,⟨Z2154,(R Z5796 u102 102),Z2154,Z2154⟩,⟨(R u49 Z2920 49),Z6506,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z714,Z4178,Z7334,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5174,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2344,(R Z5935 u108 108),Z2344,Z2344⟩,⟨Z3175,Z6631,Z3175,Z3175⟩⟩,⟨⟨Z952,Z4574,(R Z7623 u108 108),Z952⟩,⟨Z1879,Z5301,Z1879,Z1879⟩,⟨(R Z2505 u108 108),Z6156,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z6998,(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z4624,Z7653,(R u68 Z999 68)⟩,⟨Z1933,(R Z5464 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2535 113),Z6196,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3699,(R Z7123 u108 108),(R u65 Z239 65)⟩,⟨(R u26 Z1289 26),(R Z4808 u72 72),(R Z7747 u122 122),(R u26 Z1289 26)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5696,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u49 Z2717 49),Z6420,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3886,(R Z7237 u122 122),(R u79 Z555 79)⟩,⟨Z1478,Z5066,Z1478,Z1478⟩,⟨Z2203,(R Z5816 u102 102),Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z6540,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4322,Z7412,(R u79 Z743 79)⟩,⟨Z1783,Z5218,Z1783,Z1783⟩,⟨Z2365,Z6071,Z2365,Z2365⟩,⟨(R u63 Z3237 63),(R Z6671 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,Z7019,(R u1 Z41 1)⟩,⟨(R u86 Z1053 86),Z4676,(R Z7677 u122 122),(R u86 Z1053 86)⟩,⟨Z2004,Z5483,Z2004,Z2004⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6220,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3739,(R Z7151 u122 122),(R u15 Z318 15)⟩,⟨(R u26 Z1305 26),(R Z4846 u72 72),(R Z7775 u122 122),(R u26 Z1305 26)⟩,⟨Z2119,Z5766,Z2119,Z2119⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6456,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4022 u72 72),Z7258,(R u79 Z646 79)⟩,⟨(R u32 Z1504 32),Z5117,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2253,Z5833,Z2253,Z2253⟩,⟨Z3092,Z6571,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z762 15),Z4360,(R Z7479 u108 108),(R u15 Z762 15)⟩,⟨Z1815,Z5270,Z1815,Z1815⟩,⟨(R Z2396 u102 102),(R Z6099 u122 122),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3260 127),(R Z6708 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,Z7050,(R u1 Z101 1)⟩,⟨Z1129,Z4720,Z7699,Z1129⟩,⟨Z2032,Z5505,Z2032,Z2032⟩,⟨Z2647,Z6260,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z426 1),Z3774,Z7177,(R u1 Z426 1)⟩,⟨Z1371,(R (R Z4873 u72 72) u102 102),(R Z7809 u108 108),Z1371⟩,⟨Z2142,Z5784,Z2142,Z2142⟩,⟨Z2855,Z6483,Z2855,Z2855⟩⟩,⟨⟨Z695,Z4142,Z7280,Z695⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5158 u102 102),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2319,Z5855,Z2319,Z2319⟩,⟨(R u63 Z3128 63),Z6604,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z887 u22 22),Z4502,Z7590,(R Z887 u22 22)⟩,⟨(R u68 Z1848 68),Z5287,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2466,Z6132,Z2466,Z2466⟩,⟨(R u127 Z3292 127),(R Z6916 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3668,Z7104,(R u76 (R u68 Z182 68) 76)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R Z4775 u72 72) u102 102),(R Z7723 u108 108),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2048,Z5648,Z2048,Z2048⟩,⟨Z2684,Z6320,Z2684,Z2684⟩⟩,⟨⟨(R u76 Z486 76),Z3862,Z7216,(R u76 Z486 76)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z4890 u72 72),(R (R Z7847 u108 108) u122 122),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2167,(R Z5800 u102 102),Z2167,Z2167⟩,⟨(R u113 Z2952 113),Z6512,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z718,Z4186,(R Z7348 u108 108),Z718⟩,⟨Z1725,Z5179,Z1725,Z1725⟩,⟨Z2349,Z6034,Z2349,Z2349⟩,⟨(R Z3199 u54 54),Z6638,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z964,Z4584,Z7633,Z964⟩,⟨Z1894,Z5306,Z1894,Z1894⟩,⟨(R u49 Z2514 49),(R Z6166 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R Z6981 u122 122),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7003,(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z4636,Z7660,(R u68 Z1006 68)⟩,⟨Z1942,Z5469,Z1942,Z1942⟩,⟨(R u113 Z2540 113),Z6203,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3716,Z7130,(R Z268 u22 22)⟩,⟨(R u26 Z1293 26),(R Z4812 u72 72),(R Z7753 u122 122),(R u26 Z1293 26)⟩,⟨Z2095,(R Z5753 u102 102),Z2095,Z2095⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6430 u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u76 Z594 76),(R Z3984 u72 72),(R Z7243 u108 108),(R u76 Z594 76)⟩,⟨Z1483,Z5070,Z1483,Z1483⟩,⟨Z2230,Z5820,Z2230,Z2230⟩,⟨(R u127 Z3056 127),Z6547,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4334 u102 102),Z7425,(R u79 Z747 79)⟩,⟨Z1791,Z5237,Z1791,Z1791⟩,⟨Z2369,Z6076,Z2369,Z2369⟩,⟨(R u127 Z3248 127),(R Z6678 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R Z7028 u108 108),(R u1 Z45 1)⟩,⟨Z1075,Z4684,Z7682,Z1075⟩,⟨Z2010,Z5490,Z2010,Z2010⟩,⟨(R u49 Z2598 49),(R Z6230 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3758,(R Z7157 u122 122),(R u79 Z343 79)⟩,⟨(R u26 Z1309 26),(R Z4861 u72 72),(R Z7781 u122 122),(R u26 Z1309 26)⟩,⟨Z2128,Z5771,Z2128,Z2128⟩,⟨(R u63 Z2815 63),Z6462,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4030 u72 72),(R Z7264 u122 122),(R u79 Z657 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5134,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2263,Z5839,Z2263,Z2263⟩,⟨Z3096,Z6579,Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4368,Z7568,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1820,Z5275,Z1820,Z1820⟩,⟨(R Z2400 u102 102),Z6104,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3264,(R Z6900 u122 122),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3639,(R Z7063 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1171,(R Z4751 u72 72),Z7705,Z1171⟩,⟨Z2036,(R Z5608 u102 102),Z2036,Z2036⟩,⟨Z2667,(R Z6276 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z441 65),Z3799,Z7181,(R u65 Z441 65)⟩,⟨Z1382,(R Z4877 u72 72),(R Z7823 u108 108),Z1382⟩,⟨Z2146,Z5788,Z2146,Z2146⟩,⟨(R Z2880 u54 54),(R Z6492 u122 122),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z703,(R Z4156 u102 102),(R (R Z7286 u108 108) u122 122),Z703⟩,⟨Z1659,(R Z5162 u102 102),Z1659,Z1659⟩,⟨Z2329,Z5860,Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6614,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z917,Z4558,(R Z7600 u108 108),Z917⟩,⟨Z1856,Z5293,Z1856,Z1856⟩,⟨Z2478,Z6144,Z2478,Z2478⟩,⟨(R u127 Z3298 127),Z6962,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z194,Z3680,Z7109,Z194⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4779 u72 72),(R Z7729 u122 122),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2052,Z5668,Z2052,Z2052⟩,⟨Z2691,Z6340,Z2691,Z2691⟩⟩,⟨⟨(R u76 Z498 76),Z3868,Z7221,(R u76 Z498 76)⟩,⟨Z1429,(R Z4894 u72 72),Z1429,Z1429⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5804 u102 102),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u113 Z2958 113),Z6519,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z722,(R Z4218 u102 102),Z7355,Z722⟩,⟨Z1736,Z5188,Z1736,Z1736⟩,⟨Z2353,Z6050,Z2353,Z2353⟩,⟨(R Z3203 u54 54),Z6643,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z969,(R Z4592 u102 102),(R Z7638 u108 108),Z969⟩,⟨Z1912,Z5310,Z1912,Z1912⟩,⟨(R u49 Z2522 49),Z6172,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3451,Z6985,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38020 ok38020)
