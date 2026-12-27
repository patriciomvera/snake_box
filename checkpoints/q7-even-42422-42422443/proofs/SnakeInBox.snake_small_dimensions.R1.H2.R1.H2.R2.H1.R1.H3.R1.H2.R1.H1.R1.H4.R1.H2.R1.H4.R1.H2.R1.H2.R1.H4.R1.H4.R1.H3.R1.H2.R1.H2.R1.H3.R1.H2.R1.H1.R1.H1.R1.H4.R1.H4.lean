import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s21924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008919579315667022) (lf 57349) (lf 57349)) (node (lf 10920724719606218145800) (lf 1004384089891045384) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 64327672045651) (lf 990868890009862156) (lf 64327672045651) (lf 64327672045651)) (lf 17249050849)) (node (node (lf 1155085) (lf 9298140877041540218896) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 105014769303588) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718556701) (lf 8117540251321749930004) (lf 68725718556701) (lf 68725718556701)) (lf 3408193)) (node (node (lf 85771907383428) (lf 1134992876326158364) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980074653) (lf 882806688410271800) (lf 16980074653) (lf 16980074653)) (node (lf 7584194667) (lf 91264834207782) (lf 7584194667) (lf 7584194667)) (lf 3441021)) (node (node (lf 221199) (lf 8265069182209072152622) (lf 221199) (lf 221199)) (node (lf 14698537163) (lf 74770012209160) (lf 14698537163) (lf 14698537163)) (node (lf 1153056760913395896) (lf 1099008059235991600) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 105564055535656))) (node (node (node (lf 1597587) (lf 1135024766928781398) (lf 1597587) (lf 1597587)) (node (lf 7315267627) (lf 105012755988492) (lf 7315267627) (lf 7315267627)) (node (lf 48934106587207) (lf 1062930883167944724) (lf 48934106587207) (lf 48934106587207)) (lf 3260681)) (node (node (lf 5301985295) (lf 117653515862040) (lf 5301985295) (lf 5301985295)) (node (lf 7852204069) (lf 118760074313764) (lf 7852204069) (lf 7852204069)) (node (lf 794719) (lf 972870983906312228) (lf 794719) (lf 794719)) (lf 3293511)) (node (node (lf 48929945346057) (lf 8265105201110486532124) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 1099000917779185732) (lf 1581121) (lf 1581121)) (node (lf 13577380161132323242064) (lf 1062942977795948586) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 878304191582781456)) (node (node (lf 1564815) (lf 864793388674187322) (lf 1564815) (lf 1564815)) (node (lf 14832672909) (lf 6789167505832317108232) (lf 14832672909) (lf 14832672909)) (node (lf 14020102025499227619436) (lf 9002956971651933814852) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 837765199141748782))) (node (node (node (lf 1543577607) (lf 1134986279256260624) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 1098983321835044876) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106603545) (lf 945837291111579668) (lf 48934106603545) (lf 48934106603545)) (lf 3490077)) (node (node (lf 82208726765350394861289480) (lf 102260219002904) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135801968418983) (lf 1004403883382341674) (lf 135801968418983) (lf 135801968418983)) (node (lf 1153045214564942040) (lf 972875381952888868) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391835)) (node (node (lf 10537361555) (lf 1008908577555300392) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 122610042732624) (lf 1728707) (lf 1728707)) (node (lf 16309182643) (lf 972878680487821360) (lf 16309182643) (lf 16309182643)) (lf 95668450738200)) (node (node (lf 15100813469) (lf 963875880890449984) (lf 15100813469) (lf 15100813469)) (node (lf 113813078204559) (lf 9002839845076273135624) (lf 113813078204559) (lf 113813078204559)) (lf 1056891) (lf 1135002774548742190))) (node (node (node (lf 9740061023700435124228) (lf 783705507516235792) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416622097) (lf 1004411578487455764) (lf 35737416622097) (lf 35737416622097)) (node (lf 138003542139083) (lf 7453367392674450538516) (lf 138003542139083) (lf 138003542139083)) (lf 3359023)) (node (node (lf 12013707411) (lf 123151745450008) (lf 12013707411) (lf 12013707411)) (node (lf 3825541145) (lf 14965932080) (lf 3825541145) (lf 3825541145)) (node (lf 7852564517) (lf 129749620490276) (lf 7852564517) (lf 7852564517)) (lf 3375473)) (node (node (lf 10478164982626875768844) (lf 138546787287080) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14564253893) (lf 630578717038575624) (lf 14564253893) (lf 14564253893)) (node (lf 16577880247) (lf 1062960569982206000) (lf 16577880247) (lf 16577880247)) (lf 138551552344088)) (node (node (lf 819750800901554310) (lf 117655261069396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438002440724053245970) (lf 76971182948364) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2056415) (lf 927848738507571264)))) (node (node (node (node (lf 1138821) (lf 119859854393428) (lf 1138821) (lf 1138821)) (node (lf 7181033515) (lf 105012487651336) (lf 7181033515) (lf 7181033515)) (node (lf 64327135158293) (lf 1062926485121794060) (lf 64327135158293) (lf 64327135158293)) (lf 17248821441)) (node (node (lf 1946263557) (lf 85764591550488) (lf 1946263557) (lf 1946263557)) (node (lf 837769598262853778) (lf 105015306240036) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12839492374438441811996) (lf 9003074038853966594068) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3522881)) (node (node (lf 10470203524) (lf 864776895999770652) (lf 10470203524) (lf 10470203524)) (node (lf 138551351525532) (lf 1004421476508172344) (lf 138551351525532) (lf 138551351525532)) (node (lf 16980484331) (lf 828753596270444582) (lf 16980484331) (lf 16980484331)) (lf 3383707)) (node (node (lf 86441664369572614215221262) (lf 95665028497454) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698504331) (lf 74772159692808) (lf 14698504331) (lf 14698504331)) (node (lf 8255135803) (lf 1098976173398556722) (lf 8255135803) (lf 8255135803)) (lf 13086916648))) (node (node (node (lf 2483101701) (lf 123158389456992) (lf 2483101701) (lf 2483101701)) (node (lf 3288637453) (lf 122604942131212) (lf 3288637453) (lf 3288637453)) (node (lf 119311441748167) (lf 7969741118750436147220) (lf 119311441748167) (lf 119311441748167)) (lf 3490065)) (node (node (lf 13892722831) (lf 138546786926616) (lf 13892722831) (lf 13892722831)) (node (lf 1387172460663029780) (lf 129755190755364) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1843423) (lf 107756703318052) (lf 1843423) (lf 1843423)) (lf 3244363)) (node (node (lf 48932092846089) (lf 9298167905236374257692) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705503264) (lf 990900776048754758) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13577380161132323012656) (lf 8707691958588081111082) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 927848735286345744)) (node (node (lf 2214830105) (lf 1008908577555513402) (lf 2214830105) (lf 2214830105)) (node (lf 120959836651660) (lf 882780298319101960) (lf 120959836651660) (lf 120959836651660)) (node (lf 14020102025498824900700) (lf 9002984000946279481426) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 95663149137955))) (node (node (node (lf 9597689991) (lf 8264843985735028801552) (lf 9597689991) (lf 9597689991)) (node (lf 855780147877691534) (lf 1004393986301149204) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272279) (lf 1098959680723877908) (lf 15101272279) (lf 15101272279)) (lf 3490079)) (node (node (lf 88520417976457) (lf 981890277923356696) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925142) (lf 1004423674591936554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564909216) (lf 101160438923300) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3342685)) (node (node (lf 12550627475) (lf 963875879145439272) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259480481796) (lf 972892974609006674) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8389566565) (lf 107757508788272) (lf 8389566565) (lf 8389566565)) (lf 107215269134360)) (node (node (lf 303139) (lf 963883575726997582) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 945830694042075144) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1007735) (lf 100066497560630))) (node (node (node (lf 9731907719) (lf 864770300809052176) (lf 9731907719) (lf 9731907719)) (node (lf 3288670225) (lf 945837291984273428) (lf 3288670225) (lf 3288670225)) (node (lf 9224371956933029609626) (lf 8117450179329202356244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326259)) (node (node (lf 12013756563) (lf 1008923970718318616) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 134153237332016) (lf 1531963) (lf 1531963)) (node (lf 7315742795) (lf 1098993765584617508) (lf 7315742795) (lf 7315742795)) (lf 3482023)) (node (node (lf 10805813389) (lf 1135024762163740712) (lf 10805813389) (lf 10805813389)) (node (lf 1630345) (lf 8707493781512778776584) (lf 1630345) (lf 1630345)) (node (lf 16577896633) (lf 120952453726256) (lf 16577896633) (lf 16577896633)) (lf 878307490923020316)) (node (node (lf 26940786663461) (lf 1135026961187029076) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605092909203) (lf 1098955282677268492) (lf 133605092909203) (lf 133605092909203)) (lf 2023615) (lf 963877535526600768)))) (node (node (node (node (lf 1138823) (lf 10939662420) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 1004418174752014344) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327403610181) (lf 765693303332306964) (lf 64327403610181) (lf 64327403610181)) (lf 3227907)) (node (node (lf 9731940485) (lf 85767544340504) (lf 9731940485) (lf 9731940485)) (node (lf 8929061901273685835922) (lf 107764957872164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853149) (lf 882796790993436708) (lf 14832853149) (lf 14832853149)) (lf 3227973)) (node (node (lf 5838675991) (lf 8043708243428550230044) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 1004418178778546244) (lf 532543) (lf 532543)) (node (lf 7584210991) (lf 801734195516145706) (lf 7584210991) (lf 7584210991)) (lf 878287698908119056)) (node (node (lf 1564833) (lf 864791189650931766) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 747672308155727880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980598971) (lf 7748515317645549535288) (lf 16980598971) (lf 16980598971)) (lf 123156241842216))) (node (node (node (lf 2483200005) (lf 79167521751056) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279309082636) (lf 1004413776973873164) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 118211661586583) (lf 7969759133148945661972) (lf 118211661586583) (lf 118211661586583)) (lf 3408153)) (node (node (lf 13892706439) (lf 864791188308672536) (lf 13892706439) (lf 13892706439)) (node (lf 93694038668630720082395158) (lf 134155384815652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843297) (lf 115454224236580) (lf 1843297) (lf 1843297)) (lf 3211601)) (node (node (lf 84628054252196339615170568) (lf 95665028186152) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1153027620231119008) (lf 122609103142986) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852679219) (lf 891810587452260400) (lf 7852679219) (lf 7852679219)) (lf 1008895936393117712)) (node (node (lf 2214797329) (lf 8043708263219759530048) (lf 2214797329) (lf 2214797329)) (node (lf 129757137633420) (lf 1062924286098276360) (lf 129757137633420) (lf 129757137633420)) (lf 141304224719069) (lf 963865988708352046))) (node (node (node (lf 13355835527) (lf 864770297587630096) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 860285395295158292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 7231952420594004721684) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 87970662170764) (lf 113255335444504) (lf 87970662170764) (lf 87970662170764)) (node (lf 4362543159) (lf 105015708942384) (lf 4362543159) (lf 4362543159)) (node (lf 1925315) (lf 1062950674377408548) (lf 1925315) (lf 1925315)) (lf 3440993)) (node (node (lf 8043618171440365453450) (lf 113255335444520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 990910671653404760) (lf 1630279) (lf 1630279)) (node (lf 16913441010) (lf 1062957271447273520) (lf 16913441010) (lf 16913441010)) (lf 13086916632)) (node (node (lf 1400995) (lf 1135020364117213262) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 8707836055084459556872) (lf 53331750412305) (lf 53331750412305)) (lf 115457138689183988937637950) (lf 1008906383028650038))) (node (node (node (lf 5033517067) (lf 963849490866536464) (lf 5033517067) (lf 5033517067)) (node (lf 7583703057) (lf 1004421474092253204) (lf 7583703057) (lf 7583703057)) (node (lf 68725987057755) (lf 7748542319452104507412) (lf 68725987057755) (lf 68725987057755)) (lf 3473719)) (node (node (lf 15944596496403) (lf 1135026961187029016) (lf 15944596496403) (lf 15944596496403)) (node (lf 11585104751532957843482) (lf 1004413779524010034) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906726091) (lf 1062970465587003428) (lf 15906726091) (lf 15906726091)) (lf 3309941)) (node (node (lf 14832345237) (lf 123152819290152) (lf 14832345237) (lf 14832345237)) (node (lf 1777801) (lf 6789068426640514777096) (lf 1777801) (lf 1777801)) (node (lf 17248985305) (lf 990907372917112880) (lf 17248985305) (lf 17248985305)) (lf 1008913529384468508)) (node (node (lf 26940786663433) (lf 8265123247394833252438) (lf 26940786663433) (lf 26940786663433)) (node (lf 1089988771729391762) (lf 765688907835981836) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 9445859000902036996286) (lf 105564055928896)))) (node (node (node (node (lf 1204363) (lf 1008923975214694486) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 1004423672310235144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995510293) (lf 81369229459476) (lf 51132995510293) (lf 51132995510293)) (lf 3326211)) (node (node (lf 1171471) (lf 102258474024984) (lf 1171471) (lf 1171471)) (node (lf 3422855189) (lf 122609103093796) (lf 3422855189) (lf 3422855189)) (node (lf 139103322218653) (lf 1098969576328445988) (lf 139103322218653) (lf 139103322218653)) (lf 3162439)) (node (node (lf 12282159239) (lf 1008892084881096732) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 1004423676336767044) (lf 1581247) (lf 1581247)) (node (lf 16040714415) (lf 909820588183650346) (lf 16040714415) (lf 16040714415)) (lf 878297594512916496)) (node (node (lf 1826971) (lf 100063075008566) (lf 1826971) (lf 1826971)) (node (lf 15906611403) (lf 747672310303211528) (lf 15906611403) (lf 15906611403)) (node (lf 16846250171) (lf 9002956965054864048184) (lf 16846250171) (lf 16846250171)) (lf 138549404860456))) (node (node (node (lf 10000343173) (lf 79170474541072) (lf 10000343173) (lf 10000343173)) (node (lf 91276186993368266130636814) (lf 972882532268441612) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9076798002144061472918) (lf 828743699055116308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375389)) (node (node (lf 44531361898505) (lf 981884780365135896) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 1098983323579875366) (lf 101717107957927) (lf 101717107957927)) (node (lf 106389051217826615441096736) (lf 134148203610148) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3342675)) (node (node (lf 3959660571) (lf 963870381587218472) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 1004423676739420234) (lf 680003) (lf 680003)) (node (lf 16443662547) (lf 882806686598234160) (lf 16443662547) (lf 16443662547)) (lf 1135014318145765392)) (node (node (lf 6509830161) (lf 105560633147456) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 9002812823478508863496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980549869) (lf 1008901984982138926))) (node (node (node (lf 1122313) (lf 79172353720336) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 882810540257738772) (lf 7583703087) (lf 7583703087)) (node (lf 51133398212635) (lf 7969822183543728963604) (lf 51133398212635) (lf 51133398212635)) (lf 3375405)) (node (node (lf 5570207763) (lf 113257214492696) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 111063492804656) (lf 35737953558553) (lf 35737953558553)) (node (lf 1597603) (lf 1098986069003108388) (lf 1597603) (lf 1597603)) (lf 3539297)) (node (node (lf 85837127537679366701088780) (lf 117653516222504) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14430101703) (lf 1099000919121363032) (lf 14430101703) (lf 14430101703)) (node (lf 2023667) (lf 1062958370958917680) (lf 2023667) (lf 2023667)) (lf 123156241842200)) (node (node (lf 30239724216359) (lf 9298167932724164952142) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513262256791076880) (lf 747674506507878412) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2105567) (lf 1135014320695902262))) (node (node (node (lf 13624254603) (lf 1134986279256752144) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 1098983322371915796) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725718605853) (lf 1098959680724140052) (lf 68725718605853) (lf 68725718605853)) (lf 3473723)) (node (node (lf 5704458261) (lf 927827290380107804) (lf 5704458261) (lf 5704458261)) (node (lf 16845856939) (lf 1004423675128807474) (lf 16845856939) (lf 16845856939)) (node (lf 16846250187) (lf 801731996492890150) (lf 16846250187) (lf 16846250187)) (lf 3219847)) (node (node (lf 270359) (lf 837765193840148526) (lf 270359) (lf 270359)) (node (lf 12175328519692063694914) (lf 8707529810309797806088) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443449529) (lf 1062968266563715120) (lf 16443449529) (lf 16443449529)) (lf 100066497314856)) (node (node (lf 31338833158153) (lf 1008926170815397978) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933972369477) (lf 828739301008605196) (lf 48933972369477) (lf 48933972369477)) (lf 8657969249) (lf 113262784577614))))) (node (node (node (node (node (lf 90117) (lf 113260637323342) (lf 90117) (lf 90117)) (node (lf 10920724719606218129416) (lf 105012487553032) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 51132995624981) (lf 1062926485121531916) (lf 51132995624981) (lf 51132995624981)) (lf 17249050817)) (node (node (lf 1140957195) (lf 1008885488885170192) (lf 1140957195) (lf 1140957195)) (node (lf 133603213631667) (lf 122606955348004) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839492374438441861204) (lf 8707836061681529323540) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3440961)) (node (node (lf 10470203538) (lf 783712102706954268) (lf 10470203538) (lf 10470203538)) (node (lf 16980123805) (lf 909828286174543928) (lf 16980123805) (lf 16980123805)) (node (lf 7584194661) (lf 972868784883105830) (lf 7584194661) (lf 7584194661)) (lf 3473789)) (node (node (lf 778267) (lf 963865983540953134) (lf 778267) (lf 778267)) (node (lf 15772278987) (lf 801715503818375176) (lf 15772278987) (lf 15772278987)) (node (lf 2056315) (lf 7969822200036403380274) (lf 2056315) (lf 2056315)) (lf 107215269134376))) (node (node (node (lf 7158066364012550996100) (lf 1008926174237950042) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984269) (lf 122604942032908) (lf 2885984269) (lf 2885984269)) (node (lf 65426915254355) (lf 1098959680723779604) (lf 65426915254355) (lf 65426915254355)) (lf 3326217)) (node (node (lf 9731956875) (lf 119852807553048) (lf 9731956875) (lf 9731956875)) (node (lf 7852204053) (lf 122610042732580) (lf 7852204053) (lf 7852204053)) (node (lf 778331) (lf 1062942977795899428) (lf 778331) (lf 778331)) (lf 3342663)) (node (node (lf 31337759285257) (lf 8265123215508996046876) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806208975238511067168) (lf 122608834707526) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13577380161132323242032) (lf 1098971775351783466) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 864780748316999696)) (node (node (lf 1826959) (lf 927843783457488954) (lf 1826959) (lf 1826959)) (node (lf 15906414733) (lf 8707628889501600137224) (lf 15906414733) (lf 15906414733)) (node (lf 14020102025499227619420) (lf 8117540277710028996676) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 864786796906020910))) (node (node (node (lf 2617319431) (lf 702640709391581200) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 105013292859412) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348761) (lf 972858889278455828) (lf 53332287348761) (lf 53332287348761)) (lf 3522845)) (node (node (lf 82209907429036952849072140) (lf 927847081589604376) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135801968320663) (lf 882810541734133802) (lf 135801968320663) (lf 135801968320663)) (node (lf 1013431976714764448) (lf 990889780730806308) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3539291)) (node (node (lf 10537361547) (lf 102262098051112) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 122610311200848) (lf 1613893) (lf 1613893)) (node (lf 9224480056519836713138) (lf 990893079265738800) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107214061027352)) (node (node (lf 12953329809) (lf 8265123235300205346880) (lf 12953329809) (lf 12953329809)) (node (lf 131405532684431) (lf 882780299124572168) (lf 131405532684431) (lf 131405532684431)) (lf 1056887) (lf 1135014320159031342))) (node (node (node (lf 9740061028098481635332) (lf 819734302656217104) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446959) (lf 909808494965243924) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956933029675210) (lf 882786896194338836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408175)) (node (node (lf 14161191059) (lf 7516880920) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 122609640030256) (lf 35737953443865) (lf 35737953443865)) (node (lf 6778560549) (lf 134148203872292) (lf 6778560549) (lf 6778560549)) (lf 3408241)) (node (node (lf 10537361557) (lf 981902372551442472) (lf 10537361557) (lf 10537361557)) (node (lf 1630405) (lf 6272523563778688778248) (lf 1630405) (lf 1630405)) (node (lf 16577650871) (lf 1098989367538040880) (lf 16577650871) (lf 16577650871)) (lf 107212853018652)) (node (node (lf 100067236438178) (lf 1135024762163740756) (lf 100067236438178) (lf 100067236438178)) (node (lf 102158438020455122562727954) (lf 972854491231846412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2056383) (lf 105564055699520)))) (node (node (node (node (lf 1204357) (lf 123156241842260) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 860288693024784392) (lf 3959775243) (lf 3959775243)) (node (lf 51133264076869) (lf 8707836057283482812428) (lf 51133264076869) (lf 51133264076869)) (lf 3162371)) (node (node (lf 86321394720907) (lf 783712100156669976) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376620322978) (lf 122607492284452) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101305051) (lf 765703198936973348) (lf 15101305051) (lf 15101305051)) (lf 3547567)) (node (node (lf 1237015) (lf 8043645193033766928412) (lf 1237015) (lf 1237015)) (node (lf 138551351525532) (lf 1062972119954849848) (lf 138551351525532) (lf 138551351525532)) (node (lf 16913375466) (lf 8117396146029278461990) (lf 16913375466) (lf 16913375466)) (lf 3473791)) (node (node (lf 1319067) (lf 1135002771931168814) (lf 1319067) (lf 1319067)) (node (lf 15772246155) (lf 972852292208590856) (lf 15772246155) (lf 15772246155)) (node (lf 16980599027) (lf 8707836078174203740210) (lf 16980599027) (lf 16980599027)) (lf 117658683621416))) (node (node (node (lf 4630585349) (lf 1135030264486920288) (lf 4630585349) (lf 4630585349)) (node (lf 7315267621) (lf 860285394758287372) (lf 7315267621) (lf 7315267621)) (node (lf 119311441748119) (lf 8117315071340380995604) (lf 119311441748119) (lf 119311441748119)) (lf 3522833)) (node (node (lf 11745222795) (lf 95663149137944) (lf 11745222795) (lf 11745222795)) (node (lf 1387172460662915092) (lf 129757338239012) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1827035) (lf 108856349163556) (lf 1827035) (lf 1827035)) (lf 3359055)) (node (node (lf 84626873552489231146975240) (lf 819750793317302312) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 96718788228421268019740704) (lf 1004423676470984774) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13577380161132188794928) (lf 1062942977796210730) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 107212048072720)) (node (node (lf 2214830097) (lf 102262098264122) (lf 2214830097) (lf 2214830097)) (node (lf 129755929673868) (lf 74772159791112) (lf 129755929673868) (lf 129755929673868)) (node (lf 139105067245805) (lf 9003002018643323879512) (lf 139105067245805) (lf 139105067245805)) (lf 95668451049518))) (node (node (node (lf 10134560903) (lf 702640714223419408) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260774) (lf 860280997248581652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101272279) (lf 7231925398996240449556) (lf 15101272279) (lf 15101272279)) (lf 3522847)) (node (node (lf 720655664502898824) (lf 1008911876090232856) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 1098983323848310826) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 945857082320945188) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 14698111123) (lf 1008911876090232872) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 1004421478253002834) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389566549) (lf 945863679390810160) (lf 8389566549) (lf 8389566549)) (lf 113262784528408)) (node (node (lf 319523) (lf 981897974504915022) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 990866690986868744) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1007727) (lf 107214598209590))) (node (node (node (lf 9731907717) (lf 927820693713305616) (lf 9731907717) (lf 9731907717)) (node (lf 7583703081) (lf 1004418175557320724) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956382669815962) (lf 9002893894868871446548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424565)) (node (node (lf 14161240211) (lf 117655261069336) (lf 14161240211) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 134148203995184) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7181262891) (lf 990910671452045348) (lf 7181262891) (lf 7181262891)) (lf 3506545)) (node (node (lf 14832378013) (lf 1008926169741606952) (lf 14832378013) (lf 14832378013)) (node (lf 1777861) (lf 666607514057605128) (lf 1777861) (lf 1777861)) (node (lf 2023641) (lf 129749620490288) (lf 2023641) (lf 2023641)) (lf 927848736091652124)) (node (node (lf 31338833174565) (lf 123152819290196) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361344659) (lf 747674507178983436) (lf 133605361344659) (lf 133605361344659)) (lf 1958111) (lf 981891934036115520)))) (node (node (node (node (lf 1204359) (lf 13087146068) (lf 1204359) (lf 1204359)) (node (lf 837765199679471754) (lf 972852292678778888) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972254741) (lf 81367081975828) (lf 48933972254741) (lf 48933972254741)) (lf 3260675)) (node (node (lf 10537279629) (lf 1008892084880637976) (lf 10537279629) (lf 10537279629)) (node (lf 3825623077) (lf 122608700391460) (lf 3825623077) (lf 3825623077)) (node (lf 139103053766813) (lf 91264834125860) (lf 139103053766813) (lf 139103053766813)) (lf 3260741)) (node (node (lf 5838921751) (lf 8265069172313467502620) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 972885278027612228) (lf 516155) (lf 516155)) (node (lf 7449731119) (lf 828755793683021866) (lf 7449731119) (lf 7449731119)) (lf 89619861667856)) (node (node (lf 1826977) (lf 864791191529979958) (lf 1826977) (lf 1826977)) (node (lf 14832722117) (lf 6567788562548890320904) (lf 14832722117) (lf 14832722117)) (node (lf 16846315739) (lf 9002893914660080746552) (lf 16846315739) (lf 16846315739)) (lf 123158389325864))) (node (node (node (lf 4630683653) (lf 819734300642705424) (lf 4630683653) (lf 4630683653)) (node (lf 1351139265060618276) (lf 122604942393356) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 9076798002144061571270) (lf 8707628896098669903892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424537)) (node (node (lf 13892968591) (lf 927841584031383576) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855654) (lf 122606686961702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555800657) (lf 118753161773092) (lf 53332555800657) (lf 53332555800657)) (lf 3244369)) (node (node (lf 84628054252200188107210760) (lf 864791188308672552) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 1004418179181199434) (lf 565315) (lf 565315)) (node (lf 7718199347) (lf 97861903990832) (lf 7718199347) (lf 7718199347)) (lf 1008913528579162128)) (node (node (lf 4362346521) (lf 963875879145603136) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 1098953083654111240) (lf 1695823) (lf 1695823)) (lf 17249050869) (lf 963877534318641198))) (node (node (node (lf 11208417415) (lf 927820693310341136) (lf 11208417415) (lf 11208417415)) (node (lf 3288719401) (lf 1004400583371014164) (lf 3288719401) (lf 3288719401)) (node (lf 51133398278219) (lf 7305739396888977145876) (lf 51133398278219) (lf 51133398278219)) (lf 3375401)) (node (node (lf 87970662170760) (lf 963883575726948376) (lf 87970662170760) (lf 87970662170760)) (node (lf 3825655849) (lf 122607894986800) (lf 3825655849) (lf 3825655849)) (node (lf 1925283) (lf 945863679390810148) (lf 1925283) (lf 1925283)) (lf 3473761)) (node (node (lf 1286173) (lf 1008919572671741992) (lf 1286173) (lf 1286173)) (node (lf 12027664488512300269574) (lf 1062968272133914712) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986896951) (lf 1098986069003108400) (lf 7986896951) (lf 7986896951)) (lf 117658683621400)) (node (node (lf 1466531) (lf 8265105228598277226574) (lf 1466531) (lf 1466531)) (node (lf 62127843434513) (lf 666609713080860684) (lf 62127843434513) (lf 62127843434513)) (lf 2105595) (lf 1008913531129298998))) (node (node (node (lf 9597722763) (lf 981863889644453904) (lf 9597722763) (lf 9597722763)) (node (lf 35737416572945) (lf 990873288258060308) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332555816989) (lf 7969903248337021779988) (lf 53332555816989) (lf 53332555816989)) (lf 3359035)) (node (node (lf 5704425491) (lf 123152819290136) (lf 5704425491) (lf 5704425491)) (node (lf 12550824107) (lf 1004418177570586674) (lf 12550824107) (lf 12550824107)) (node (lf 15906726059) (lf 1098999263142838308) (lf 15906726059) (lf 15906726059)) (lf 3252619)) (node (node (lf 14832345229) (lf 1135030259721961512) (lf 14832345229) (lf 14832345229)) (node (lf 118760544960648) (lf 7231790284410349322248) (lf 118760544960648) (lf 118760544960648)) (node (lf 17248985273) (lf 1062964968028782640) (lf 17248985273) (lf 17248985273)) (lf 107212853608476)) (node (node (lf 31338833174537) (lf 9298140915524447191126) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970752647314) (lf 7969759128750899150860) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658067569) (lf 107215269527616)))) (node (node (node (node (lf 1335435) (lf 1008923977362178134) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 1098953083654496264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 945837291111481364) (lf 64327672045589) (lf 64327672045589)) (lf 3350935)) (node (node (lf 3154255887) (lf 105557411561496) (lf 3154255887) (lf 3154255887)) (node (lf 7852154917) (lf 14965932068) (lf 7852154917) (lf 7852154917)) (node (lf 16980353181) (lf 93461709930532) (lf 16980353181) (lf 16980353181)) (lf 3211591)) (node (node (lf 14429642887) (lf 85769423847452) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 1062957277017636932) (lf 1564859) (lf 1564859)) (node (lf 131407344681134) (lf 93463857463338) (lf 131407344681134) (lf 131407344681134)) (lf 819744752043212816)) (node (node (lf 1237135) (lf 8265105215404137693238) (lf 1237135) (lf 1237135)) (node (lf 14832722061) (lf 7969741112153366380552) (lf 14832722061) (lf 14832722061)) (node (lf 16846119099) (lf 8707836081472738623544) (lf 16846119099) (lf 16846119099)) (lf 138551552344104))) (node (node (node (lf 10000375941) (lf 981863889643962384) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169894) (lf 972854491702034444) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798001593970114710) (lf 882786895388868628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773)) (node (node (lf 44531361882121) (lf 1008906378532012056) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669491) (lf 105014769352746) (lf 135802102669491) (lf 135802102669491)) (node (lf 106390194929471084095537184) (lf 828760191729549348) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3408215)) (node (node (lf 6107144219) (lf 1008906378532012072) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 1062972121162809418) (lf 1614019) (lf 1614019)) (node (lf 16443662515) (lf 891813885987192880) (lf 16443662515) (lf 16443662515)) (lf 107212852920344)) (node (node (lf 6510092321) (lf 1135012667535818816) (lf 6510092321) (lf 6510092321)) (node (lf 100949364644900102929432590) (lf 828737103596027912) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980549853) (lf 1008913530592428078))) (node (node (node (lf 13745036271623) (lf 1134986279256391696) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737416622121) (lf 882786897200971796) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825608357357961242) (lf 8707691946493453205524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391789)) (node (node (lf 5570453523) (lf 1135020364117164056) (lf 5570453523) (lf 5570453523)) (node (lf 31339772715033) (lf 122609103093808) (lf 31339772715033) (lf 31339772715033)) (node (lf 133056612024482) (lf 972886377069330468) (lf 133056612024482) (lf 133056612024482)) (lf 3309923)) (node (node (lf 10478164982626875818004) (lf 119852807913512) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13893165191) (lf 1062972122370768988) (lf 13893165191) (lf 13893165191)) (node (lf 2023639) (lf 1098987168514752560) (lf 2023639) (lf 2023639)) (lf 123158389325848)) (node (node (lf 88859811084653856798556166) (lf 1135020364117442638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513271052884099088) (lf 765688905285795852) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2105535) (lf 878307492936286266))) (node (node (node (lf 11476787339) (lf 8043744265628499492880) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1099000914557960212) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 7969939277134040809492) (lf 68725987057749) (lf 68725987057749)) (lf 3506491)) (node (node (lf 5704491029) (lf 85767544438812) (lf 5704491029) (lf 5704491029)) (node (lf 9224227823600260169882) (lf 1062954527366152242) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846250155) (lf 828753594659766310) (lf 16846250155) (lf 16846250155)) (lf 3375485)) (node (node (lf 270351) (lf 864786791604420654) (lf 270351) (lf 270351)) (node (lf 12175256455500754599946) (lf 9002677715489687502856) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105561) (lf 1098997064119550000) (lf 2105561) (lf 2105561)) (lf 107214597963816)) (node (node (lf 31339370061833) (lf 9298167939321234718810) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327403610195) (lf 882782497342357516) (lf 64327403610195) (lf 64327403610195)) (lf 8657969217) (lf 963883583041880142))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135020368882270286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 122604673597448) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 1098955282677366796) (lf 64327135158341) (lf 64327135158341)) (lf 2105569)) (node (node (lf 1140957189) (lf 9298167898639304491024) (lf 1140957189) (lf 1140957189)) (node (lf 133602945163411) (lf 12818186276) (lf 133602945163411) (lf 133602945163411)) (node (lf 12839366271999406669852) (lf 9002983966861419020308) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3473729)) (node (node (lf 10000416900) (lf 819740899725983772) (lf 10000416900) (lf 10000416900)) (node (lf 12886425756) (lf 1004418177973239864) (lf 12886425756) (lf 12886425756)) (node (lf 8389533805) (lf 1062940778772693030) (lf 8389533805) (lf 8389533805)) (lf 3539325)) (node (node (lf 188431) (lf 981880382318870574) (lf 188431) (lf 188431)) (node (lf 13893197963) (lf 828737101985251336) (lf 13893197963) (lf 13893197963)) (node (lf 8389615707) (lf 8707691962986127622194) (lf 8389615707) (lf 8389615707)) (lf 113262784528424))) (node (node (node (lf 1089541) (lf 119859854573658) (lf 1089541) (lf 1089541)) (node (lf 7315218469) (lf 860278797688422412) (lf 7315218469) (lf 7315218469)) (node (lf 48934106587159) (lf 747678905225494548) (lf 48934106587159) (lf 48934106587159)) (lf 3375377)) (node (node (lf 9731956871) (lf 123151745089560) (lf 9731956871) (lf 9731956871)) (node (lf 7852040213) (lf 120959097602084) (lf 7852040213) (lf 7852040213)) (node (lf 778327) (lf 97859890708516) (lf 778327) (lf 778327)) (lf 3162443)) (node (node (lf 48929945329673) (lf 981870488190664732) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705568816) (lf 1004418178912763974) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13577312605488510795824) (lf 828755795293700138) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 878307490117713936)) (node (node (lf 8191210140627507527822) (lf 8265069188806141919290) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906611341) (lf 801715503818473480) (lf 15906611341) (lf 15906611341)) (node (lf 14020102025499227553884) (lf 9002983993249698086980) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 878307492130979886))) (node (node (node (lf 4764803079) (lf 702640712344371216) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 122605478903828) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287332377) (lf 990873288056373268) (lf 53332287332377) (lf 53332287332377)) (lf 3359007)) (node (node (lf 82209907429036952849072136) (lf 105558753935384) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7010591510958326464662) (lf 1004413778987139114) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9445746397716005191840) (lf 891813885987192868) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244381)) (node (node (lf 12550643867) (lf 927847081589604392) (lf 12550643867) (lf 12550643867)) (node (lf 1459221260487139394) (lf 129757338239056) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 2007157) (lf 1062950674377408560) (lf 2007157) (lf 2007157)) (lf 100066497314840)) (node (node (lf 15100813457) (lf 1008911877164236864) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998051014) (lf 7748515291257270468616) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1056879) (lf 878307492667850806))) (node (node (node (lf 9740061028098951421958) (lf 837748701165731856) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 62125695688721) (lf 1004413777510744084) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191345281055680184474) (lf 7748515297854340235284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440943)) (node (node (lf 12013723795) (lf 138546787287064) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 122610311200816) (lf 12953526455) (lf 12953526455)) (node (lf 6912794663) (lf 972892974139195428) (lf 6912794663) (lf 6912794663)) (lf 3441009)) (node (node (lf 10537361549) (lf 1008923970718318632) (lf 10537361549) (lf 10537361549)) (node (lf 1777863) (lf 630578717843881992) (lf 1777863) (lf 1777863)) (node (lf 2023669) (lf 115454224498736) (lf 2023669) (lf 2023669)) (lf 783715955829489692)) (node (node (lf 95668720124038) (lf 1008926169741606996) (lf 95668720124038) (lf 95668720124038)) (node (lf 133605361377491) (lf 990868890009763852) (lf 133605361377491) (lf 133605361377491)) (lf 2023663) (lf 107215269298240)))) (node (node (node (node (lf 1335429) (lf 123158389325908) (lf 1335429) (lf 1335429)) (node (lf 7181131819) (lf 1004403881100640264) (lf 7181131819) (lf 7181131819)) (node (lf 64327672078421) (lf 9003074034455920082956) (lf 64327672078421) (lf 64327672078421)) (lf 3187075)) (node (node (lf 9731940491) (lf 819740897712504856) (lf 9731940491) (lf 9731940491)) (node (lf 1089971177395601554) (lf 105015708942372) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709890977949) (lf 91262686642212) (lf 123709890977949) (lf 123709890977949)) (lf 3178821)) (node (node (lf 1677910023) (lf 8265006121918684200988) (lf 1677910023) (lf 1677910023)) (node (lf 16912957596) (lf 1099000916973879352) (lf 16912957596) (lf 16912957596)) (node (lf 1957999) (lf 8707691956389057855526) (lf 1957999) (lf 1957999)) (lf 89619861536784)) (node (node (lf 1319063) (lf 8265105211006091182126) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 1062924286098178056) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980599019) (lf 9002983983354093436978) (lf 16980599019) (lf 16980599019)) (lf 117660831105064))) (node (node (node (lf 1409392645) (lf 138551552344176) (lf 1409392645) (lf 1409392645)) (node (lf 7315267597) (lf 828739303625916428) (lf 7315267597) (lf 7315267597)) (node (lf 135804250415255) (lf 765693303735009300) (lf 135804250415255) (lf 135804250415255)) (lf 3326229)) (node (node (lf 13892706443) (lf 95665028186136) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 134153237332004) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 111055640854564) (lf 1827031) (lf 1827031)) (lf 3457359)) (node (node (lf 84628054144109948558278664) (lf 864786790262095912) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953526433) (lf 1098987168514957382) (lf 12953526433) (lf 12953526433)) (node (lf 1990771) (lf 8707836073776157229098) (lf 1990771) (lf 1990771)) (lf 963877532305375248)) (node (node (lf 4362346525) (lf 8265123232001670463546) (lf 4362346525) (lf 4362346525)) (node (lf 129757137682572) (lf 972852292208689160) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980599029) (lf 9003074076237361938520) (lf 16980599029) (lf 16980599029)) (lf 95663149309998))) (node (node (node (lf 11208302727) (lf 783705503087001616) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 1004396185324437524) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777879) (lf 801722102901522452) (lf 1777879) (lf 1777879)) (lf 3162407)) (node (node (lf 720655664502898824) (lf 105560632983576) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 1099000916034355242) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 972878680487821348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375457)) (node (node (lf 14698111115) (lf 105560632983592) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 1062972121699680338) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13724936101522781798484) (lf 972885277557686320) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 10939432984)) (node (node (lf 417827) (lf 1008919572671791182) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 1098953083654373384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1007711) (lf 963870386754863158))) (node (node (node (lf 79174032212100) (lf 7896134284241535614992) (lf 79174032212100) (lf 79174032212100)) (node (lf 4362477585) (lf 972882532805312532) (lf 4362477585) (lf 4362477585)) (node (lf 1810525) (lf 7748524305053594992660) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 14161436819) (lf 1135024762163740696) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751532957909034) (lf 1004403883919212594) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16040960235) (lf 1062968266563715108) (lf 16040960235) (lf 16040960235)) (lf 3539313)) (node (node (lf 10537312397) (lf 119854284357672) (lf 10537312397) (lf 10537312397)) (node (lf 14564237449) (lf 666607514862911496) (lf 14564237449) (lf 14564237449)) (node (lf 2023609) (lf 134148203872304) (lf 2023609) (lf 2023609)) (lf 107212853379100)) (node (node (lf 22542605918217) (lf 1135030259721961556) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970954113218) (lf 765688905688498188) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1958079) (lf 1008911880586788928)))) (node (node (node (node (lf 1335431) (lf 138551552344148) (lf 1335431) (lf 1335431)) (node (lf 1053944579064422562) (lf 1004421473286946824) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327403610133) (lf 828743699055018004) (lf 64327403610133) (lf 64327403610133)) (lf 3285391)) (node (node (lf 10537246853) (lf 85769423388696) (lf 10537246853) (lf 10537246853)) (node (lf 3825623061) (lf 122608834625572) (lf 3825623061) (lf 3825623061)) (node (lf 16980386013) (lf 972868784883023908) (lf 16980386013) (lf 16980386013)) (lf 3293509)) (node (node (lf 12282159251) (lf 963856087936303132) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 1004421477313478724) (lf 516151) (lf 516151)) (node (lf 16040943823) (lf 882798990016774186) (lf 16040943823) (lf 16040943823)) (lf 107212047712272)) (node (node (lf 1269911) (lf 8265069186607118663734) (lf 1269911) (lf 1269911)) (node (lf 15906463941) (lf 6789149491433807593480) (lf 15906463941) (lf 15906463941)) (node (lf 16846315707) (lf 1062950674377605176) (lf 16846315707) (lf 16846315707)) (lf 10939662376))) (node (node (node (lf 4630814725) (lf 864770297587499024) (lf 4630814725) (lf 4630814725)) (node (lf 1351139265060569100) (lf 945832893937762316) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 8191327264458147414166) (lf 9002776801278559600660) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473689)) (node (node (lf 7600842263877932630150) (lf 100061195714584) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 860285396503117862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 70925010313297) (lf 120952453464100) (lf 70925010313297) (lf 70925010313297)) (lf 3227987)) (node (node (lf 84628054252200188107194376) (lf 927841584031383592) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 581699) (lf 972888576562495562) (lf 581699) (lf 581699)) (node (lf 16577896691) (lf 1062947375842476080) (lf 16577896691) (lf 16577896691)) (lf 89619862257680)) (node (node (lf 6509830169) (lf 981890277923520576) (lf 6509830169) (lf 6509830169)) (node (lf 44535523139655) (lf 801715505831755784) (lf 44535523139655) (lf 44535523139655)) (lf 17249050861) (lf 981880387217866798))) (node (node (node (lf 13356032135) (lf 79170474672144) (lf 13356032135) (lf 13356032135)) (node (lf 4362477615) (lf 828743701672427540) (lf 4362477615) (lf 4362477615)) (node (lf 51133398278171) (lf 7453313349478921994260) (lf 51133398278171) (lf 51133398278171)) (lf 3424553)) (node (node (lf 87970662154376) (lf 981897974504865816) (lf 87970662154376) (lf 87970662154376)) (node (lf 3825655833) (lf 107764957872176) (lf 3825655833) (lf 3825655833)) (node (lf 1990851) (lf 972885277557686308) (lf 1990851) (lf 1990851)) (lf 3490145)) (node (node (lf 51129237020685) (lf 113257214492712) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 1062972122102333528) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986798647) (lf 108857020432432) (lf 7986798647) (lf 7986798647)) (lf 117660831105048)) (node (node (lf 335909) (lf 8265123242996786741326) (lf 335909) (lf 335909)) (node (lf 62128917192721) (lf 666609713886167052) (lf 62128917192721) (lf 62128917192721)) (lf 2105591) (lf 100066497790006))) (node (node (node (lf 10403029131) (lf 1008885487811330064) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446953) (lf 1062954525352886292) (lf 62126769446953) (lf 62126769446953)) (node (lf 68725718605909) (lf 9002920916466635718676) (lf 68725718605909) (lf 68725718605909)) (lf 3391803)) (node (node (lf 1946361877) (lf 1135030259721961496) (lf 1946361877) (lf 1946361877)) (node (lf 12550824091) (lf 972882534818578482) (lf 12550824091) (lf 12550824091)) (node (lf 16040943819) (lf 1099008059235991588) (lf 16040943819) (lf 16040943819)) (lf 3449251)) (node (node (lf 8117288054694580748428) (lf 138546787516456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 7748299118475156291592) (lf 1663051) (lf 1663051)) (node (lf 2007257) (lf 1098993765584617520) (lf 2007257) (lf 2007257)) (lf 95668450738216)) (node (node (lf 31339370061861) (lf 1008923971792142422) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056095482002) (lf 8707628891700623392780) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8658067553) (lf 1135014321366990912)))) (node (node (node (node (lf 1597579) (lf 117658683834454) (lf 1597579) (lf 1597579)) (node (lf 3288686629) (lf 1099000913752653832) (lf 3288686629) (lf 3288686629)) (node (lf 64327135043605) (lf 972858889278357524) (lf 64327135043605) (lf 64327135043605)) (lf 3178761)) (node (node (lf 5301739535) (lf 113254932480024) (lf 5301739535) (lf 5301739535)) (node (lf 7852154901) (lf 115461539381284) (lf 7852154901) (lf 7852154901)) (node (lf 1135030266232520860) (lf 828755793682972708) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3227975)) (node (node (lf 14429905047) (lf 1134992876326518812) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 1098986074036666436) (lf 1564855) (lf 1564855)) (node (lf 62129856946257) (lf 972870983906361386) (lf 62129856946257) (lf 62129856946257)) (lf 878301992559493136)) (node (node (lf 1564823) (lf 963870383332311094) (lf 1564823) (lf 1564823)) (node (lf 15906463885) (lf 8707610875103090622472) (lf 15906463885) (lf 15906463885)) (node (lf 2072701) (lf 8707854095871248138296) (lf 2072701) (lf 2072701)) (lf 819750800632234030))) (node (node (node (lf 13221666949) (lf 1008885487810838544) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 1004421473555382284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1777753) (lf 891794094777827348) (lf 1777753) (lf 1777753)) (lf 3440925)) (node (node (lf 44533509398541) (lf 100063074762776) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107859607) (lf 122606955397162) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095471648) (lf 882803388063301668) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3277145)) (node (node (lf 3959644179) (lf 100063074762792) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 1099000918181838922) (lf 1630403) (lf 1630403)) (node (lf 16577880243) (lf 909828284765110320) (lf 16577880243) (lf 16577880243)) (lf 10939072536)) (node (node (lf 10805813393) (lf 8043744292016778559552) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644899552838074382) (lf 7969822176946659196936) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16980484317) (lf 95668451278894))) (node (node (node (lf 22541666230281) (lf 7084333429808762830864) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189333009) (lf 1004410478975811604) (lf 26941189333009) (lf 26941189333009)) (node (lf 104576584825608357357895706) (lf 9002839851673342902292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440941)) (node (node (lf 10134659219) (lf 117653516222488) (lf 10134659219) (lf 10134659219)) (node (lf 4362543145) (lf 12818448432) (lf 4362543145) (lf 4362543145)) (node (lf 7315693637) (lf 972888576092618788) (lf 7315693637) (lf 7315693637)) (lf 3260781)) (node (node (lf 10478164982626875817996) (lf 123151745450024) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14430036103) (lf 1099000919389798492) (lf 14430036103) (lf 14430036103)) (node (lf 2023607) (lf 111056043720752) (lf 2023607) (lf 2023607)) (lf 10939662360)) (node (node (lf 88859811120682653817520134) (lf 981902372551442516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 76969035464716) (lf 1728595) (lf 1728595)) (lf 2056439) (lf 107214866645050))) (node (node (node (lf 11476885643) (lf 8265105194513416765456) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 105014500835364) (lf 3959873587) (lf 3959873587)) (node (lf 53332555767837) (lf 8117513229723985657876) (lf 53332555767837) (lf 53332555767837)) (lf 3350935)) (node (node (lf 83418980732527781374738436) (lf 1008892084880736284) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953542813) (lf 1098983324385181746) (lf 12953542813) (lf 12953542813)) (node (lf 15772246187) (lf 882796790993518630) (lf 15772246187) (lf 15772246187)) (lf 3391869)) (node (node (lf 778273) (lf 864786793483468846) (lf 778273) (lf 778273)) (node (lf 12175328513094792527882) (lf 747672307484622856) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105529) (lf 1062970465587003440) (lf 2105529) (lf 2105529)) (lf 102265520603176)) (node (node (lf 89462576903014139050622984) (lf 1135030259722092640) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 48933972369429) (lf 76971183046668) (lf 48933972369429) (lf 48933972369429)) (lf 8657838145) (lf 981897981551394894))))) (node (node (node (node (node (lf 1106053) (lf 117660831105108) (lf 1106053) (lf 1106053)) (node (lf 3959808043) (lf 1004393985495842824) (lf 3959808043) (lf 3959808043)) (node (lf 46734814781461) (lf 8707691942095406694412) (lf 46734814781461) (lf 46734814781461)) (lf 2105537)) (node (node (lf 1946296333) (lf 1134986279256981520) (lf 1946296333) (lf 1946296333)) (node (lf 133603213598867) (lf 14965669924) (lf 133603213598867) (lf 133603213598867)) (node (lf 12839492372788973043740) (lf 9003001981259928535060) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3506497)) (node (node (lf 85771907383428) (lf 837755298235498524) (lf 85771907383428) (lf 85771907383428)) (node (lf 16913006778) (lf 972882535221231672) (lf 16913006778) (lf 16913006778)) (node (lf 13429788193594314408036) (lf 1098969576328527910) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359103)) (node (node (lf 516119) (lf 1008901980485746734) (lf 516119) (lf 516119)) (node (lf 15772377291) (lf 882780298319003656) (lf 15772377291) (lf 15772377291)) (node (lf 8389615675) (lf 9002893911361545863218) (lf 8389615675) (lf 8389615675)) (lf 10939433000))) (node (node (node (lf 1409359877) (lf 123156241973344) (lf 1409359877) (lf 1409359877)) (node (lf 7315218445) (lf 105012756086796) (lf 7315218445) (lf 7315218445)) (node (lf 103367511432038939215151126) (lf 7231871355800711905300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3457297)) (node (node (lf 11745239183) (lf 7516520472) (lf 11745239183) (lf 11745239183)) (node (lf 1387172460663029796) (lf 122610311200804) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 778319) (lf 101158828245028) (lf 778319) (lf 778319)) (lf 3195211)) (node (node (lf 48932092846101) (lf 9298140883638609985564) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705568800) (lf 972886377539240006) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 111225898279995991998988336) (lf 7969822195638356869162) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 927831143100301328)) (node (node (lf 1318945) (lf 981886979388637242) (lf 1318945) (lf 1318945)) (node (lf 129757137682628) (lf 828737101985349640) (lf 129757137682628) (lf 129757137682628)) (node (lf 14020088513050675347548) (lf 9003002007648207601732) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 927837191689322542))) (node (node (node (lf 4765048839) (lf 8043483056850111528976) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 860278798225293332) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549287205854937112) (lf 1062930883168043028) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3408159)) (node (node (lf 79724190736521) (lf 963875879145439256) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 972882534281707562) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 909828284765110308) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277149)) (node (node (lf 14698127515) (lf 105558753935400) (lf 14698127515) (lf 14698127515)) (node (lf 1459212463387459588) (lf 134155384815696) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 68727329300565) (lf 1098979471933243440) (lf 68727329300565) (lf 68727329300565)) (lf 105564055535640)) (node (node (lf 15101075617) (lf 1135012667536048192) (lf 15101075617) (lf 15101075617)) (node (lf 999912930287337614) (lf 9002893888271801679880) (lf 999912930287337614) (lf 999912930287337614)) (lf 1056863) (lf 927848737836482614))) (node (node (node (lf 9740061028098951421956) (lf 864770298930003984) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4362477609) (lf 122605479264276) (lf 4362477609) (lf 4362477609)) (node (lf 9224371956933029675162) (lf 7969876226739257507860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457327)) (node (node (lf 14161207443) (lf 981902372551442456) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 129755190755376) (lf 12886417590) (lf 12886417590)) (node (lf 1925227) (lf 990907372917112868) (lf 1925227) (lf 1925227)) (lf 3457393)) (node (node (lf 10805813397) (lf 117655261069352) (lf 10805813397) (lf 10805813397)) (node (lf 14564253833) (lf 8117197971152999383048) (lf 14564253833) (lf 14564253833)) (node (lf 16577896665) (lf 118753162035248) (lf 16577896665) (lf 16577896665)) (lf 878301993364799516)) (node (node (lf 100066766635142) (lf 119854284357716) (lf 100066766635142) (lf 100066766635142)) (node (lf 120410953375891) (lf 1062926485121433612) (lf 120410953375891) (lf 120410953375891)) (lf 2023647) (lf 963875884313002048)))) (node (node (node (node (lf 1597573) (lf 7516880931) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 945830694914506760) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076821) (lf 747678904554389524) (lf 51133264076821) (lf 51133264076821)) (lf 3219847)) (node (node (lf 86321394720901) (lf 864776894657298456) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376418857106) (lf 122607894986788) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16980353243) (lf 828753594659684388) (lf 16980353243) (lf 16980353243)) (lf 3195205)) (node (node (lf 3691192343) (lf 927827290783072284) (lf 3691192343) (lf 3691192343)) (node (lf 16913006748) (lf 945863680263340100) (lf 16913006748) (lf 16913006748)) (node (lf 7584211023) (lf 7969876236634862157862) (lf 7584211023) (lf 7584211023)) (lf 107212047581200)) (node (node (lf 1319055) (lf 8265123225404600696878) (lf 1319055) (lf 1319055)) (node (lf 129207314768011) (lf 1098953083654012936) (lf 129207314768011) (lf 129207314768011)) (node (lf 16980599003) (lf 9003074055346641010738) (lf 16980599003) (lf 16980599003)) (lf 119859854393384))) (node (node (node (lf 4630618117) (lf 702640708586242064) (lf 4630618117) (lf 4630618117)) (node (lf 7315169293) (lf 1004403881369075724) (lf 7315169293) (lf 7315169293)) (node (lf 135804116164807) (lf 6789167512429386874900) (lf 135804116164807) (lf 135804116164807)) (lf 3375385)) (node (node (lf 11745222791) (lf 1135002771930857496) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 134148203995172) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 5369102372) (lf 1827023) (lf 1827023)) (lf 3490127)) (node (node (lf 84628054252200188107210772) (lf 95663149137960) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17248559289) (lf 1099000917913403462) (lf 17248559289) (lf 17248559289)) (node (lf 7852679251) (lf 828760191729549360) (lf 7852679251) (lf 7852679251)) (lf 981891930814890000)) (node (node (lf 6509830173) (lf 927847081992372288) (lf 6509830173) (lf 6509830173)) (node (lf 1062970471896088716) (lf 990866690986606600) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16980599021) (lf 107214061338670))) (node (node (node (lf 11208351879) (lf 819734300642836496) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 105013292957716) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843417) (lf 7969795161945964691476) (lf 1843417) (lf 1843417)) (lf 3309863)) (node (node (lf 79724123619464) (lf 1135012667535654936) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515577) (lf 105015306240048) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 990893079265738788) (lf 1990891) (lf 1990891)) (lf 3408225)) (node (node (lf 14698373275) (lf 1135012667535654952) (lf 14698373275) (lf 14698373275)) (node (lf 1613957) (lf 1099000918718709842) (lf 1613957) (lf 1613957)) (node (lf 16980549875) (lf 990899676335603760) (lf 16980549875) (lf 16980549875)) (lf 5637693464)) (node (node (lf 1368227) (lf 113257214541902) (lf 1368227) (lf 1368227)) (node (lf 62128917192783) (lf 9002956938666584981512) (lf 62128917192783) (lf 62128917192783)) (lf 974959) (lf 963877534855512118))) (node (node (node (lf 5033271307) (lf 9298086833846011674640) (lf 5033271307) (lf 5033271307)) (node (lf 7583834161) (lf 972858889748545556) (lf 7583834161) (lf 7583834161)) (node (lf 53332555817045) (lf 9002902902068126203924) (lf 53332555817045) (lf 53332555817045)) (lf 3424567)) (node (node (lf 1220629) (lf 1008926169741606936) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 882810542271004722) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846266603) (lf 1098997064119549988) (lf 16846266603) (lf 16846266603)) (lf 3277173)) (node (node (lf 121506572181645) (lf 1135026961187029032) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613961) (lf 6567707497755597504520) (lf 1613961) (lf 1613961)) (node (lf 2105589) (lf 972892974139195440) (lf 2105589) (lf 2105589)) (lf 963877533110681628)) (node (node (lf 31339370061863) (lf 138546787516500) (lf 31339370061863) (lf 31339370061863)) (node (lf 981902380672499858) (lf 6789167508031340363788) (lf 981902380672499858) (lf 981902380672499858)) (lf 1827007) (lf 1008913531800387648)))) (node (node (node (node (lf 1597575) (lf 981902379597906006) (lf 1597575) (lf 1597575)) (node (lf 1053937981793255562) (lf 990866691188293640) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045637) (lf 882786895388770324) (lf 64327672045637) (lf 64327672045637)) (lf 3293443)) (node (node (lf 702640716170477700) (lf 100059182333976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852204083) (lf 111063492804644) (lf 7852204083) (lf 7852204083)) (node (lf 15101304989) (lf 1062940778772611108) (lf 15101304989) (lf 15101304989)) (lf 3342661)) (node (node (lf 14429642899) (lf 981870486714220572) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 990899676537126980) (lf 516143) (lf 516143)) (node (lf 16040943791) (lf 891806189405732906) (lf 16040943791) (lf 16040943791)) (lf 783715955024183312)) (node (node (lf 1269903) (lf 1008906378532257846) (lf 1269903) (lf 1269903)) (node (lf 13624713357) (lf 7231871349203642138632) (lf 13624713357) (lf 13624713357)) (node (lf 16846250203) (lf 7969939296925250109496) (lf 16846250203) (lf 16846250203)) (lf 13087146024))) (node (node (node (lf 9463472261) (lf 927820693310210064) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1004418175020449804) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 801722100888240148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490073)) (node (node (lf 1187857) (lf 963870381587218456) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1062954526560845862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471084095537232) (lf 129749620228132) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3277139)) (node (node (lf 1269787) (lf 100061195714600) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 990902975072010314) (lf 614467) (lf 614467)) (node (lf 16846332147) (lf 1098976173398310960) (lf 16846332147) (lf 16846332147)) (lf 107212048302096)) (node (node (lf 4362346513) (lf 1008911876090396736) (lf 4362346513) (lf 4362346513)) (node (lf 100948774286038799349235726) (lf 8707664918298619166728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104664527069) (lf 981891932828155950))) (node (node (node (lf 7305658333200028598407) (lf 1008885487810969616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719377) (lf 1004403881905946644) (lf 3288719377) (lf 3288719377)) (node (lf 67626206978123) (lf 7748461254658811691028) (lf 67626206978123) (lf 67626206978123)) (lf 3457321)) (node (node (lf 1204243) (lf 1008919572671741976) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 108864469516336) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990819) (lf 990899676335603748) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 10477894764999764770828) (lf 1135020364117164072) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027736550504384708614) (lf 1098997069152944216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986667575) (lf 972886377069330480) (lf 7986667575) (lf 7986667575)) (lf 119859854393368)) (node (node (lf 1368103) (lf 9298140911126400680014) (lf 1368103) (lf 1368103)) (node (lf 1513271053890756686) (lf 8707529812508821061644) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2105583) (lf 107214598438966))) (node (node (node (lf 11476770955) (lf 79172354080784) (lf 11476770955) (lf 11476770955)) (node (lf 62125695639569) (lf 1062972117538930708) (lf 62125695639569) (lf 62125695639569)) (node (lf 51133398294557) (lf 945837291111841812) (lf 51133398294557) (lf 51133398294557)) (lf 3440955)) (node (node (lf 46731190542357) (lf 138546787516440) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550758555) (lf 1004421476105519154) (lf 12550758555) (lf 12550758555)) (node (lf 16040943787) (lf 765703199339659302) (lf 16040943787) (lf 16040943787)) (lf 3187075)) (node (node (lf 270363) (lf 819750795330633774) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 7969660047360073564168) (lf 50033081278475) (lf 50033081278475)) (node (lf 2007225) (lf 990910671452045360) (lf 2007225) (lf 2007225)) (lf 107214061027368)) (node (node (lf 26940786647049) (lf 9298167937122211463254) (lf 26940786647049) (lf 26940786647049)) (node (lf 51133264076883) (lf 801717702841729036) (lf 51133264076883) (lf 51133264076883)) (lf 8658067521) (lf 113260637093966)))) (node (node (node (node (lf 1335443) (lf 117660831318102) (lf 1335443) (lf 1335443)) (node (lf 3288686605) (lf 860268902083624972) (lf 3288686605) (lf 3288686605)) (node (lf 1761367) (lf 990873288056274964) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 3154239495) (lf 5637472280) (lf 3154239495) (lf 3154239495)) (node (lf 3825508373) (lf 122609640030244) (lf 3825508373) (lf 3825508373)) (node (lf 1826911) (lf 93463857414180) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 963870385950048390) (lf 8043744272225569259548) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564847) (lf 1098986069003329604) (lf 1564847) (lf 1564847)) (node (lf 62129722499121) (lf 990885382684278826) (lf 62129722499121) (lf 62129722499121)) (lf 837759150552727568)) (node (node (lf 1826967) (lf 8265123229802647207990) (lf 1826967) (lf 1826967)) (node (lf 15906611397) (lf 765686706665242632) (lf 15906611397) (lf 15906611397)) (node (lf 68727329366109) (lf 7969939303522319876164) (lf 68727329366109) (lf 68727329366109)) (lf 878301994572759086))) (node (node (node (lf 1105927) (lf 79172353589264) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 1004423672578670604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332287348821) (lf 81369229557780) (lf 53332287348821) (lf 53332287348821)) (lf 3473693)) (node (node (lf 44533509398537) (lf 1135007169977434136) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 860285396771553322) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471083827036192) (lf 97861903990820) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3359067)) (node (node (lf 6107389979) (lf 1135007169977434152) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 122609640030288) (lf 1663171) (lf 1663171)) (node (lf 16846315699) (lf 101160438923312) (lf 16846315699) (lf 16846315699)) (lf 13086556184)) (node (node (lf 12953329821) (lf 8265105220901695832128) (lf 12953329821) (lf 12953329821)) (node (lf 131405532717255) (lf 8707691939896383438856) (lf 131405532717255) (lf 131405532717255)) (lf 9445872513900345131228) (lf 107214061568046))) (node (node (node (lf 9739988966106397196292) (lf 783705505637187600) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62125695688745) (lf 891794096455729172) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510733439179) (lf 7305793440084505690132) (lf 121510733439179) (lf 121510733439179)) (lf 3457325)) (node (node (lf 10403094675) (lf 119852807913496) (lf 10403094675) (lf 10403094675)) (node (lf 4362543129) (lf 6375997488) (lf 4362543129) (lf 4362543129)) (node (lf 7852564549) (lf 118753162035236) (lf 7852564549) (lf 7852564549)) (lf 3285391)) (node (node (lf 10478164980977407000588) (lf 7516880936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 963883583311200390) (lf 1099008066416705644) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577880279) (lf 972888576092618800) (lf 16577880279) (lf 16577880279)) (lf 13087146008)) (node (node (lf 100617059360903) (lf 1008923970718318676) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618231379) (lf 828739301008506892) (lf 50033618231379) (lf 50033618231379)) (lf 2056431) (lf 102265521045562))) (node (node (node (lf 13624500363) (lf 963849492611383312) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 122606686879780) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 68725987057693) (lf 9002956945263654748180) (lf 68725987057693) (lf 68725987057693)) (lf 3375425)) (node (node (lf 85771907383428) (lf 85769423487004) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980123835) (lf 1099000916571226162) (lf 16980123835) (lf 16980123835)) (node (lf 1941613) (lf 891803990382477350) (lf 1941613) (lf 1941613)) (lf 3416479)) (node (node (lf 221207) (lf 927837186387722286) (lf 221207) (lf 221207)) (node (lf 12175328519691862294538) (lf 765686706262540296) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1777849) (lf 1098999263142838320) (lf 1777849) (lf 1777849)) (lf 107214866432040)) (node (node (lf 10920724719606218145828) (lf 105013293342740) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 51132995625029) (lf 972854491231944716) (lf 51132995625029) (lf 51132995625029)) (lf 2105597) (lf 1008919577168183374))))))
set_option maxRecDepth 524288 in
private def p21924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a636b86288c6f1b5c31b40058cfa0012311c67d0c4519a633e86688c2f1b2c30b46df8dd21b9a356c6e90d59199e37486668cbf1ba432f46578dd2195a335c6f50cd51b6e37f86fc8d831bfc36046758dfe19d232dc6ff0cb5192638486488c331c2430c46bf8e121afa339c7090ce519b6384866c8d8f1b7c37746c58dbe1b1a35ec6df0d791ace37986c48d631bcc35946a98de61aa2325c6f90d61182e37b860a8ba31c2c2e846498e0e1742266c6db0999062632481888c8b192c0c446198c8a0622002c6190009185e30b80048c27184c00246118c220012305c60b00090bae18982ea85df0c4c17742f186260bc222dc4a308b5109e2528426876f129c1db43bd894e0ef21ddc4a707750dee19b837a86ff0cdc1bf4379866e0de21f1c33907c512ee25084ba896f128425b44b9894212e26cfc1bb1b3d0cc60e383309beb073c6fa4e3f868238fa70dc1b91c3537b62fe8dec9c83070c7104e138a82384a6f4c3131bd1378e19a8de29b7b124c6de424b863e092a128c31f04a10f3625783cc84270744109421783a2085a10ac1d10429118e255846287230cfc1c843c7895e0f1a1e2c4af07890f2e25783ca858f0c7416342cb863a0b2a166c31d05990fb61a083ec85f70c6c17d41e7839e079a10cc1d104310a260e98288851b074c14643f586820fd21f7c34107dd07860e781e0887712b421d4439895a10e221bc4ad086d0b1618e82c485930c74164429183a60a42145c1d305150a3e0e9828e8437074410d43f386820fca219c4ad086510d62568434898b12a4262446b895611aa233c4ab08cd1196255846488d312ac23444c38952130a260c4a90981131e25484c69be70cf46f94ce78682339a71ac1d11c69136626c8e409bab12b46ea4de783a6379a6ebc31d1bad0af60e782bc9cb3024c7104e57825e395636886338dea18ca378c249015e029c03646478c8e062232ac6f50ca919be37a866e8d2b1a5437846539c12194a729c5f1048e0692728c0af0156008a1a5c3330695393e00b81e49b3f12842fe84ba9a1f09a41358868985330a41fd841508223192614cc29081210146334c2998f610746cf43f186820fc2613cc271a1e10746144c27882a10446134e4d88fa335a725c1af1c871b640ad86438d16190a66bc1bb1c85334e09f858907be116a60dcc1b19a6305c2018cd6897f128425f4e49894206bc23e84ba9b4331ac6d283fd1b41391e2ea85dd0b7d0fc62a083f09c8b354c62484071ae90fc607683f09c8712842fe84bb1be23482720c01703cd38fe07183f29c7b003c00b806c9c77004c0364e399c720ffc1fb8cd49c7333942058cd29c6f2a9c54f83f7154537d602681e699cf12ac25683ec983f0d0407183f09837339c60d83ff183d339e20c840719cd1a6e1a083f083c7073c0f1466181360c5428885f907aa37d4294869b0cc138d627e807f0431093e18f824e9c67092c718c51709b538be2108446868f0ccc1a343318c120cc2693cc39174e04946a04ba1974230bc0928d269c5b0c6c29b853b05f538ae017834d89ba0d3234ac6cb0d2918b634b867d0c5938a607d815a9c4f18242634e258a220c5c132809b0479388e37e86ff0dc5388605380d0865317d418881bb0651387e28885050a4d38762fb83269c3712842fc83d5097938662c585ff0be10d7e19e84af095a0d7a70bc1c51c01132630484c881ab15b42be85f0819f03540c780ce899312a40e384c89c2b02a40664c9183ee07c46484cfd995207b467e4e1381da0fd215ac3150569187e30f868e9bdb0c446f64e1180560d22707c2b91b75383621f844311c9382e0118dbf050a0b22704c7090cc1381e0928e05982607b461246ab8d9e18ee37f863a8b1b1a6c355458b8b1a162c26d4e038386380605380d29bff32bc68081ed175537f627a851a83cb073c0f24dbb839e36ea6fdc3190c0e0b941984df986320cc2028c33d0386034c02880a906bd37de288825f0a5137d628881d9047d0f2625780b3079137ce02a835e9be31a1c36ac6d70da937be18a82d71bdb06ec1954deb862a0764288823f030a0ada6f4c589027e0bba6f3c54101da0a326f2c0a70386032a6f1c4e5008e0d5a30fc6f90c3d37860708ddf807605b407f4ddd8c1a1a326edc2f7034937660b480c9012d375e2b1811d05911a9635286f70d1937562b1811d086d374e2b2856f0be104260c7818d049e179416541038212002c0814dd19ba208ac1148b689ba32d841168b8c9b9f01dc04b4dcd895213226e5c56b0af617c215ec2bd00a6079a6e4c0dd01fd1c6626d851b0a6e17c206ec0df01ba06921e4c5190791093618f824c8d6f12bc28c83cc8d4f074c38c4651895e0f2230dc61b0ca11a8636586a08d371c2437046998dee1a92306c60d0d31183e30786a68c2b185435b460f8c1e1a6a6e3c6a90de61ad2124c31f0491193637b864c9b8b038c0834dc38da6189e37486269b83045c08d80229b7f046408a80229b7b163c0a384669b7701540f34db989560e041e44d2186220ca25f6cbf517da08bc6904bf5845608a410e8bf49b6f2f7465b8227193533d66768cb3045a2f8a5f4ccf5197208b45f44db5845e08ac602471981c214ec146426184c2098e3f9872504ca1e92130c2630f7e098439b426384c609e438c4db38076041a6d8c33308260d1a6d7c1bb064d) (q (ReplayFast.packedGroup 6 0x2ae618d831d01da15041484ab786360c7c7b94a7d86360c7c75c4a25944a29f255ac16d0609291e29d828a944b2adc55a829b15720a64523831b06320c14183816d0b7228920b7c16f1b653dce03b82129ee314cc06d83e09edf038c0824ab786360c741458f110a76291c1528ab8944b2adc1178a249edb16e41834f6b809a07827b4c3130b0e19227b3c5fb036e09e473a4f6583a2073c125453f87d210ea29ec53f0a793d8e2c385a49ec3010c0158063068f187c1a34f5f829e166c2334f5d8c0a3d6a746c6011d191bbe0e386ee9eb707042624f59838a3732768c1b907a23b427abc55702260ada7aac2fd1d593d4e33786769ea322a428288a69e9f11fc4b04f4d89c60d2a719ce330b513d2e3038df89e9311e423b89ec9e8f3d1c5fc822b17bd3d1e117822d194d301e603822919a133d62828e8e981733d4605822f04562ffa605cd790452302a7a2c5050b513d0e08e843a9cab06d472a4f418b0a3a3a79fc1b50265039e07580e7034933c61168cf09e7b06cc2fb82df064d3cee18d814503493ce60a3838708d13cde2fc85050b0a11c42d24edb842e145476d4f358a3202cc1e5469589be0d2434a854c9e67088c5424f0182263c02798c2f11a423cbe33a86809e5b01dc795c4f3042d39c60dd8e709e5306dc71285fb1c1219fc1954f2784d2021c5ee4ecd8c923b32792cebf1b87370c0614ecf8bf206e47674e1d8942110c0888e1d097d3c5678a814b05113c1628c8f049e4709240cd82cc9e2b379c78a828a9e4313ec10c4f1f8a96360278ec17f05e13c6e07a81a902b53c662c285a49e2f0a6c5d94f158a7e119a789c27d1bd13c2623d81b51e113c4607082889e1f047421c4f0d84fa34ca785c47b1b413c2622284bb1c66168a747c5f51d1d3c1e1a0833f08c93c16059824e9e0707546534f018aae0ad277fc3c91c6a39621c4c389029a11a277dc3811df53bf62a580fb190d18c631881569df7174c2eb84691df3065c3284e538e0a05726d0c50504e20f542fa8e1b1ca61b4c2e58da08df3096437c4ef78e0a168a77ac03b012d3bce18986730c320bbc0858ef184f60b22777c19708d13bb60ec82d319f539660598e589dd7172c2d24ee9888a367a773c3590795012601c804900453b9601c8ee3809201b2770ce3309753b7e0cb80d29dbb18cc341832a9db713f43284e898b1e3a2276cc35b078d39b60dd8e6c9d33085c10984fd1d31056607b81589daf1b043674ed59a420574769c6410d0d3b4604e80c29d9f143c04e8e108287077c1408022828305040a180229d9b1b842934ec78a22026c36686d31c12189c36f8e251d8e030a765c55f0be114f629e85f09d93144c11e4ec7844e149a762c5d7049d3b0e34386d5097d3b062fb8d209d7f11fc2fa84bc9d7b1b4c36f8df69d7704e42c382f09d7313cc10a4bf184522fc275bcd210b4a3ad636d86809d67081c17844998c021262758c1471d11398673085269cab12fc72a81329ca717e47298e1a9d57021c7554eaf8c0212547324ead8492093c28b82189d0f12543008e869d5709c404d82070186389470486249d530c9c31b81329d4f36fc1654ea588fe39ba751c59b08d539be0d783d504e2021c70d8e6f0da6060431380c29d430f5413c8e6c9cd7143c7354e9f97c22fc410e8bfc9ceb348473a80c2850f16541434e9d814a034a143c149050e0bea74dc6ed0a4d3a660a784688c8f18ec3234e9787220eaa382c6430e093a5602681e49d27089467b4e9186d2034a747ce53097912660e08499098d3a3624a84c69d17051c234445d827611e42c2845c9d130e042344e6f835e39ba743c1c7098d3a1604981bd1ced3a0e1c083c89d03024c0684e1f8382387a73fc3811cfb053c2cd84688b8b03dc0ad452b86b20f2c2f284388a4b14ac2e285249cf706b473cc5fb1a4139de05480d09ceb18a43434e73814e0932738c5fd1a4139be70d86ab02b939b62fe8d211be212f2735c09d077139a636f85289ccf163c23446ed8d121bb2732c1c5098d18c631d86309cc70b8c13983229cc3396c25f46378c6e1a1a72fc13b0b0a0f7c22d4e5d897a396e36a86ea9cb31464126423f8a2608fa315c62b0a51394e2d28e338db61b3a198c3190661389e04981749c3f125c2634e1d8c321b32025c1bf1bf10126024804b0349185e30b84cc9c23030c293862b8c561bb2705c01100d937be1ac84389bd702740624dd99952137c65c4db18bea11fc25d4daf880a30ea6d0c6df0a4d343e0768541051d33f60038013020d334e04080ce99230c7c729470b863a382a384c31f1c651c1e12f8dea8dff30a46d0466184ee198237ecc9119f91be62f98e1e8def06fc72c46f584ce343a379c4a319a51bbe2548e268dd30c4470e434d86660d32373c3331c2104260c881088daf17f46f746cb806e3762195c311065508f618b823c897b128425e4357866a0d5a15bc315056d07760e581dc83b7072c0ed423f862e08fa11cc31704710df619b837c85670c5415942b1862a0ac2176c31305d908ee18b823a84ff073413f46af862236ba193c311064d0c96188832486470c44191434986660d22345c0331b610d16199834487c30ce41f04353866a0d4a1aac33506a91176251845c8773129c1dc46458d161912344c68b0d1118ae345862a83131b5c0c446418dae190233ec6d70d5d) (ReplayFast.packedGroup 6 0x9a44a6504180c2187c373503f814e092281ec6d30dbe148281dc2430a3540e60539037837a034a0e6c06f0399184e1388850839b07343094e1d836a38720a1c1d302853b1e1388ec69ceb06dc73a470b89aa1c2a816c55f2059400e2379002a06700bc1a44f4188e23d027a2c5f31e893b3e1e98ece9e1317d47844efd89023bf2734c2572065137e20884de8eab06bc3aa4dc38372370a43fc47310fd18b6734862c9e9311cc7a44f2984f23ca2750c1b91d41397e23b8e5e9cc706c4731453f8abe14fa79cc4911e713b060d68ec09d7f06bc75f4e89891e3a22758c4911d611abe2fe86ae9b7b12ac6de50358316065c068478184aa094c3c0503384a61c4a0a2c307061e051417d44df89be0d2a818cead042540be0b88106a05b135c26a8dc100460d7421c4ee988de3ba21c2c385015a0f1a787c5631e1d40ae1d180cea053051c23350258b264092813c195031a05d2812c14707ca1244233502389ea0e426c4c4ed09b50ede04e83d1076d31366268299054a3622626cc7905363132810c53d051d407e25780a9034940760d9812e8eab11cc25d47538ea61d5426d501b835a06dc0d9882ea033111423e8c80a02f405c07d80f51189405e44780f91211405613e82a8a027145426d501189160e0477d84c70316063c23485df0ca1370e132809b07aa370c70d4ed5835e17f476a500f8a0a17cc293500d84de39ea1ddc09d07a6143c1dd500b838e1824262500980ee0862803c5d70bbe16fa802c1c501a121fe09d815c90db21b41e7887ea00710fc3798ed7097140060d7815a82bb06bc0ae4fff967a3ea45664ffd854a0a745454f7188423dc27fdc03902093fe625484af1fef25444ae83cf12bd2ae655c891891f323e41e788fc9f773eec51b4ff5939e27ac1e888769fe70bcc1264ff196de2a7a7f7ca3d045e2d527f6cab105322bfa57cc29b15f13fae20d840f16b13fa6207840316953f1625684af1f893f9e0b68ef49fcb0bcc10a4a8180ee2a027f1c077042d3f8631186a29fbf272c23d89d69fbb12ac257807907213f6e16f8fd9825e3f5e31b83269fab2cec2298b4c9fa711e47e8c47f13c92a0e1138a829f9f00640834fcd803200240824acb895212ac5654fcb876a3eca7e4c0391c7604127d1c171095212ac7d14fc789e608627e2ca7f1be62a527e1c5bb0aa13f06529829b14890ee633e83b88c270cdc1f180db0c250fd625684ab07e93efe1148ae49f7b13cc2854fbb953e08a457143e388a60f8a7dcc0e1051d3ede1178a9e94eb14ec53a4fb5888a27227d9c04709ca0d52309c6150c250d7e25684ab07de004c1af46118c223ec63548a429f5f05c4081437f9cae12ea1a6c4e90d6a1854354869306fe000c1a64fad879e279a7d5c4a9095624744f4847313d93ea625584af1f4f01fc27e83909f4b0384715c53b051d03f601680d90672101c07e8e2a9f4716ec24e4fa18022025a7cfc4a9095e238446883cf11c53e7624d81029c2709e47094f9b9d6a16827ccc2f3060d3dde25484ab1eed3e5e25684ab15f53e5617983049f2700f40824f8f81c204127b0c1ed1ec13dde46f88e108e622427a1c53b0aa13b260508ec891bb12b446e4eb79b8e12f2734c4ad095611c423d89dc8c5b12b425589e308de27ca07ec62d01f9384e2fd850f036e0f4c673cce70655371e72d852899cf39a434243f581c60fd25c1c4ad09562bf25b7c53919cd2bf607183ee95f70d047094acb8b7a05c424e4abf8bea16a255cc91d155b11c448b4aa98bee161475b4aa584462e8a54eca9d05360a745b54a9d96de0a945c14a8989e62a06179821894f3163c2314a7585e60a3a521c06f09d20df2515c2b903cd287e2b18f428bdf00d47a645e38bc617bc5218a2b0532287a528c6190cfd292e0d68ed494872adc5218a4b156e0a6455f4a43948629d452882a515f929d6521829b053229e2521c31b0632290c11283070b7229d2521c22505320c6c18c8f6d15f50f8e06d853307c529062db85509443049403149a789c600d41a445e38bde2a245488a41151a2ab454e80db0a662884521831b06322adc1838305150205cc2f189a71551178e2f185db09fe2a942df4ab582da040a556ca21156a2884552829d15592a9618d8319156e0c1c54085b9155208845424a4395962a7418d831915722a940b983090b762ab420e8a4301c636ca565c3f9080a2a842bc8aac9573106455aca43007605b46e24a41944229045218a9786360c6455a4a41852a2a222f7ca410bde28824d3c3a5073a2a9454b807109d6114c1f18dc706fd17be55c831b063a0c7c18c82891e220a2c00c84cf0a76086c5408307153a2a4452184070bc60c6c2f785db063e0c6418281731b7a2a942df839d152e114c4d38207130929067c78acb1eee3e445204f779f1e2b2c1528a1e95973ddc1528f9115d2087455b8aca9eef0c6c18e828b149e133c7bb821d14953e4618d831d148d3e3e18d831d1e213dde18d831f1eed29661528a589f1b095c136897c8c1f183c1be4a25944a0c7418f81e29f1714e434d4f89806a00ac5014f8780560d2c30f80609f0b1a842664f83808a018a60fc539183d3e06003801302093dfe2dc85509efb0c6c18c8f6c95df0a6c5774f7b86360c7418f8f798512004c0f04f7780ee086a7bac4eb06f93dce18e831905cd3ae603884eb06fd))) (q (ReplayFast.packedGroup 6 0x2f165e38409178933a62038ce8a1eb089461650f39a3a08946bc50f19af6107462150ef9aa6353420a8c3aa1db3914204841d1a950df6352837c973f2ec45c08225173d2da65d68d0303da32ca5b1cd6b044a346a5b0cb63044a2d82552cb69154a2e32861c2432185432660e81231999431e0e990c899ff01140218cfea0cf15048634c09a0ce08ac604822920cd43ae657822f17f9439e2f290a121ce10ca874cd6b1a36089465750e787ca38c268bcd15044a32a2486ccab044a345a449c4f70a35223e449888e82bb06bc0ae488f911e2432872c2071d91438e0dd81b30eb131f663e840518d1400609d8473200143865ff8cb30446347286fc5fb065543762fd85269b5f36bc6205083a106436e72d8524a1b317e4730501981ee406286bc1bb0bfa12fc6f88e70a1ab17ec29150d387020f1a868c5fb0a461bb473c507b811a41ea867c33d06760dca449c88f036606b444943b987721a1a0eec04703b9171624085c4a19b199c338416181ea0582865c1bb097d43262f68022a18f03b41f94f8d9f1a3732859c18b098d413e0d480f5209d07060e08dcca09b37e40c682ca9a5b177c2f28d2c82bb04e40ae45ed8bda17ac07290769cef071473b4e4981520f1a447c1bb035e06d444741198bf23922052c18d2099015e052811900ad426e850909aa1570634855490d919606a44864161a1663b4c0b050c581c236ca85cc4dd208101d60d690b31da6055a039c07500e6069283fc5ed0bd6090c122907e9bb717b42f590b920a6376a17ac0e905ea0a225d1cba31719430e27b8216a18301f40d24dad9b5a0a8467650bf81f6224a76fc18b1dbd42f608e909f059942a60c690a89e13161c78450bb8736033a608cc110442308285cc4f704292f5e115822917ad32261158c88a16f0db41d350b584860422603cf47180d30ce115821d186541a623d889e8fe302046f247238e461cd413687f08e4709bc13887229e473c8c3f982670f2d3c8e135826f0f05327638a82710f2d31360e881cf03a63c8a425cc9d114d210e421884a90b73134135827110b5418e834906297332e640fb8c92a16706b419350b183720f4425f4b9b83ee2e6a857c4cf0a35390e2fe82df1c8542b616482c702320792852c5f5214942ae0cd80d2a153066c068470589021c126fecdfd074d38a609c8e28a14f113c7ac50a5836a111407c847b06fd428e276850aa0e3073c0e982c69fc713dc7f14e49835212ec36886cf0c6618ec838812e9c8706d407a8e5708fa39240bf8e429fb30b7c0d98fd8a0a3043c0da82d520a13f6607a8fd8a1430d0419e8432a13f074c1a0854109b5330614e8cc09caf11140da80f71cae392284ec1d1039e40fa84dcdc1087142661818102a12f113c264505f85e60a22670cce120bd423e0a383f28973123c234415d82ba12e282dc439211e10ca829c07b042d34b62358195087533861158ce097eb2fd482947058b461c140ad4d2b8a963222670cd2b043a33825fac21d045634b25d1c21d17452f6e5fa8bda9dc303dc09a449389263a2a33dc6290cf5392e08e82cc957f3b8455f4e3388fe38cc75f4ce381563ab264ec26b04e220c2425c84b11fd31364ba8269110d306607a80f912352fbe72584bc909709a4425488384d2220a5c7cc4d19c6416c60c415d8d5605720bcc179171d18c6088863097bf32745ef821d17dd3276114821f193942560de8e80a12717d423d84baa123122c2605079879e06d483c508f822e0fca802d005074a3992846c10f1ca9422e234846302961a6a844c10f0c6303d431850878c6e4072842c5f9097d420e2fc84b68c6306a4318812ea10330d410e8c22a0ff415c0d2507d8886278283dc0911b7d41e62fc903d097d3f5e1ac851a826306cc07a8fd7026141de07481a4a0eb0474165507382a60c3a7c6c18d0871394e0748f8c8dd306b43744bb98d821a0254ec13b1ca63c62095c0f5025505e654e8b7b05322ee20afd05d08d104d60af817702c104c609a8179026141c60bf815a908709ac1388842a0973884825506f84de09c4433506d84423272835c173061d2f9e5f3826f113624ce16a8932a0d309c4135885490a721644298869879e215a42ec86904de09c412c885ca0b3014c0f34be7914e253416c893c96fb07ec0f78b7c97b72f6c5f3504ba0960342754c1b31d51410e03a905890c3402417e8dce909b229c4af844512e11bd6430827104b209ac4264613a0861bd41378612a0cf33841168be09263123c2df492d926209bc12c826b125925f60a782fa926325f44a682551261419602a81e4992b2e2c0f88c94a0a733b41108ca09947010c8204be79946087c5f340ab8156414a831c95f04d221da830c22116fd2f6e116822117b52e3e54e8b8ea0bf33841108c9e933b0444087899ca0af065c82b8248a0bb053c0a3830c90c3417442c825310c1417612b826912613e3617a828e90d33e34434825510c125f6133825312f9410e82186f510b13e860038fa0a0b70a7465f4c9983e2326282cc165012d411e01d90468c9f193c3508de29d8706ec76143578d1a18341ab505785ee01f4756505585ee0862829c0770491414607a8e57097d413e097817f02ad41360cd80caa09702a428d4d9f9b3e37c43574ec38bfa3b0c3575049838637e2823c16d01fe411600c8096a08300ac820504384da) (q (ReplayFast.packedGroup 6 0x2c7c25284a1094e274c08d83d90ffe20041f2882309b50f6625384a10852046c25289d30ffe20042cb846b032a0e3e2ad843680070f5c214811b06de129c25088010ffe12944e9849f139a0da41f38003086a10cc2048195031a067408b8a7308d60e3c0244003894a128425389d3023627341eb842906de1ffc24f8f0f132a0f9c0018039006e235c4a98df50d62309c16d8a1b03b2117c4c0891f063e439c4ec854701aa2c0c58083d91459000e08d84a709420f9c25289d307ca20043ff88e7032a37040018469071e136a1f3c4a7094220043ff85968007129425084a713a6273447383d70852046c1b78f0f07ce117c48f89d90a8e416424884a70942235c4e6842907ae1294489810101ee309c52d8a6314be000c6f1491f891e046a473c429094a1284253806513a5208e1c3848f0a120e9a1e0d013078a0e3426d437b832e0f04235411b8852129c25184a50942046c41189f113aa0dec43dc4350866066c2f283ca904710a425184a51046239c43d89f291cf156c214811b086e063474d48238852263a08dc4290946129408d882311ce263c4f948e78852046c411887b8c0a070626484a5094626f47ac81c110f6247c4738a690c761a04731896294d3128c25288e7030605f42e289dc904710a408d83d7094e128c4118359139629a42a589d694d310a408d898f8c02125426048239d360634032411b8942128c4f2842907ae128425184a713aa0dec79a898f094a27c4787899f10460d041c28a691b82046c1a781e106e600e44b581d9184d29a66f785e50abe0f141c184da8853128c25284a1089e10a422689f088131024587841d14d110262028408965b0f141e385e5033610ea214cb2d22660d94777848f0852113c1eb84a50942113489bc54b13ed3be62478eee8813102452d4eef878a0f1c2ef8eee88cb118c23285df1df144d604983a89d47053c7515133889e129425084a7089a274a696c48f08c510a62278b2d2266129c25184a1139a202c4f2880d06b210a469683e5202544ce22784a50942277a214c3c50ca210a40cb859708d544c669683c48b2f164c2cb84da965b129c25284a1165a0e04226844f13a53f3e05483ca965b113425184a1094a113c4f84b1f8a962762575c00d003e0402557c0091f9d29ce2af84da8007129c251800294df18142604a1b94e610545a846b1881a106c537464b89e2136a1ecc02f07b21a941a4437b894e128c25284a113e20d644ea40038d3a1834354868d06f6000c1a443d9894e128c557407980f2008a1ebcaeb1436129c25083d70d3a1ac489883d887af2bac50d83d7163e129c252864a95d70f5c1b78b1e955f01bc1bd464b86c6192a347c33b09b5192e596804506a50f5e5758aaf094e12844d383d70d1e192c13883d887af129c25083d6a26302fc575510186c64402897c50f08fa0f3c75b512d8bf212f2790c54f2025312e18e855d0be1305e60b82a50536312a65ec2f91e41305e60b829d197944ae29e828aa253304c14e8ca4815f092c12680af03cd449e02e817887af269c1eb86918d621a4229ac5370a6a17c2892c59105f52c260db826d1a4108fe050823e960f2c2458381a4a247156426d51218b96168231bc2e30c6d447e28783d30a4d44762ad911b86b237bc0cd83ca8c6f01741398f3f0c6e37b288cc6072091444e2fc9112a22f17fc2df511586b23cd2889c1b907aa12fa033c1d9056d01962ad84388003019c000806482630b7c09851118c0a113c260510f9af635fc2058d52a21b13c41c8510b839e0942884c1b71b21441e19f833b075d441619f833b09a2142c1d350ff8a720fb2837d0ff04da41ba87fc86704de21da837d06f137143c624b8f5ca1df43fc87890eea1ab43546a78d7f083a3112881c4191a9509562c382549ecf0f4c7b350a79a9e35c42038c449e6313bc285425584aa081c2fd8511214e08f40bd81811e61429e3318e090cea19fc17881771cf13a6e3028dcc864b17ec74d8324a0eb13bc06a4eb78bf206bc75b503b85c60b5c45d49c78bf217d44e3490b88fa11bc485492588fa11bc4924b7f97b62dfa79cc4f72075137e01584de9b6f181485344938b1e124a601c56320e914fe08b853e97db165c79c437d934e13ac03883b506f92dfe6db8b7f17da088c60151018726392287fd0ef0822104c62450fd8caa1a0a412c81f104a0f7c40950bda17a375287dc3591e1d43e637f8c2908260fe463f4e5d9cba27aa87bc9b7121211cc4da50ed996635ec1528c429c8b04cc359c6370645120e24186b30d2133a66748c229b5f43b46d78e44a1ab435462484171875435620d84191aa541f612d8275131140f623e847712d51bb637690de9383110c4e04e5d9cba238c7bac43f11d53976222907c9bb317e472e85269b33229c22189669b2711044b24c978bf240f425e4b9d973a334464b8b8c973b364c64b81eb1739364e5df81ed1a19325e0fc81f3192d2dfe6db822517d92d865b08227045e2dfa376c6ed21a9364673c86ed21b9315e0388f748c2f011c30b47f790221fdc1e7880a903b1d7440e8443104d1e2e39e878b08861e42628cc5118ba101462b4bcf83f22e425e3c3a10b7d2f166c0841d188d2dee6ec84e109c6354a218c43108d52dd65ba841d080e36625bacd93081236425b9cbc516e62dd42028b7a978b2f1420e8407179d) (ReplayFast.packedGroup 6 0x167418c818120ba1aec1799128841711b423f8e6511c1060644f81371122198c7a2857908da11fc80588e082ef042c08988dd034904de0df830311ca181c6fc8dfb05fa227c16788b5118209f411c88ab026e09a437b8838826f0c0c47281bf113e181c6fc82cf1bf622d417e88c104fa08e4455858703aa0c6417682050416083472c88d10d620bbc789818102fe05dc09b813d11be12ac35d883911c6129c13e874f0be614142878665223e384437286eb0dc20214335866f0cfa3da415382b10776154c2aa854907811aee053903f20b20692358c30311ca06fc44f86071bf20b3c6fd88b505fa230413e823911560bb41028e5911a2075433c865f0dbe238c2f98505223e08d441c80811c410bb618188e5037e227c6fd88b505fa230413e858703aa0bb433c865f0466141447142398b0e094c0ec820704720bb42e786790cce08ea33ac3d521b6386a332c3d51c3e2382331c26b197108e62c38207047206040c282f11ea60ada109c21300f6430211cc2070b0e08e433286630cde19d478e82b68d334334159464b83d607b45d34617979e33ea2e6c5f922260f546e345c78bf2444c1ea8ec68b8706ac75545b196ea31422a3c1b31db914de1d4910d0761124e60b8d87053231aa232c1d1221510be6ea8dba884f3c3c8328c02822b0c7408a907708131574164422188120c6c1108e35156e0eaa110c40916362b541108ac288132a447be8b1d14b20c6c18e8f1115dd0f660d981b710790f060e58616871b2a9c20483d9084e0e3450c842f1632138c2f581a3095a12bc7968ae5049e07dc6f98b2b008a410405f8b42871b0e341b48b2a871b10bc58c838d1f7e28fc5a183c116b60e7459c83b5134e1a3434c8c571592116e27984318b72142a217c3d9074610221c6c38d084f2b2410e8ae488133efc51f438d96ba0f642798ae5045228fc1c6900887b32d6c1e0c22b15c90e361798af8864b17dc137850522420c921bcc5f5157d07062378ee91dae1bca0c1c18d1bf105f62ad8432829b170c2e083df084e116c36086ba8007000c227814c800705340e080030a8a173425384a3030605f42e38379071a0f044eb89cb092e24441ec88d4878312540a6438d94de05321bcc14d0c0a42420a6c1c10006129c250837911ae129c25089cd122603dc2bb895302060b8452a414b829a052a03cc03700f10de60e084a7094612844ea84910942129c0e087ff0006128c4ea842910022fb426d41c18782070408d838d06f207042e980030a8a17340c1817d0b8e12942508efb1d6216c449089f713be0f6447443c1838215c4001438da0220de60e0837909461294250860513e10dee0e284c28383000c217837b0a7207041ac8b2c8383070420484a309420e044f2437b885e10c41c681c10812127c250880b06f50e361a0833f067a44c21bdd0130782165c26d838d0ca206841bd85f08863070420484a309422792217c1c1094a128420489de885314dc29c9028881307041bc84a5094223a41bc81c10946128425289f10006102449080f9085e27dc6de8c1f13fe10a2217c59d094a070425083790006102449084a313e2154429b8eb0881312942508409137e0c6407b81530a8a17340c1817d0b8e040c21483d913ed10a625284a11032206c25189f1093e163c7908c4b0be2266c2b482d514a9102607b8153094a128440c881b094627c42e6849f030605f42e3840913ee163c790810305be27fc52a85690be107061bc84a3094a113c2609011038212544f9416185be0582204c54507b10de61bc819b07cf156c2268dee86f71774217837a87b3120477b85c486f3113400183791dce0f6429c835910f50f662f2835920b50f5e19f864a86f336e42ef8379032a0e0421883c686f317946f7411b8bae175488d40038006181421480032122046a001c11b08520f5c001837907b20f9c1ac84a5094227d420483c9131a259412f90ef094a12842a589f70926040a1f3c00307ae10a408d837907b2102425284a1078a0f1c2f2819b1bde3be489b43d98006129425083d908ca000c21484a509420f9a232c0030236129425083410a8e000c25284a107b10de6001811b094a12841bc846507b20cec25284a10a8f277c1f2880b0781119625284a10852000c1bc836307cf21ec4ef43d986b2277a1bcc3d906de0de21ecc4290236000c1c08363078a0f1c2f2819b015a02c46f780030676046c25284a11032404c1f5834f00450de61eb84290236000c1c084a5094211941d0837907ce0fec1ec8a0e87cf000c21484a50942284c1ecc363220202ec43d887c86f328d41fd8a3a80070f641b184a7094210a408d84a513a61ffc40080030a8e128c2cb86b107ca136c27383e7164e284c1bc8b3487cf129c250811b07ae000c4e6840d10460f9c50b4823894e1284214811b094a274c3ff880107b2151c4e683d7081a165c35883e509b6139c1b184a310462cdc5948379808a0d4c34e86a906f1208e08d83d707cf1284253848f07ce2762358c46b032a0d8c21a414b8296008a2a3c4a7094220043ff84a513a6046c2a383e5070e136a2a3c11b07b20d8c25384a110021ffc25289d3085210cc1c38a7287b31284253811b08520f5c4e683d908131024208840d07f62c5c22f8b0e88132c4c20284171692117c5a843e7894e12842a589cc87b3129c25083d7139a)))) (q (q (ReplayFast.packedGroup 6 0x740078097003a13444f941598c8e05623e9c33d0682043c08887d3143e206a390ce23201d1c463908733131a125c388498d803a13440078153012e263439c89f385fe16f410c8b7e931b003c0a9873709aa0084268859d0a0a142c39581070aa203ec69547218e420074268800f012e263410c8b7f0b7a0c324c6c72106820cfc75184b105fe12723eec5051ec51ca638e8a1f0e591c8624d8645803a134417e850b043205cc5bf424b818a092c19e83410c8a1c7450f872d079a1ca439b86ef0e660f3c2fc87150a1e1c3c0da8443210a1b4c36f826b0a5119161e687290e6e1c3c38a86ef0e66043c16d870f0bf20f3c0da864512aa0c0c17e872f0e721c842c4847119e9191638787111cae1caa26cc47d08de1c444aa872e849703144c684d10606142c125895509aa008419d833f0aa20bf4147864502da0eba125c9ff059e15144aa8021003a134419d800f067a0d0417282fd020a136410c8f550496066c2f2843b13e643543ee88090f96182440349ff837e3d2a322c9ff06760d0450786451835283e138881293ff0cec19f834121aa358c6bf8d7508a620223b7c767143e1dba4faccf319860a5c66749f384d232724ebcc0517ee0a6c5ee49d3867e0d0453c49c58a1e43624e0c1d517b91e0e3c1848108fe20323c1c76d08f61dc2361c60b0c3a018a321c6c30c861e0a4dec44d1337156c850499592aa1faa4c6c01d0676003c19f809707511c1607d854b0e091e0e2e28748818b03143c14963889e263a315c55b08964282062c3cd0fc21fcc287872507a6027413b898d0fea17cc4b189950c5603124c9c9650fd5263671e872512c61fcc1e687e107a602744c689930fdd26560d887489327125419d834117862f245e583ff0fc9263613b89650fd606e406286270da6386c4c0c46f0fc9259619f83410b1e34b21e6c519067a0cfc05983cc92c71c943a4805d0f0525560a38f068d6f0cf419f809b013a1ada499c4431266156c403491f867a0d040878111123d24ce21e84432142201a490c33b067e0ea248fc7cb143e201a35bc7f90d6e1eba474cf2f1bd1239e172855d059206346fd48dd9b763c12348c1c31bf50f6e34883da91af06bc2398bee918b11fc0d78e8e843713ec17c821a8927305c24948c1838a3a6a411c2df126513be27684ef0be1158e2b190bc86f3152c22283789033321460e829b189d1fc671884db09e609321bcc47b06f11d3e60c80fb11291d3614285428e0f05040de81a501a2022c6df470389da13cc739470184ce09bc4b846fb997a0cbc2f846f7919a27044e246f392aa0f444b846e58cb203b60768dd48d833354672840718391ac622289f487e714e41f946998a9e136a33cc67905aa0b444664679917a0b7c4c9467798d6103463446718aba0b32332d07d12f6097c4dc443789e619921f4c33d022e10dc1f484da87af14e41eb4667826e2312332cfc7042a01ec12746639b6e01b232fcd6d1ace10446a4465d89e6402232cc5631c95194e69b829918911916322829919123122322cd370456363a249c49319b1182613e8f131ea63c022e7c1291f0510be2178df28b9314e422f83f28b8711e454e4549899e15421e0c3c116a62a842a48a39156e089456345838b3a0c1a2a4c3c116a608bc55043c195420c6c18c8f6d07822d5a253c5390aa10f0618d831d054a0a6c5368f1115e90c562568eca85db029c84a42eb82064352159c27907a63642153c5051bb108ee06e8104814b02a42958359014a0dcc1cb8e4884730c540878644846b103c2068c48841b17dc09d84791495082e04e8f66826f04dc471417783aa2e0209bc177107204dc448820b1156425c4708ea507aa0834472420b82ee20e409b88910c0e082c4728ea511c2071c2278dcc8417082c303813711220c643a68751046a11b423988df0956163c11c85bf0a9e38c42f8855b22460e1c8454239826e224411a847311be163c2558177107209c4043860706321d343a884ff0a123b3c89188d10a3217c211ac177107204dc7378890841b170c106420b9d0e23820fec29d197105de44f8177040a070c0fe88e503aa238c135820b207e37ec0f388b505fe004c11c82891949082e0fe88e502ee0bfc4558207118107f6471889f03aa05dc10281c30a0a09ac88c82cf05ca22d410587030cbe08d404081fd115640fc6fa8de483fb07640fe420b916a0b3c44f826b0a0a17cc1058177040a070c18c8f630b4a3c6446085c90b06237c255814f05f609ec6f386bb1d4622ac0ec82b30ce2199c11f838111a107f613585050e021bec38186551c12197c0fe823f046a016446880811c2905de0e18dfb02ed08c65228ffd156106061ac8e4882ef238c0c088e5116a04dc448889f05a609ac0ea823902ee173c11d88ab05fe230409c82eb0cee19e432a865f040608c402c87f08477076411d865303fd08e613e820c82ef06044728137112205dc09c820d85fe23020bbc18111ca227c13588b503860b4c18c820d1156029c17f88c105d619dc33782b5056605dc0eb9056841b14440ec869904750606471818104d6227a105c137112211fc105860911c1060645a88e3113e141409b88910be60b4c0ea82330cba196432f866f1c1219cc3818ebb1182181c10585a50b921c1c4558137112217cc282860704163c6446f84ab038637e4081889f03aa) (q (ReplayFast.packedGroup 6 0x18e40ab46a58f6e1cbc12b808717a902660d4813b08f23c6c31c891f0d4a1cac04c86188f3f17d425d476985aa1f2a1bec76f002e03e41708021001e040426a8551003a134410b879b06760cf419f83410a9631ac63a8c7f18de30d4674837d0ed11dbe17f80c28d4b0c4418b86a48473128419e83411c3a08e43b746698a1e144433483cd0c851e0e1368ed08ef70f5413885268ed331e42028c628ea70cec19e8c6f080a317a3a4c33d067e0d046388c77076a31b2394c0f518251c9607a90008e231c3c25e874a8e0b14442878743079a1d2a35acbdf0d691ade6898ca7044a35122e3c1b90b8d1ad66898ca704462fe2252c5f5161237c485844a3894a128c40b46a98e9604443fd4669867a0d043e38a1f0ff5191619e83410e51031619e83410222043c0624643867a0d043cf8a1f0f650ace28782b28133026435b45a384f2099400b87428a6714cc32185a28a6710f44cd85331036190e21e86259b6e101a299c80709aa134429945a38b46203449987508b4710fc220875a8a6711143a9440786760cf471e837287c704ec78d434d83ee07a45c942e98b0a17dc2d1427f97ea43cc659426184c22fcc1148d1c84c308741118bfe81b7036c1308299053609fc17484070aee3162174c021001e40bc642427f84c20a6413f833b067e0d046338c7318f61914640427f801e0084082426181b63334010800f04c215dc677829d205e3072130c62519d6098432140db803a134419d833f06820a541498c1d19aa3374672862501b614cc2038ceb04c20f8c35c86b5069a19a43548ced1d7232847958219002e0ba4168827e855f0b3c13d81d7055e1dec360c55d058d1a9600b87ae8c8f0ed481986a51485191622983ff0c870cfc1a0880913a63c1c4aa8463102a062c2e984c50f0518ae264849c8c4b008419d800f068238e4360810702e233aa203c021001e40ba130c33f068233742298ce483bb32540f48b9a82b317742e9858082a313940ee414d990a101c6d440c58fb2287c41040c384c21fbc25080c3018a1fd400b87a5062e0cec19f84bd0fc20284312862b04961da40d78711029a0eac3f4808102a21f940ac87488497259400e833b0936024c29b414d8c56092c366814c8c5703143fa801d018612f44b287eb04c21fbc19d846d08e6191c29b414d84c21fbc3a484430222189406287f512ca1fac25d814d0fc9092e06184bd0c4a005c3d287e1014209843f784a1062e092c30c4625818a1fd44b287eb027604fc3228768897b0cf419f8e4884c3030c0628eaf0fe9030e00e800f0c56025c06187ef018a12643fa40c3818a1fd432189d30fd618ac040801704c21fcc3d28725013606e425e8dc3018611cc31287691c12389410386448c8718ac04087f30e4a005c3d2846d0c86370c3f7462b818a1fd431587ef092a2482321c0c5092a1fd2315c62b0c85191618087da8c871fcc06287f513a6441c3f584ff1302190a315c725097a06e43f985f9002e1e942368ec71c35098e21e90f8818b1914131862b0fde03143b4846d08e22652322c64509fe18ac3f7833b067e12f43828724897b0f543f942638c561fbc2fa80170f4a1f14392809b037212f436986270fba020413147dd8c8a13fc4c647c58c8a13fc19d833f0e0b1c141d5426384c6030a382c0c50c8f024c3b446458fe613442ce833b067e03143b4862b0fde19142368643012627fa322c62b0fde03143b489550fd611c432180c50ed20cec19f91348c87005c3d285110e4a09840dc83d51bb118ae06287690b3a125c882424b82221d220a8c33d0682287c3e2810f0e91031606287ef035e17d419f83410fca054475187db0272161c38241518fca03143f787eb02a226f43f4415188fe06bc2fa843f1cbe3b5c25d40c58c561fa43f281510fd603146db872482a3181424590b31e0d031609d81ab0c86397a00bc0c5049605441878017014e191c322824e8c8f070c323907f0bca070c01080171bf6047c22690a08c8f029c00b82490c8b1a440f3415184960314322896505fe007426882191ce617ac0538ead0c0641240e1831f0042054415e81a48c8b264c12587690c8e1fbc23981af0c8a0f343f0871189fe1fcc28783cf192d191e75780c48c8b031475787e5131a02043f7824b0ed211f40d783cd0fc20cec19f83a7091e1fac43f863b0d9e1fcc1e7912c84970bb4062417786760cfc049849b075d0316062824b0c8e05dc32287dd0936125c38884d509a2142c3cb855108da0cec1a0827113e620540b88dae93e709c42828da11e3e20323eec4970e22135424d82ad00420a3423684d50aa2003c0108e3d13e6041489346458e221dcc1e6876b07a613541568021051a1d8c13b82d31a7e1d8c00780210e7638f407f805d0aee05e20bbc647018a092c0bb87dd0c8a1cea507c2bf03cd27ce3b0875f1b421d6a3eec1770e430c0c39d41778e2205dc71e87dd05ca1c823eec00f00420c0c07f876300ba0b845b88b85054a16ec5e0472186061d9a0bbc7111c7a05dc3ec879b03aa017417082e5170905de388846d079a38f40bb805d0f0a1d8c17e8c9d0f2e1dfc1e985f30a1e1c843ee4177803a13440bb876302e60bf428589f30f2d05de134817693e708642828aa48c8f191c4f949ff8a160eaa4f9c153003a003c04b84d10a16263619d833f0755191e062824b02a6) (ReplayFast.packedGroup 6 0x7445bf4263867a0704131828f058a030c185428f801a006c1318097067a07043d18eaf0f7217f4147863b0d02092c193428f801a006c13180971d5e1ee43b2808103820a3a131c263067e0d0624c87b8867f07043d180930e2e09b419e826304960c8c33f86730d0e18a40e983010f42059404081cf1da21e9c74487b51e261e7432c87b10f7a0f5480187aa84c7024c0b682630f8207043d1871704da074c3de8505188e32dc14c8d34867b07043d181b30e810b163e087b5058a0cee28287bc858b07043d185f70102170c3b280930e2e09b455482b788ea1eaa131c263055f134c285426383a616e43de82af0eca05b41318b8e855f07043d187bd0b6a0e94040801b001a054c80680970d0e399432087b9051f21fc3da80c30609098e04984990e2e0f543dc424b83821e8c16f8740847311143d541c18eea060c3ce81c10f4208e4125418385ca074c0e782c7058a17540c142578be614142d0424b84fa074c16981d5197508e60ea81c10f42074c172879d04fa329413587bc83830bfc3e081d303a20bf43b284d7003e00343d58551020e03ec2a590810ca6308a061c14f0185061e2d485c10b4d05de14082fa829b06ec1e7850f002d04ce65983fd196104be62182351889044e6b68c3f02030a9465740db98521bfc131814c818b11dc240847d13f5030e0e981d10b360bea033c47f0b49008609181271759007680d8322802f17ec673400f801e019c2998021018a1d6c2fc80db035e1cec00b84b708da25543ab846f0ea1005e01080c50eb6036c0d78533003a003c76180c300ce005c3a186d30dbe1be4390876081b7031403380210eb614cc00e800f1d86005c3a185c70e1e09642fc8705210a398436686cf09fe1414704863b0ec212f40bb89650e961cec3ab8ec9044e21fa062c1010042003c033801d0a66044c00b80c301b606d484286d10d9a1b3c36986d90c66382431d86df0bf204bc0c2817f030e043c08886690c8609642e386f9047a398432280c5044e13fc8278177047104be0da8533001e019c84286d10c660abc303857f2091036e0108113002e040403387bb04b2036a089c00f00ce007429985fb1d8606cc3e98fdb01f22032080c021001e019c00e8533219e016408981010bf6095c7544101822614cc86780591336008400780170186393c09781010f2504be033801d0a6617e48468e55021604443e782e506f9044e299800f0e7e04060ea8cde8043113c312400f801e1894299800f067a0cfc2038e4900421e4c40081d519b60ed466e4021801e0cf429990cf080e0cfc72480b700b2266c033801d079e1c4435487851e7e09ac0ea86350cae080a007c44f0042003c033873304e2036a010c00f00ce0f544de872b025e04ca007c067089e00841e7800f0eb50086227833d067e392440089bd02661fe4236846f02261ff2007c067003a0084007833d079e041440680f902021d241da8c530af21d4a099c067067a0cfc1e783d50e220704099872b1c921fe20e0c7fb097a1cb2099c0670bf2007429981b5022203e41bf411386820cfc23185d31e0e062c26389d312aa0cf47778ea300ce1354010800f020e15440898133079e1fe43b58efd100904ce26a8551001e0084083880d10563bf43b8411389aa15440078021020e0a3c5c74101803a0cec19f834118e2318462a84050af231d206dc00f0042041400e833b06821d6c4068daf01f215e461c406781b6007429981010f2e019c0e087d70e6e26f46db881f0ebe20a408981b5026618bc3368f5703b21efc13380168383019c39b80db0fae1e5c080801d0a6626f46db881f0ebe20a42ab81131e7e18bc319866d0d06070415b4067816e38f403341c183b21efc36b801680cf070429990cf089e26f43cb8101003a207c414875f0aae044c31b8f3f002e18bc3df866d00cd070606d87d6825f11b426c410180b21e5c0e0875f0a66433c2278829036a26f406d899d102612f400e80210676003c1a085750afe2dd42d8812f020218cc12586d1212620b20e0c75f00ba1cda06dc0db05ca3c8c0e042af803a14cc099812f01f21e2402e872a84af00742998ec30fa5070606d82e501860cf41a08a1f003a14cc3af881f036604440e090cf00b239120e0c01d0a66113c409882901f2421c6f640db867a0d0450f881f0ebe04443cb81c101b60074299844f102620a42fe86371cae1cdc3b981bd1d02066c0538e4f06f907060618607002e393c0c1837c81b714cc00e80db1b061354010828f067a0d0450f8533003a365c19f8ea31049026623e8e28803b026400e844f080d007604c801d0a661cfc3ad870f0ebe444c1ea85a30bf21b4c75e86df0e860f343a5850f0a51026604c801d05ba1cfa04cc2cf2232030a00ec01d059e446416f80c2803b38f4867844f089a1a9404c801d09a2086429983410efe1c543c687890f26095c1e680170f0a09b472681c1094a1d8c3c78dbd0f35095e3bf84d50042393c3bb820704ae33dc157828f1a211a96167801d001e0b8c16d8e3d002e030c72786071bf206340df837d012e1bd438e87671e4e185e325861689472d84552409985be02621bec55d0595026606182fd06fa1db41a0833f1d460cf400b80c3059e1dbc17e837d0ed2287c251800f003a008407f81a901ea446404b86a50276026406287c30e720c5c04d80870c32))) (q (ReplayFast.packedGroup 6 0xef2393c4ad0952007e4ef801f11c10f7e1ef8723970605b4236872707ee10041ff872d06d61c8c590472d947a2d642dc8b55045e38da393cb8302da28dc3938b4b081a2d3c2dc8fb716991c9e5c1846d06d62c4420b8b4f0e4716e41d843df97061c8c1ef8727160a1cb45a7840d082e2d2c1b58b108e5b2e0c2a88a9f0a760a4c579472b882e2c42391cb83095212ac23a854b0e460bf44d6872b0e5a0b94788899f12d609f40ea8a8a8e572e0c3958b4f07ee0ffc5ac872f86d62c82395cb8308da3e942ba8e3705262bcc1fb8af68e4712ac254847513861cac2fb84750a961c8a396c1a3033e064c0cc8b05161a0fdc2ba8b068e4f1c9c2bf8b4a8e4f1034393472b85be23ba391cb830e460fdc58287278aee2d3a391c0ef095612a425689f111de007e0d9801e87bf12a425684ab13ee27ec1ef89ec8e4312bc390846f08e227441e888788e4312ac257872107a23f7a390c87308f6220238fc4ab095e3eb44e5471d87a6273238dca8315551c66578816d0532299238bca9908a62a7a118c4ad09562e0c7cb90ff04611c565a782a5153d17ce2f98fc114f51c4e287870983761c222f9cffd1fd9019e2f9850500cd1c4628486cc8e1f110c1e78fb4871f10f438783cf11c610fc1c788ea8e1f10f4468843f071e234a386c0091c151ba61e883d313d5198601b8ee28c4b419478742c782d2373a132c6e9022e10d211ec23d0b963aca12fc59d061d09760438f24812f163c498401f82223f6a006c0970e6a0b1c06181d3039e1c3400686c10e360b5438a825f0e25003604b870d0e6a0b1c061801f002a073c006871300da097c12e826503da15fc65981051c0d17d66998d6d053632ba132c1d3039e17d204bc0970e460b1c13244d58c0a387a19dc6051c3e258c187426583a6007c0e8800d04ca32e4652829d0c49099613281050ca5099614d82a51a2230dc07f816d04462fda12ec1d30e1d025e16381d3003e005400d81d1001a01b412e830309aa025c07f817916fe16f4888833b0e2202ec4e0425d802a00340368183058e030c132825d0b521c542bf832d058e030c0e9801f001a3a6c082817900ba1d743ac86610e89099616380c30f2a1e64132873d003e00343c381050a9603e4624471583a60cfe6a38ca7053634ba163c0c31cd2135c2a882c70b720cfa294c5f90a510b1e16384d712c61542163c1d3039e1c442bb8565058e1c543ea871b07aa1f4238ac0c3039e3bb2388c7950e260f543c8470f97023c5c5d245f599f217d4646470b989230dc14d8c128dff03d461f433b83a20cec68d41478922051c37f470984de3642383c0870e0b09b473a421780fe13f410b46ff837a389a37cc0b100451bc61e988688dd310cc787855f05190d567c283548daf3d7c1cd8ea28da70234066464f807a3dba0a8c64f02a1009e0138a20801f003c3f846d1801e1c1a34cc00f0d3101e600780788b2f003c2cb414b801e052a0a0c00f0281162e007858a8d9b003c89146a9801e3a9a352c00f1e4119c600790c68cdb003c83d4669801e404a32bc00f1b11192e0078e308287003c0a14049801e0122323c00f0e1119160078e188c87003c38c4635801e36fa011c00f0045136e00784da830f1ba475a81868c5f18bc10e8bf08c5f327c10f8be084532fa4114822b181918960828c128beb0a6c68341fd83fa32922e2cbd9044e322a2e1c2d70b4d16a616982e10e89169e3a287cd08861f4229bc1d121c10d361a683aa88cf119c29b45a583a6073c3384099835e02622d1c4dd0c8d15860f4864a8a67113488e4465a0fe11921bfc4d706fd05de0a481768a0f17f486544b98b1e12e21ecc1bb07b113662fe89c689ab39a406144d38f02030a268c0771979000e0018ade897b003c11b80c31ca112de16a9088894b06a42e2416183660582232c4f71bb5101e2fa8e32879b143c83c437f8ac21c2a1a6c3b109220e421a0c617191a329c0f98b80867f0744874433d89ba141a193c0a90ca10a3e0ec8b9084ef438c3f681b50e8d092e0e981cf0d8108e613e8ca48187030c11c8277213a0a3c12583d10e6909de13b80c3064e4274389432784ee030c0e981cf03a23d9412485e50bbe065c62682fb0f2a1df43bc827d04e234ca125c24b100508e611c82770f210b168928304856717dc58442778186092c84e82c504ee0a3c39a83d1100509de0e980c31eca177c0e881cf0492065c17d85e5189a427400686f11bfe0acc13b871f0e3609f41a68cbe8567074c39a87df0faa0acc3ae42c58186427411c81cf03a20034413873104ee0a3c3788dfe856f1fb43a384430fcd0ace13e805d17690a3e11c80c304960acc1478730856708e4061824b07aa0f4c3ff428f879e1c9a131c1b70565092e059851908c908e60618f650bae387c061909d039e0744124818f00360034746809709a6142c14741c189fe2dfa061c24b0eca0adc0e087a30472030c3dc8e4d0f55030e4b180c28473030c21e8239131e1ee211cc2390e81092e06183410f7a030c12581c10f460cf415b83230d0a1b7c33f867306021e8413182c509fe16bc19387a71d623a143da87170b1204fc1ea82f106772ff41118cae864f143c1e790dc856f070415b87a2818707043d180c3056f099c3ba40c383820adc3da80c3060d0ade3e082b70f8207043d1833d06762aa2162c263051f) (q (ReplayFast.packedGroup 6 0x29c2079c0cd07fe0fdc58a8575006103360188b6f003e0334588841901e503360188b6f003e0334079c10314d50336018801f04162dbc7f4836d14222cfc0668a37072e2ccc1da8361164903360d184a9032612ac040815501760334424846f108d010604a85b90063025423685e10bb212b425584af0b7e0104886839500320fbc01880f3169e0ffc59040f388021caa018c5d90bc211b404a85bf008212bc1ce837509fe068c2548193095603cc4f289cb13ce00c4068887281e7007c2ec85e108da02542df804106ea12bc1ce80f3034612a40c98473139a08c4374817a8463068c25481931466021c0bdc0d110e903ce27f81a30952064c2578919121e246c01880d11089025600f80f3012a3eaa079c4a909560314079846f08ea24a2079c4ab09520314493847b1245010600f804101e605ec118820b841611dc136417b967a10040bd426d895212ac257891108fa2752118c3b5046210041fb83ff165e2d641b08b2082f72ccc5c1817a846308c4206841702f62e0c5a58b2506c22c42118cb4f06be2cba105c4a9095612bc489846f122103ce0798b3f17062d1c0bdc41b02f503ce2008b46808313fc00f84a9095612bc04a8fab008203cc48c890f122e246c22b8459079e143c38490f705fe241c105826b11f5082e18984af121e143c2548919079e17e42568915033e127c2f385271d9a1b842ab8673120a0bbc1728ef081e713fc25580f308e606bc38f89e70bf212ac25689dd04161bac36a84bf0886237a105c4ab095e272c28785f90a4103ce25484ab13ca114c254895d03aa08c454f4095803e12a42558095155a246204ac4a909563f4a020c01f167a03cc51884a900822464043809510e903ce54c82a5053629948628af0812b11b40d1819307520dbc0664041808211cc38f8b308083007c257891b121e0f3c59840318a1e0f3c2fc8e6b0b1a1dea00fc0310082007c59e82b3054a2a6200fc04100620acc23681990326007c0ba839d012a11b40cc8193003e05d402085d90bc20e742df80f301262aac54d8ab10b3e1c841054095854a3ffc1128b5e808300c4159846d0332064c00f817516de0104201841916660e5c588404188da06640c9801f02ea00c4020839d0b72154454c853b0e31010623681990326007c0ba8b6f00620acc0498095010212bc020820b084609b422a82f11faa3f742a48b450606219c1e889ae85e3020421184af044a08ac178854913763f744308ac485e30c0418189a110ce26bc2c4813f05e219ec768426d8082082c54d84b30aea2a8a105c031056611b40cc8193003e05d4049808102a612a425584af10ea27344f289ed09120c0418186c5135226dc36e8589027e082c2128a9915563f741cb84e7067a2a4a020c46d0332064c00f8175006216742a48fdd15322cec1128ac515021c62018c03104620104018826d06ea11b40cc8193003e05d404984ab095e1c5c4e5887307a22a6a020c03104da0acc25484ab13ca114c02082310e2909b615984031fe203ce15983bd1fd50106018837516de1c5a018c2b3095212ac1d6803108f611d407c88ee80630acc1d6846d0332064c00f81750126020425483df0062010407c88f4808312a418180f9119500c625484ab095e17440db826d006227544ec8301053e0a644d288e9064500c625484ab041627e404e8337093e11641bb826d036e0c4401881c9053e075407980f906461a1c31481890182010436145d1895203e441e43df85660eb423681990326007c0ba8093095611bc1ef80f910750f7e23782b3095612bc1ef80f911a90f7e23681990326007c0ba8081013a0f441ef846f056612ac07c88c909560c0c47843ad88da06640c9801f02ea024c04084a909560eb42e8842313c917461d682b308da06640c9801f02ea024c04084a9095e115c22c842508aa174418181d512c117460ea894688ab0a7c14c86af0d0e19fc31486731bd211543c188790602219222ac9d10602268a212c87513da0a7c14c8301060626a44db82ef04da06dc7978322875b12a41d681d512b90eb6255847108a90ace23681990326007c0ba84ab05660eb45358a45084a2994229845583aa256a212cfa9073a29341128a76884712ac25789cb10e627a404e83d1060626d41efc5fd0e090eb600f84ad09563e5c87f85f28567007c25684ab056629ac87f8a7b02f70eb40bd42b387ee0ffc1598a70877b007c1d6841b08321cba1d6ca7b082e0ace1b58a5c82f71034538401f82f61c8c0b683ad003d05ee0b6801f056605ec1d6c3ad1f52068c0c980d10e4218bc57043ad803e18b40b68b8308da068c7dd909507521c841b583631682108459142b388da2dfc7d483ac82f70c0c00f8b8302da12ac25784ff02f6272c4da871f0e26279a0bdc1a3032605ec068906e82f72b8c5438a2908a6088c56d8fa91579007e25483df02f627b41de89b70bee03bc15984ad003d0ef625483df07790ace25483df056626dc1dec2fd135212b425489df095627942ec81931bf20b3c3048dfb132d0ace25484ab07be27940b68b8302f627b425689df095e27340d1849f1f76115421282b3212a21d2159c311013a0acc0db8a5082f712b425483df13be12ac4f284af139a2e0c077849f06020c0c4d489b7062616244f5850f04de17ec3938ae308a6108421186490ba219fc3568d2102f6) (ReplayFast.packedGroup 6 0x118a270c2a50ca513364868d58898b32d468f82251af912fe6038f471a8912be0468022895b146c15944ab8bd2176c2c044a9999234fc0f48d08893f07bc0fa8c928913338487444839d3e02043178477995e088c68d445785660a3222ac4f907210ff616b81d907f910966878e7d15f5108e40c82a505323632136c1bd04d90ff610090fd1bd90fee2228e4287eb0bcc68743e18c02125426243df80a6013c0b743dd879e20f21dec039033d0eb61d683bd18fe105c63243bd87fe100463543ad98fa321a0d6c07d02dd04ae0d682df02550e361c683ad0252049460a43ad970a049c5b5438da1922e2a009c0131dc50dde009866086bf004c8954357802613ba1a9c0130df50d0e00986d08477004c11d433d8026372a109c01304250ce600986ba822b004c08a431380264082039c01300e50bc6009853485df004c83a42c98026312a159c0130a7909b60098f3a81cf004c073404980260122105c0131dc908260098c9081ab004c06a41c9802619120d2c0131ba5068e0098642833f004c6e440dd802603720c9c0130be105be00981a482ab232c21f88c6820f041c0aa895d088625620aac4451b25041e44f88a1087e2292079c3c91db5036625984830689025610b8e7c808337747e5403187aa254a012cfcb076a3ec434e401f8276235a009c0130afe0092009c19f04da05bc020809500262ac45028a4507f604947cf8a9a80270104009816f04da064c0cf84ad095e00c400f8df306c6041c06d8f9f1ff204940aa401f833e29841528b2e8027067c00f838d00263ebc04a4031833e28741528a008027007c1c68faf006205bc0c9826d002603cc210819f004a17cc0d1810703920ed41a9803f008a03620e4c01f071a0724152839314c907260cf801f071a0e4c59e41a3833e2c841528a5c820f082c53340f386a20d0c1b940d9945603ca018c01f071a3ebc34f86bd02de004c136819f0be600c453d8a1d07fa049471740318d3e185421080250bd6068c15284e10a5e0fec50083e101ae00c452482b905123fcc0f14031808a1a8c30d86a103920cd427281ed099a076c273823704123f94526401382de064c0cf801f071a2ac40188a9f08420fec009869f0c2a0f8406c8faf1489004e0b78193153e041c54580250bd6068c0668a7f057228ac0f1801320be0932118cfe1019905be083801f071a2bdc551823114e20384565816f1fdd09b6083801f071a09b41598af714e203840b8819885670acc136819f004a01042f9809514f6291419c852f07f607242708369009a2984524804709ca0b2452e803506ae3d32164c36914c2007c1c6839f072629dc5338a6509d20ed41aa42b3803e0e347d7826d14e2067c04a842106d22982136c193033e1c54118836904da108459782a5152909b60cf81930e2a0ff425484ad095e27244ef820b079e2782105c19f041508c60cf8b59054a2a8a105cb47054a2a6a0cfc577004901360268a2a80c700a402181ed00c5064e1ee8b6f17060252012c02504162c2c0c98ac1033e089c517419f804a2a3c0838aed033e2c341528a5701c2007c0b7838c8417009400f838d033e2c3454782a51596295a0c9c025033e2c3454782a514ae041c57682f3003e0e340b885d9032637e4182419f804a041c1788aec820f067c14c8025151e067c077827b020d067e13d80250082295c083c5770be5010600f8faf0719009601281070aea0104105410785de0092020c02505de00945b78107033e08c4020829f095a12bc19e8df314d61084530423183e607ac54f8a0508420da454a4107833e0b7417082cf0bb212b40c98df9118d00961898231004a03847fd4041953e10847e24025862608c4070819f003e0e341368171003e0e3425484ab093a041c2ce8025007a0102136c2a103f22872020cb83153e2ac45498041080a1a520cfc01f071a067c7d78312846309b41598afe833f15d416785e7033e08c416482f18a76154400f85bb071908c61788b6f095a12bc177833d1be637d41188a7114d62984500842102522282118c2f105de0cf46fa82cf16de12b414f8aa3153e3f14118842111410cf6524829f14fd0bc600f838d05e20c4c2dd833d053e0a4c7a18a52867b0bc45228313003e0e342dd82951e862a2a189c31315620a8c5224313853e0a8453d42f1859e179c0cf81d70596007c1c682ef04da0bc41508aff1e222b2c1798b5f044a2b32178c2ef04da007c1c68a8b01c23c440b782f315961c6c51142ef803e3e8c1c642b385422a2a136c29705262ac2105caa3053e29c20ccc03901fd055652481ed140103ce50a8a07142203362108de2812b12ac25685f315f61c5453540318a5e14c40188a9e808314b429783f5153d00c67cb8a8a803f03cc0188577008202540eb8155019a007c23685eb03461764254819309560e9c7d482511bf243dc33282dd15a50256018809503320acc2dc8155019a11b42f581a30bb2064c1d38fa91bf209343328e9515650666018801f0346067c0c98199056615d4081820b04da0b8458342b38aee00c20aac19f06d6064c0aa836f041600c40d1819904da285453881230aee2c1a136c5770462295c0948a00846304940938a0c8417033400f8f7682f703d448c40f3819a007c25484ab01e5055600f810281e723ec4ae847312b5033600f80cd08060fdc079836b0206))))) (q (q (q (ReplayFast.packedGroup 6 0x145c3258243048a184c80488611eaa0cb417282f305fe001c005884308ca150c42d84c9023e418c1f2849d1df9022e0a4831f001e077c3038df9031e06fc13480ab1fce039c10f81230aea134439086dd20620bcc17f885b20c617ac5c781790a9602fc04582f918b902ae007814903be09a400880770156179c0f38de111cd087e007814904d20c7c7f380e70b19077e00786128293003c37a40e78d961c5a068c48b1d2d023e17e810280ab0bcc14584cf2011003e02a825301ce023c1b48109125a029c38186cd0a163abc2da85b9001e0dc485480d10b0210e40de82e703be0c14141821f0be60b32084c31903864464303856d06ae142c2d7904b01a9039e02a808f06d2039c0538db706e242a42978c0b00ca077a073c05517b624b410a83190386446406a84f72095023e02a80ce8117075464c40558212029c04787030a16015417f8e030d2237d46714055811e0424381850b0b6a427402a808b0b7216f42bf8103012202342b680a7001e0844732830505ce077c1418422811f0154084808b014e039c0a482ff19c61a4404782431bea0ce20a4c0550212022c073909d0afa15dc2b6857f011e145c325830502920b9a0efc1df04ce09ac37b41df83be1aea0a4c5df0506150c048808d012e19b410882cd07de430c0bb408f863e0524739408ba13a029c18f81bd0116059404784dd02de3d5431a82e681cf042484e80a7063e0154048808d061e070c2bb856d0456177c32580e70c36008a115c31f06a639ca108d02d07d214fa0efc1db04de36620edc89b088625220a4c4d101a9050e2cc859509b5042602a856d125a0cbc0e18319029204241ce85af06ae064c28d80a91d220f1a084c92d029201542b6808d0212024c2bb82530286162c88b41439f5e050a0a4c09300aa15b4496832f06320c3438d8055125a15b40468109012602440e1825301ce008c0a4868b1bc2050e12c864282130c647f1835281cf01a474e4055a232024c073892d014e134c0a18e73207e39642f285d70c960c14851839d200a0a1c048808d074a0e8c2dc8e7d004636cc2c081df00aa11341f781db0c1216c47fb826703aa04220edc67904d62f9a0a1c92d01ce1c0c053823709a6134403b8fc705ee0bcc285845b074602441d2839d0a623abc25c80f3049e179432586c10e46150c1b88dc502f22e3c2498713028607c40ea8c8e828702dc35d81db1fee191468541099996331c66786ad08a626c2073c92d09a6042401b80c906d201a41b783711e6a039c73985e50bae192c317858081cf029c18f84d309a201dc01180e70a6a0e9c0a1811503cd050e05384d3049e415c2f285d70c9611ac6db85810a9e1272084cedf125a024404681091ce640fc38c87050bbe0c140fd82fb02862f9a084c08d125a0424861861e8213040c49680a719c60bcc269824f0c96175c2f280d3021202dc18782110a9e401c2c08179171e124c1cd83650e2618b4115851f0d5a0f6a389c1fb17cd13761ef84dc8bcf190c38c8123024e0dc45fa42598bce09643958713026d1cae07c80fb1115036e06d81368e4f1934643472389e63ef422d86cd0b6a1602390c4d100ee430c19e458d871a08ac332858c82471c1438c81230c8517c62f285d70b0103b60768dd6842717c410945e39fce178a38fc5b90e370d5c285421589f608522cdc59b12f91c6638c8d29043a334238cc22b20d91c5e01b904306ed094e061825904a61e5217cc84f05aa20c2130c01104c1085617c82148e2b30643a788e28e2703d448141e187be0782382cba304564182380d08b07d902be85180ae8df7013c0f34339863e070c76f833884e309c4135888284d3212c134826b107d1ba628b870d04311b9e22290628dbb181c6fd82e5216a0b22316ccd10c5a316a36bc5ff05911b4605386c3a12a0c3a35dc701129509c642b827112e11abe15f81928d5b332466283b5198d1a8e6f38264862b0c5426d44239032108c6608cee8d43133c10c415582aa1a7e33389b3088626da34ec875088221f20aac155088a11044df4379836a0de234bce2d06191a2e14382fb0b32136a33dc28705f6166c1f6467190d60f3c43a46658a7a2de40938bd088bf117c7d343ad875a2dcc09185b08cc3039c34d4653883a106c6d1464d882610542078da68c8b242c13789248297052c23446439866304227cc4f9032518be2a7830e8423134411b80c3061e0c142ff821107421a642df462d85323612116cbd717a608b461045738ad215cc0c9461f9ce608dc061831f20720c3c18282110995186e33880e70a85098600c811e843f09845f1821f194118562de830e8c13332410e8d248be708dc061831f09e6090c2c442f785ee01f47e345f185ee05ba2f5c52704e2179e60c874f026d17862d785b50325176e0c881a101a5176603d80b48ba3063c762458d98b62efc0928d9a8b13132c285453d8252048c64144dd83ce050431a816e82c317f40b043db89ba0f6c3734001824a1a2c30f80008a6b01dc27e8e350dae0e42298c31f0486132e36681c883b7010c01580610c3a188c326869703b6132c373452f83860342159c2b309b513865578ef483fb13840fe45278a4e03e407d882e8a4f20e407a884485470a7c1518cb88a43165c22a44ef997236d46c044e9981243ac6b544e797ca33c465a44e58322068406844638b2e) (q (ReplayFast.packedGroup 6 0x15dc2be855d063a0fac00c80a3071601fc1a184db08aa066415c81fc88ab0c7481f84ad05990fae2ae8023069a14841c384db07d61d32101c36f06d215dc2be857f05ce0b3c02080590416115479a8ffb1e1e080c26083990c3d115602082e70afe1c3410585770afa0b3c1a68ffb21220da4787836f00b2080e87790ed03aa080a1a6c45520460b22019c019069900b60168033005e2f52322c1d5182501061b880408b6f32bc14f8fc9187d0a8e1518c13054231222d3c5791f92044a276c45703f9132e3268ff6876b133c28542b7857a0822159c2a11a7d010602088c10769069e36b82e680830dbc0204109818616942e1878b0b4e07641738cfa8083001c322836900820eac1da8109076a0ea427f90a906d20194159850d09da412c0d381bd214616dc0aa81030be243bc16786ed1cb90ace1da90a906d2019427f827709ca0acc28484ca84ef030c13b85c3056e207428886ec85670acc2ae868a856719141da90a909ca0acc345c2e7076a0da485480650c8a142c27982d704a50ace1be82cd0afa0bbc1594645876a0eac1d486450b7a142a020cd67196635346ab8d5f1a0601044d343b5800e0ed233cc6790d390f7641f83dd106d19e6221886c8cef181c2ae84ee876b0dbc1da83aa8ca713ec27b8572876b0ed426490f1131e0c3a1dac3a91f920ed456e86530225196661f82a51ad90ed67e483690769193616e82e10ccd0ed61d480770c9a0ed4329c5650ade16dc38d464d878a16f485143b5806243bc7fa81d5195632b41da89cd07aa21aa323c31d0aba0d5a0fec1fd0e1519163818e948c13237479a4035806a182216bc2d703dd190e045841300d918be1b48fce85af0554083903b05c60b5c21f88b68c5b18b47ba88f28c5b11043584433853634ca08bc4390866045c2e446259bba3eca30fc21716fd117e1d5845f0761114e06883b083df07bc229899105b6199a2e1c2b70b4a170c3c5461ba21e186c6a684171aed080e083869f1cba080c1ec90fd21bd186e208840d1a9d04ce0998c128c2f246448a8443112108d611a812f082a35fa307c3d50e3900c642986f310a61bc4018402d97f600b461d4609805e2f722f9c40519610eb66ea90670759082e0058e3a81bf037c0b1820a89df0b948264229845213ba262c0070989133600384cc8bdb001c76a45eb882a194a2f3c0a30da514de00385368bc7001c80743fd8b62191a119c007046507ae0f583fc8b8b06bc6d845b1a13a0032194c007065116860d98fda8b3309e488442ef89da0bba2cacc39194e0a946a3458d879241922b0cd571a3a359c6af81791a05037e0cc80df0415150e84f8dd6811732a46a8822f17f501b60038c13188e08bc5ea4011806e01b400880810bc6022a298c40b0a6115062a0864d0ced15066d18da50836319a29fccab195a32346578179193514d66828d59019a35ca298c4110e4d147e6538c39053234ba275cd5319520a9461d44dd8afe0b2a269c1391e3512a625488cb05c2252a268c2dd05c2233a254c2df05ba2292251cbbb03ee3322217c365085d0b6683886a881d303a40b741ef85b2227a0f5ca2503d607bc542445385c60b5c45a43fd88a6289212dc25b07f9127e769813483fb03bc0fe44938bda0a22237c46b194e2e140f88c8e88d7185c2b081f703ea2e52229cad103d22a32133c4a9093e099a1f4c3df03c90f961f28d4083bb07745b4426d861e09b418343e5977a07dc66643e19f363482162c2c5061d07ce51283e103e607ac50143e1944a282c0f68a8c87b73d7c1f8859a875b189432c43538bee168475a8f3c86733d3c47d42f791be238423888e485b3251c16c893683b7076c4a5427192d222a4221897284df11f423d890084d7301465c82231a4509a66578c3f053e34fa133ccaf1a0207ac69f42598dfa2ea2129cd131a7e33ec69e81791a7508b60038bfb1952088c68a422b88de249a10fc0071d26323210ec4e303da328a0efc00716c505e62758071076a183c7e540af800e02ba007c00f094607e40f985c51739052627d81928247001c5138ae7045e2a12057c0af1aa1047e0038b9e81ff001c55d8ae7044a2a1203bca7d00ed02be0038d168157001c35b4077800e2aec7998a26801f001c6898d45044e2fe2003c00f000e1bd430980ff01560b9405783030206001c00786130dea03fc05582e50afe0cb405783e100ee0c0c42185bd024609a2055c0ff001e001c30982690dea181c00683311bf201dc0c781bf049a210c2f2864b214616e42de858106e20dac07a90630206420405583ad08fa0a842a089f481ff003c003861304d213cc7de85bd05fe0c0c32e8e350432210c00480190dde03fc03b811f02474064831411f86d60ea2073c1b1109101ce0398fe6815730bc10e8c14811700dc70580e6802701f482a4007801e001c0ef8269011615fc60580131ba2049411680ab1f5e402a055c08b000e15fc605800f04d21b9c03b4013801e077c04582e5065a15b4003814917b609a418f8df520ae082c009822d001203d41a9884305fa1ba2045c14903be001c0078331180e022c1b88dd103f60d946048f35017e214a045c1df066201dc003800f04d21b9c6054077801e09c2003c00f02920c7c045857f208e001c13f864303be0cb438b8705024a09a2003c00f208e15fc2b68577063e003403b84d101aa) (ReplayFast.packedGroup 6 0x7cc0cc800703aa0b7416982e1119622c43a388cd0dae1344282826503d6109c08e80a704d907ae0f5819884cb233441a8cb703720f542c4830f1e822fb4464424b800e37b434086db064a12cc7a240ed8496109c6eb80ed1baa150c71585170286069212dcdbb20b20192129c56f0aca072417885508457226417e88888447001c66b421f9baa36ec82c843483df07bc2f1420b800e141429241ef8b96095a0e8c0070a0a095c71185248383001c6a04199800e3c0a0c8c2971949062e0c582d51ea1062e49e8505127d05f600388a9114e229444e889b0a0a06ec28790d082f319a41e24151818a11ec1154015802a0bda08bc5310a8100562218014822b10840a840ff83160326064888507a62762064c3cf07aa21ba034c9f7088223d201bc44d1e1d00b6035870f071d008e1e789c4803727b470689e2802b278c23889dc802300b41b4837106de00dc02c8023002207440e7801b002a001c33186cb019203fc2b785770aca37e416c871f00d202bc13f8413185a304c1128c4681ff074c0fe40c982da2baa034c0c30fc61e1c405825b0f91008e18c831f144a2adc4968add15ae2aec07f8179073a2b62008c02d06de008c0648010804700b41b48371006e3a6c0c880230ade15dc2b28df90332045c00c8115213637d4003809302fa01a406f84db0d320a1c183417d803240c40a181a509ee1a64187406984a60b5c2b04023805a064401b819900d205f4046802301d2001c0fe41a3843e34120ccc02d06de00420c8c197018e0dda0bec0c7019205f20b2c16902ca05ba0c5c88713fa0f444ed417d82da0ef208bc069005a00dc25740e981ca03a2084c4431305041644b82d111350366170882281a30d5c2d5850a80d718b472e404998760ffc620404185e62dfa017c2e105ba0b4c458402d800e00b45fe802f00d635aa017c02f072a0102017c007009200b40208bfd005e390410b8476805f00b401785b71a7d01ae1178cae805f00b42d3802d1a9232bc2718bfd005e01246b383490d1a18341b48d5505ca15dc0358df51a0234cc0668de71ac9012600380d1005a32bc5fe8049005a32bc5fe82231a360a8422d8d6c81a300b46a48caf09c634fc173855d17fa00bc56e80410afe15f42bb80df0cbe0d2c346860d00d634cc0268d011ace0da46aa80cd213e3592035c29b1ad901261178d6a805b0dbc1b8802c806716e4253402d800e00cc01680410092066400683691e6a181c6fc82170316063c0df83cb0cd217c43528696809300cc01691190066132418c802d00820034386820b00620da402483b11f92080c2e486070aca05f406f84db0a76239c28f82d305c2193460588b7087e22ea024c00d09e20e64886860709b61b346fc85810b2614e40c58466806700cc02483691e6a24b2024c0d1009200cc05490a90a56139481a901f037a39dc016804100d60e0c1c083b106d23cd406c8e950212302a06cc6990939034602084f1009200cc016843100d717c43174033800e012485484e5005a0104034806b1b6e034425f836900ca00cc2b7856501be045c60540338082034401984fd16fd00ce024802d00d6034425f80d9020a00cc08141178b86136c16b8b7f00fe0dfa06ccdb721de132a068c0491b6e42a4016804109fe13c4068839906d2019406c819104ee14da06cc61b099503466a08d39194e138c4d386930d8a1ad47d3839908a2350c259840b01b212142ce9072809300b406883b3038201241b48f351d2a068c60581171f923a6c0c6837d0c8607ba08bc02d01a2070402483691e6a3a5460583b303460034020838307621b3426d8fc9040614ec08b90ad05ad07ae16e815480930344016804109e200340c883b303820da479a8e950346082c386800d095617c41e58197031e012415141a39a72329c69d8cfb0c4a269a0c8c6990a150346309820b0e1a010413281a31f92263c1d88e9b0c0a0344245819109ea15241a684ec83471c34006802d008200c40f58fc90a42080c2b2856f034a037c0d1864b0a76147c17082dd106a23341e988c284cb01041cc8a6f00821c341cc910d09e20034016826509b60f5c34c84291ebe0c22132c61b09963f242ca4203854616520e0c3691e6a2172016c007005a080c29783190386010430390971c82085c2bf80a3008207041ca8b7e838342a481a901f0aee15b406f904b0722035423085970c361fda06fc4f509f100b61019097000e082c10182e5008209941d986091ed607042bc836d06ce113406f838107de36bc09b802d16f607f4275828906920bf4346860d050a03d461e8fb318490a1648d884507aa24620e0c20305ca09943048f6b041601047e4857706d20dbc5bd81fd005a0a246f3838309d60d24346860d050a43b429a821703810a1617f850a84cb15fc10182e51f9215dc1b4836f21de07f409b8ff51bce099487686790e1e1c720ccc0a90a5d037e1058319033206fc06f4203800e0b9c10190a90b4a01ac03483690aba0a12101c36905ce15fc1b7857704060b3c020870d07d60d0c79a8fc921de24bc4a3895f113e21542888f29036608140e086ec87d70da4386885d1e6a0d0a1c5c95d12be0f5442a43438062113c30284c109160d32101c00706d20b9c2ae8203215201a403585a5050b0d0c7e78f35070a19a474a8023050a0b321a1c04105ce42a42d2806b00d2))) (q (ReplayFast.packedGroup 6 0xa2213bc3c5078e175c13b42af96da090e1528b80846b090c0f2412f846a04bc6bd841b1aed096e1e4906504b50aa661282a5191907365d780bb180101165d58caf1aaa35a46998d5d17fa3594014804503990a8e26085d109850a5e18d8288851b063c6e642879972341c0f68bb284ef063c263427183e207a45c4426f80561a52123cf7906be091c249426d84de08fa124c4bd049109966a58d530802353a12ed0a70806440a12dc3c70162079212bc3f71a9502b605686f884a3104434a424b8c6a0b3211fc33912b908ae49484751245088e14590af06bd084e2ee85e50bd20c52105c919010e21d20fdc48111f907e666b8850835b01ec0d641f5801641120f9d053042507ae070831283b717dc1f04149956e052480441d18b220c120e4c1ab107906e60dc81af105d0416360802e81b307d40fd8b88805f00bc06c400f801e0cc419d40219a4e041401041c18c0216f4260419d81d20a320ccc51b032500866a080211885062e6578bab03f234fa0c1c091095d05f61a0846f08d62df2059c519016609420afccb503f22eba0a6ce0d11d90416094812716d903b65d88b81045e2d9202fc02b00bd02968328372811f16346f94063800e3482007c08f00c60f0400780a501b2157483880ed0ade04142a781c90d32195c0af410587821c6c0a6800705be25340be894e81db003c04780a501b2018c0ac85f10dae03b206cc0d9020903b6076814d914a226c4549069044503b616f894d1296253c2828379128d029604780630782001c0078607014a159407683030206053439e88a5114e222444f81c9225e1a9444e414d8aca0f041c6829f05262ddc627871f0a7a074c0a682250d3213dc61840ed801e018c04780a50aca181c1e080070e3603b445388a902fb14146bc40ed87821594303871b01da41c4129856520e20f04303871b11ce14ec26d815f89ee09fa0a6c3c104a503b60c58ced0cca0a4c3538d8a814b181c1e081590be216041648559014a0c0c17f835f0206108a052c007031636b428582af09e2029445288a7115207ac841846d08e2057c45140a585aa24ec49e83cd126a060c1e482f90b8e24aa047c1c100c7003c031808f014a03b444d82d1112e0c740a640ed81b20b7c18e80ed03b502960ac85f1014a226c16888970dae05f487d8106814b036409482df03b625344a590fb128a0f3c5e682a11711023e303831900c6001c007808f060608fc2b2854f020e213407680a50e7a095c45240a585aa24dc222893a811f181c18c8063001e023c2a285650e36066445288a71152041c0ce83d5079e20c4052889c833b14140e884070b0e08aa0ccc129029a062c3328b8d0d4e0a4c5db414d81da041a047c60702b217c42c082c90ab2156c3c582710d9a023c45288a703d6082c37586e30daa1b6c75f8f3711122fb4451408f85aa24ec221893880c70664003800f011e018c0f98107109a0674222873d1136053444e86a50a6506764a38787029a162c4a886a507ce06740d241f380c6023c0cc8545001e07cc453889b049622a20f9c00f109a023c22280630332003c4b084450a8a092c4a34063811e06642b28007001e0c640f9873d114e018c2a7830304af1a640e4889f111207ac286847d1d6d018e00781f3114e0c6404781990ade1594454871b0a0a33445df8107083e03b412d8d0d00c6188435e84471e16446441841f38632023c0cc856f0aca003c222825706061e1c08188fb0d3207241c680f506ae13dc0f98c2e84af003c4268319033215942b7871b011e111400789610a0a2efc0928c5b1f5e36742598d94811f06642a28007001e22944b8808f129606cc86f86830cd6095c4b9810712ba03e4154827b1bae24ec80a89410602040c61c42578366001c28283530b961bb2047c00f0f2222940cc856f0aca0c6404783030d3207244ae810306ae13dc07c838d174207ce1128c5a811f0c640078971114a06642b785650e3625cc2828bbf024a316c08380ed0d4e24ec6c2827d011e25020ccc00f0332181c11f41eb87aa0f3c418889d0706060a0ccc4ab0be2003c0cc873d114a229c44d85fd037607ac45481f30391066600781990bfe08fe2c081f38ab6041a0ccc00f033206d4222884d0be2251c26c8007029a07ac138853312ad07ae0038ded0d0a1b7c34086db0a0a082c37684b31dd50666003894b12e225cc0d990df0a0a1a0437686db0b96095c2a5895c801f003c00383e5175a07e465941838cd20c9a007c1f30aca07ac18c8199000e0b4c170800f0b5222ec45e81830a9e0c0c0e486690c9a223489788b2830722f40ea86070632001c38d8265117d003e0cc82e103aa07cc0f58319000e03b400783030c9a040c47383f10265003e0c185650c0e0c64003871b04da239c29d84db0c9619a427b823f11e623dc45688d90142003c41f81b907a209746fc81bf1129003e0c183190386394c1f4837d0cda003a11fc607000e09dc47a88af11b617e41e78df70dc2382411f81d709dd09de0ea800704c909b618c818304a507ce0f58607033205642f885810c0e0b242d4855909b60b4c17088bb117a07cc181888d223220cc737846d0a12445a0f9c2d30c0e0b2417088bd000e22fc2829119106606e41ea86751e8211b445c838702bd07ae0f581f303320b7416982e1116203b40aa42658a0a32da0f5c5f102b2) (q (ReplayFast.packedGroup 6 0x17f4053909500b2246a08cc1bb0366238203bc577001d007e08c801f125e181c0e18155000e07546fd82fd12ee01dc11c897882ab0464333890301ea040c49780070c89053e10d81e6819708ec01c803b0195046600f81c30022380200fc0c312f6029c4dc866705da242480b830f060a164475789b7003e0a4428c91150dae05546dc899121ee0b5408c401f937226dc2fc85910bfe199c00f89b5029e064c36b855b13220554828414f829e16442ff85170d32123c04b8f5f06ae062a153c007054d0be61528d8080eb03d409d808700e9088e2418a8909d101de03b822285a301dc16842bb80ee0aea11dc077047506b603b81ac85ef01dc19d423f80ee08fa06fc07701bd078603b81e085e301dc18d405f80ee017a074c07701d109c603b8270852f01dc14b407d80ee01f2177c07705ed07ae03b81ea850701dc1f4425380ee094a068c07701a1059603b816484ff01dc2f0421b80ee0f7a106c07705dd035603b80d4834b01dc0d2419f80ee067a06ec07701b9064e03b819282df01dc0b741c9827607220a8c9e713de26e4106891a818b05447a480c51fa227a20bfc419043502d603b8f81016a08ea098c07706a9016607a8fd9026205fc02c8cd300e909be08885fd08863f6210bcf35042e0d0a10dc41706a506ae008902a803b054c16f80f5093e0072096c1ab026a18f431f86330c4e09bc09641a3807a00ec1d840c7810e23fa051c28309b5018602382f08003000405380c701520914051821b00ee0be419e400180ee031c08f8489000e029c0c78197016e0fa4015804300020d8c26683970a7e00a40f680610c3a18347e58d19044a3582000c077018e047c053818f032e0fa405b80af06560c64000857f04fd000603b80a7031e065c1f48007016e0004081831e8057001c0d14001800204942098007005607540218c8c863f304c10e8c248633001c007817d06ca33fc85c904109c632da14cc547203901be19b806f0c2101de03b82990022176a14cc31f0632217203bc077149e0a647c88ae9054a2a1214ccacf05322a1203bca9700ed02b605683c685b715042f58117083236aa111c28905ea088c072901e84030b6c0ec820086fb07541c543358a763f0a108c4cf042106860d0833484eb06cc13a437784363a62115c47b06ed035e2f280d6835306bc0d4404f809e08aa1bcc0110bcd00b6258802c802b12c400a421189ae0842169c5b105a5091e7bd824680e72a5c039433d867a003a193c381064d0dde0da84450f3d0dc601e8dc486cf004470b4357800e066422d83570cba040c1afc2f303f90d5e1768f2d033107ce2798a7d03e504ae0d986b302550d5619e80d5001d0ce6149833886a7001c62442d18a720b4212bc35304ae35321a9c3ff081635ba1a6c4691c7d0d2e1d180708693001c2738c01045e35f21a3c25107e10d161a28419082635da1a2cc430816311219ac07b06690ba623682e912d90d0e1e28245078d0aee2bd856b0e35098628783cf0e1106b613081ac81af175415d80d68683010c05b90b886773cc485185728673001c69b432b81260662136c3d9065503060db80c084cb40240098174848309941368240866b32f412281928517379c7af8f1482370a2c08d4219843237fa13ac27505c60caa199c011001d0cc62369110864b112c264428d85ca109a08dc44906b2046c14683ca85170d642eb85e508923e320ccc011019d0066144828b00321a8206fc0df033108fe177850a839b073411f431d891a3d6a0f0cdbb03c2065403242bf978a354202fc2bf00bd0c6e78285190d5d0c560498102858b0ae4162431387462f1a168c42b0cc109c617982d0843309c45cc407d80fa194c10c42fb874204ba17cc89301a90a4614889b6852f146c2f04291935e0f3c4dc41d183a216fa0cec213087503a6074819c80bf3ce40c9402b80560d1c02f41c988e617b20cec19d215e035a068c5dd0ba603420d4c1a90391029674a80a484df0614060425988ca2dfa0f4c2590dfa2e1c0f48b9684a33c3c35141c18382090e26490f1061d08865b682431765072e1ac817881af0a5c22b4071802215f42b685770afe0034038859d01ae184c28484db0a5a072c11083c115d23e2412841cb8afe15dc2b6857d00e200342c580d70c26142426d83730a5a258c2ce81930396186c14882e107160efc12d81d504b22e041378cb8852335b46a4826f1755072e2be857f0aee15b40388f9d01ae184c2bb8b7b001a15fc2b6857d00e216748778f7305de136c4b1852d09d60d14089869307161b1c0ea854d1971035e006857f0aee15b42be80710b160c640c9896306e64264172800721de044c17081fd07860cb417f849280e3142c1da871b1f7a13c43238319063e0c6c5128221078221740e5833315d2282455d8ad90086137c01580710d1a182c06b8291159e0a6c54242f786ae136a136c41707fe35d20fdc10303f9062e84f82fa81b3062c06c84a2839b09b40fd8972817b02f40e642419ae210146bf422b84821762045c0070115045e21e811682470fc411540b181623b62031c5f700c501de03b8122848b13dc12242f1866a0d52115c0eb0cf5054655c815104550b867fa860f0ce10b667e68fc6817f13c428540bd817e02f45b342d78552341a0dcc1b503710916122905285a712f4325824c8427175410942d181d2) (ReplayFast.packedGroup 6 0x410c823816f03fa0394074828905e60922082c32d16fe09c411d81fc81fb004410c832d01a613240ee834f03d21044170407d802205f2029c011000e181c029804b001e15d4082820280a7001c196805305fa01f4082857703f901f617a814e80a70cb40038607048e041c08481fd065a1bec01a81e700a6086c03e82f701f904263038007065a041c0b1814e820f091c0e7830d03c607ec2b480370a9e192a082ccfd03cd03f60b28b7e81db04e4103823c8197040c0de80ca81bf0d1461d840f1a9903760038d81044a348a062c0fd19620a541fa8ca48187411c27440bd870e118a055c00701d9025e0fb81f1181d00be0178077802201da017c5ad0b6600bc16485bb0b720dac29d81d30cd2192c6fe402f948e0bfc17985b9005e15e4055408381be0e9a03dc2370186192a01ac01100f6003c2bb803480f715d401a401f803e0a0a001c0031de50196001818880c3000c32440378b6616b40c9403580ca020c1818097006a0c040b6816702c616d413f81eb006e00440b7800f085a01847e38437058606b2030c6b5049a0a0c0824037860200d404180650b6a07ac0b680970606066c03080370d69018603d8fc6806b019404b800701060cac006830309321674180816d02ce05c406280dd0022003c21e8f9305b21ad4030822d095200d432b852d0d2a120c20b80bd02be07e2062c08302c6059c0b685df0bae179404b83030336091408386b5059600ba04bc0830606025c2f285d70bbe0c040b6816702e2058c062819b020e09140cd85e505ce0b340708fb91a1e14b403080070b3a3e4c1168241006a1a52083c20905050316041816700ca0cac06e8f9300e1025e0328303012e0b9a041c0070406001c18182e7010a15fc003832b093203140c7816b02d204bc041807102260d8c1ca8106810717fc80385bf01062dfa062c56d018a17fc195800d0212162c2df819302e60962084c3030afe17fc173800706020cac24c85bd0c8e0d2c097807104ca05d42418363072a065c083c3c705c103162ff832b032a063403285bd0b5e05d4189807080cb17fc195800d0b16019204ec0070405025e2d786d6810b07f415c82028107177410a81a1049d019624d85be8093097402490a680c3001c135405b822e150416d817f1901000e0038002806f1024017401f941e0ada002c007000a19344974005802a217c00f8987018a001448188ab02061bfa002c03708da00144bd81bf003e261c17e830312f2262c2388985000a25ec6fd897705163c3201bc01f130e00144bd801510be0c0c4c58da11311007e002909712f50016002801510be22ac0d883230d0e0cc445584d51206113c3208a6f09160f8c4c240059156005442f898703620c8c34286df000a13fc00f8983006e25fc1308988806f041c2ad801510be030c4c480370b32262c28685ff0b16064a00fc8ab002a217c08884430c6e24ba002c8ab002a217c0d883230d0e1b5408385070212005442f88ab03620c8c34386d5020e141c04b846d0d0a1b7c33e86290cfe030c2ad8005003e262401b898b0bfe16442df86a5032500de2f1850d0a65007e226810708da17f42508311002a217c45581b112fe02747688deb0e0e020409089030c32007c01b8065130a0d4422c83b6803f005442f81070bfa25fc04e8707120606340cd9027034608ea002c01510be22ac0d883230d0e1b540838507012e128433e86290c821a0c335867f06220c843d487ad12f2007c0a9806112fe02747688deb0106021402d81210c3204f409f80050d92160c2434061889a156c00a885f115606c419186830cde1ea41d990fb1bde0d644bb89890216094413e8d35056a0ac469885030a0215542a98060820f005442f80c587aa262204bc01510be3a844c4403797da005442f80c3089a409403283e70d1e0d444bf83af06ea0eda00fc979064222ac00a885f0186240c13780f50e4a134c4c1898508da156c184858f0bfe445c0c985450d4a40544bf897713120eec1a88036802f05ec4704015803e0054497801712be227c4ae81b3000e39e434386d50d0a1b7c2fd809712a23fdc2878528812f029c84a88fb12ba445474181070eaa256a00bc01506ce24ba00ac01f064236dc00b80150da2261a00ac01f002a054c00b8321061d005600b801f02aa031408c80a7012e005208cc98b12fe141413040c5802e0554008801f0152031481b8902818b08e46db81190bf644540ff80c4847317ec13a832911c9031634386d50976029c84a8e83018907fe1958616802b029c0ff8239000e0a4488a8e6d21ae0c9c00a429184c20cac4874239814e143428c80970e1207fe28290951239025e1e79095121d005e0aa801101860cac00b858b026207fc1e7809712061464487409782aa005c0ff83cf0022030c2c581310a1a17fc00f8db70232001c73d90d10d0e13fc3208239115625fc35280970e4a261211cc5ff0c9614642a788d10e4a025c4e541ff8656040c6db800711c224640ea8728802f004406180170b1604c200bc155003e36dc16e8119000e143400b418b8002034a0aacdb7003e030c4c48155014e0c84361415593d6029c0088007064205544cc9095031610f4173800e8317238c08782e30bfa306414c415591c60b8c00389eb1bda1a0c32a8155087a01ac2c586d70a2e158c0ea81d703fd055647182e313d6)))) (q (q (ReplayFast.packedGroup 6 0x40c38a80c1087a000c146899903c2076461540c182061c542268c8080b30144008881108da12cc25a805b00b2024e0e180ce80b701440de90950126051c5f6837903360ec402d864f06c2067202cc9b911c6246c16f8058817321dc02e82e304e606dc06089eb1bda1a0c34386550c5202e407d80e70c6d03ee43b805d087a01ac87d91151332080400240e785c621dc13980c1036e01744f58ded0d0e18a405c810b02220f9c4f040c189aa246c07382e310ee09cc0db80c10c4e1a1419140c190ee09cc02e80c1030a0482073c08710ed02e643b89cf05c237aa038c10700e200e2058c05305cd01c60288071000e0dac1b1823f073e15dc05882e1006a02e206fc1a90372039a063c1030a4e01f203cc079216d007e19982e500a21324038839f000e014c004838b003e00d42dc80b9820604ba00fc01f05ee04ba052c0350b72040c04e4099868a037c6a740038006229c4af8099127a043c16a90a512e202944a680fb11fe125c052894d0006229c4af8099127a043c16a90a50dde25c2052c003114e257c04c893d021e0b54852897101f20c842fb80c70b420b9c47f843d00fa05c47ae409992be229c00180a5129a031c47f8099089e02e2063c2df0a9603e479e86830cd60aac34386410902061c1178ee08173026430288a7000602944a68f3d0d021b6c4af854b1eba0c7417440a58132071c6fd409992e2229c001895f04561b643448f3d129a1b3c31d80a510b2045c04c894305fa23fa04cc481010e3b82001c975006a229c4af88ff000625341fd896312e1000e4ba803511fe257c07d897108fa213445380f7014a21640d882ff1286001c0638139022602640ae812d096e170431c80b9127a0b942ae800281f73a1c377897512be12040a980a510b2031c07d81350c721afc245896d1cbe0c944b340a5814a2534053c1c30022014406740a592be029c0528970814f229c16f80a708fa0cac47f40a7914e11146cf40a592be071430288a7098e387c0038e8d091623fc4ba896d02760452051c13d1d8101c6028807080b70d3c094868e80a303f42bb80fd047e06ac07e80110b5e15b406a857f0b7a08341b9805b006a02947eb805121560b9c18282cd0b4a028a02dc237014e005484a810300b503f609885b901fa0272098c01121463cc4098413f90ea21142398872822706d425d86ab09a502562e985d7002204c2039c0bf078a145428580b100e200d400383c7031e16f413b81971cce066c04a8073040502c61ca80b107920f1c1e28217031e175c00390a3073e131c1b5839503ca00d4081812f02260df429f413d9772117209bc381030104ce4f589cd1c2626da095c363070904a62af821082430b7c0954097812e381208cc19b05a1045e2a58f08822b3b0476984a4821306bc23f8505054e172c46240cf8316033a083c44f0381041618380350609040600390e481db095c6b88d7707f2353a070c4f709f60352069c33f01a6064465c40d993d609e44db40c39f5e0ec2056ce49001a02b205ac5ff0e22064a04ac3a9075616f424e408f9c1219cc0764045810a0b5a01cc007001100ce1b7800e801300241348009016a30fa014c035020500260048d670066359401483f907ee00e46a44029995e00a46b480451a7e0a841498d6d066a34ca022c045002200cc0048373011e352465784e31756340410c80431f0e02dc061408f8012087c2178e0f011e0efc04a85f4808b00a401ccd69073e0e842744029808a15dc0228caf005235240048d671a7e00e45d5812905263d846998d0103a6038429d86a714ea0b040ef856f05dd00e669f80450066359465780091ace00e41498d3301c214ec3538a7505a60ab474a83691a02099c08a8d54808b32bc6b682b31ada32bc219802901c2377c27480e11bbe0664038402988da00a401e803307460dbc1ca83631f1e0112014c03d006635940048d67020235b41b783631aaa00a47b88104805332bc5d580290012359c35c86230aee34fc06c85ce820315142fa80e11bbe13a2019ccaf006634fc15082931ada34cc29c802f0aa100ce0198caf0aee35b46b5829b044a34cc1fa8d1a806700cc071801f006a040403880111b66033a080c01f006a0dc2019cd3f195e0a840198d6c801304046578659020217d46f0822300123e3a082cf8f1a6504062bc8100818701c4061410184d234fc6578293054234cc6b680e10a76377c7bf84e8816b15dc0808d6c803f03f4038803d1f1e03f40068071007a04147988f81020605041ca8fcd076a05e47de8167028a02d4197801f07f9041607e836300e103f618a819881d717e425d8e5b0a4503a61b7836b001d02560e78252808f124404a859a804f011c118802681cb03ac84740d385420ce205dc3d313a101f60038c3880a7014c05d80d300fa00040cc407d80a602ec069807d000e181c2b681a10afe15dc190801103ba0a1c5bf811f208e381470384150ccd034e008807d000e181c2b681a1047e0834069807106c60e540ea853e81a702a470182968177014c008807d0afe15dc00380bb0c1203a407280091db60cb40699047007a01c45bf40e9865a08ec072c01103ba0a1c15481fd055e07b46f38e07026604da05dc01100a601f410c857f09920cb406981dd000e15dc143860703aa2e0407e80e517ba041405d823f07ba00d40cf8e0681cb) (q (ReplayFast.packedGroup 6 0x340118005010e012c00d8c0117f6105c2dc8c04803700d4050801e800b003400d80070009003600680238b7a001c01980350b720bac0478008801b01c4003800d0b72018200fc5b921a900360038005008e000421e84ff035e001c0028015004616f4019803500b200ac01c8cd707520e0405140058b7a00cc01a85b905d500060038009006600140468001001a007c0b890ee803f00d41da8a40801b00d41da80ed0c36026407280d100d20d32000c009000a0234019800d073a0e9404b80ed0c3602641f980d100760002006c009000a007c046861500660ea430d85b9017d001600f8009006613fc006805b01da005400283d5005606ec02885450b72142c01b809f03b61614016405180e2014202dc0710b7a0e641da80a500b60f12006c01f001a16f41cc83b507920294299865107da1a6c0c7819b092207cc091830a801b01c4006805180a201cc02dc369001d003606885b90a1614e4278800d0e0100c679a803080030004032400d801a016a052c00d0cad0016000800480f3003403c404b8002012a023c001008d014600680508147000409f4073800201ca050c00109c1027e00680bc809f0004027409b801a084a04bc00103e902560008fa0812700040644091800203fa047c0010509023600082e0811300340a14031800200c203ac0010a4d01ae00082c680d300341eb4063801a162a02fc00d2135015e00686688087000441f403f8002210201cc00110d500de0008878805b0004439402b8002219a00dc00110e900360068001865601ac0538305061e16440d382e70aba004485585a51dbe0664048808d003600ac125828103061374000835b00ad00ae86182c48003040c03580a705ce004485580011b6e01c401c824b03ba3e541f8802d023e005c04b401b8bfe164403582e70aba004485585a5089a10e400d807500d605dc02f86e4803701ac04482f10759000605380391b6e000c0cc802b00d601c400088f900d2006c00380111dbe00dc1cb83a109723fdc07b903d0196311201bc06b0332001c00d8db7005600e40018071000223e40348011016e03d40658105182630ec6238b6d00c6164410e8225007e069c6128235185900ae00d8199000e01ac0468071002202a401b839b074203cc12d811f015e00ac2dd8faf16f6010a01bc0112156006c035807105ce16942ae85ff006e0742044c0111dbe3a2200dcdb7111e06640038089000602040358071059e00e44b98901129e13641e78001039237b44ab896f0d0e434c36a8359039a006c25d4089814e097a03ac35d030501be80484f7029101ae0cc8011001e15d4003806080d3000c01c889d079e2292033c28704420a9404b4043816e010c1a082bf1f0d0196006814b1d163e8202ec071014900ce1b580710065005e02e801680c7311c5b690b91875006e00d8069088a0532028c5ff00a101861018de101a5017607c90be80b7133c1c181ca80a743d4609401d80da02ac0928c0a800b001401a804a800b011c4db801d13da26a443a801504aa141400282631dfe2732025c01510ea011c00e89a91232036410589b71cf61a1c320813910ea06dc0ab80f511c100de3528036803b238400a8047136e21d40db80d905be014c00285110136007401a89ed0a0a1bb200ec5fb10ea246410587070096007430789e508da39fa029c047136e21d447082df0266146472c80530aba083c04a8cbd0325014e02389b711c20b7c02989df222a011c099887480a723844cb810f002a011c4db85fb10ea036416f826d0d0a1b7c34086db0cb61a0c337867f0aae3c047ab81d700b6014c48c812100ba2572029c27b136e17ec188830113da01844f280530b3501862c280610a1e27340598053840a07bc282805280b7005443a8f050c1d014e14d823280970b7c03a4047a12e012c029805b02060c84333891901ea011c4ae4053802a425c19086670096037c43a884500c621e4032887100a6042408e83e705c1019623f83210cce110c2e286cf0db6019c00385050b9603aa031c04b0206001c029867711ce075c017804480a70c84333886305aa031c0588854809706fc029804b00b7001c00a805987aa0022025d09712ba181c02582e50161014e6fd805310a9011e003804680a317c42c08159016a391a023c05d00222db200ac03911c6011c00a89b90172000a023d0970006005443b88e300ba001c00882e1008e2e9c17289990c1200140f1828e808f19340014015814e016401a805900b60c1c2488015046e011c7af805107e1016618789b900b600540038eaf0b1e123c4f583891ce219fc7048063139e04044d5805100b1018e2478e7f0609016e00389b911c6279c195891b00b63abc4f58e710d0e1904392405b93ce246c09d89b9002a001c47181b3062e203c4f7815100c6028c23c80890d0e19fc55486411c12089c0ad8ec901e201bc086809f00c9016600a8237000e01641bb83da80b326e4236848b13d601ac66b4051814e014400880592176030202cc015000e26e40288375026e273c050851308da039c4f58059077239c2028c05b0922123c028405b800e029c4dc8015026e273c050881100b6039c73e891b13d626ac738808f0cfd0146028801101260c3a060c0111022016c06089b901ce033c4f540e788920dea067c91b11c6334c0b040c19022016c00a82370386) (ReplayFast.packedGroup 5 0x5c00a85050a3a00c401b85cd13da1354808811b123a27a44f1813b0c610066003836b21d900460088001156a001c00f800f0032000c08f8125002d0066003800d00022ad4070835f20110036003801f001e00440008ab50aea15dc01080168007001c0294001800615d40004003801e000c00c8001008e00ac0068228803300042bf8b7f000e3e64069400d80da107404540018002000c003801f001e022c5bf8c0b001a12fc00c8bdd003a01b409380c5010e00fc2828042803b000c0614019801a12fc14f806d000e007c117829305422fdc0118228801b15dc1148007003e006400e8007045e003200ec019000e00946524019800600440078b7f00323e641fa801d01b500961148025053a3ebc03640258762000e0748b7f001e000c1b182bd042e038479c804f002603540b78089065a0c1a001c00f000e007c00880e901562dfc1b182170aee0dac1148025045e2fac0f68003000e002400f85050486024a012c007191a2f740048b7f003e085c6558025195a187c1c983490b3e02441b582a2802f23942828014801f001c01480ef001e00b40148035001e1c5403a800700120f5400b8e870c0212540e84029806a040c014800700fa00cc6098293005e30da019c09d005300d400380710052007c2bb8033012e304c0fe822501ae30b47ca82f30c0601ba019c07100d900c600a80bb006d00b60388202804f080c2bf820300e232e40fe80271aa60d4c6bd90ef005a2ecc0928f61045203740228054805b43bc6a9804d1a0e17bc346860d06d235ec6ad80cd068e35d2013c35303fa080c65c8071006600b46028397074200e40188d0706de2ecc1b1836b1ab609446bd8027084a35d2018c009040607f4707808506d629bc01881e2807300241b7806706d6096c537812f011900b61178cb88057001c55a8005003e0d941b58575005632e45ee8227193600245ee8ca9003e32ac2d18cad09fa01fc10b845308be17cc046402b803e08bc2ba82290542275c00c8f46804701047d24019956a2dfc020810505ca006200fc01f0056008c55a83b080473ebc015401f80563ebc1b58d7d14de00241b1802b06d635e4016801f011a008c2068d80803f038c1b1836b007a02b41c083830256007c57e402d9af200242598d591ae60fdc21089df10f60232015c02b196e00b46234033988e00ac016c57705f100ae65b8c47053e3512011c57500ed007e04d805e801f15dc2ba800f006a16ec00f800506da0ec404b809500f1007e2dd854f0bfe000400f85e50bbe015c03d836f0105007e03181a48037063408c400d85362fda002c05d026100060e080010576001c01a80330b7a))) (q (ReplayFast.packedGroup 2 0x3c00a8001073605cc8358097061a425c226849d1f163a8a00ac0110002002455a800f000e0264877839b02e641ac186862b094e3a8a008c00100122ad4003801100ee0bea008c43d0aea0062006c00100122ad4003801f0006131420c80ae80130004003800d00c2001c004801100020b3c040801f001e) (q (ReplayFast.packedGroup 1 0x440058daf004e07f427583f5083a000a005c015002200040048ab5001e001c2a485670ae2005c024800d003611340d0801302de3e2c005806a802f) (ReplayFast.packedGroup 0 0x50002001c00f8009156a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21924 : (runProg 6 (evenMask 217) (s21924,get4 s21924 0) p21924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h116 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2693 100) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4636,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z995 u52 52),Z5960,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2142,(R Z6955 u88 88),Z2142,Z2142⟩,(R u127 Z3293 127)⟩,⟨⟨Z247,Z4897,Z247,Z247⟩,⟨Z1273,(R Z6174 u82 82),Z1273,Z1273⟩,⟨Z2367,Z7163,Z2367,Z2367⟩,Z3615⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5072 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1536 94),Z6455,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u22 Z2757 22),(R (R Z7313 u88 88) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3876⟩,⟨⟨(R u15 Z732 15),Z5484,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1899 102),(R (R Z6750 u82 82) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u124 Z3120 124),(R Z7566 u88 88),(R u124 Z3120 124),(R u124 Z3120 124)⟩,(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1080 22),(R Z6034 u82 82),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2191,(R Z7051 u82 82),Z2191,Z2191⟩,Z3355⟩,⟨⟨(R u15 Z320 15),(R (R Z4931 u76 76) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1303 26),(R Z6214 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7197 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3649⟩,⟨⟨Z574,Z5179,Z574,Z574⟩,⟨Z1606,Z6568,Z1606,Z1606⟩,⟨(R Z2880 u52 52),(R Z7409 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z4004⟩,⟨⟨(R u79 Z754 79),(R Z5656 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1968 102),Z6781,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3199 u30 30),Z7758,(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4750 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z6098,Z1167,Z1167⟩,⟨Z2246,(R Z7089 u88 88),Z2246,Z2246⟩,Z3456⟩,⟨⟨Z374,(R (R Z4995 u76 76) u106 106),Z374,Z374⟩,⟨Z1382,Z6304,Z1382,Z1382⟩,⟨(R Z2501 u104 104),(R Z7222 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3735⟩,⟨⟨(R u79 Z645 79),(R Z5254 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6636 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2958 113),(R Z7507 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u79 Z788 79),(R Z5740 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2016,Z6828,Z2016,Z2016⟩,(R u63 Z3232 63),Z4366⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4810 u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1190,Z6136,Z1190,Z1190⟩,⟨Z2329,Z7129,Z2329,Z2329⟩,Z3536⟩,⟨⟨(R u65 Z440 65),(R (R Z5038 u76 76) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1408 26),(R (R Z6376 u88 88) u104 104),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2550 49),(R (R Z7276 u82 82) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3826⟩,⟨⟨(R Z697 u30 30),(R (R Z5297 u84 84) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u100 Z1846 100),(R Z6714 u82 82),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z3057 127),(R Z7544 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4120 u76 76)⟩,⟨⟨(R Z964 u84 84),(R (R Z5840 u106 106) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2107,(R (R Z6910 u82 82) u104 104),Z2107,Z2107⟩,(R u127 Z3255 127),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4656 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1027 22),(R Z5974 u88 88),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2146,(R Z7020 u104 104),Z2146,Z2146⟩,(R u127 Z3300 127)⟩,⟨⟨(R u22 Z264 22),(R (R Z4904 u76 76) u84 84),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R Z1282 u90 90),(R Z6182 u82 82),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2374 u38 38),Z7172,(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3619⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z5141 u106 106),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6476,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u102 Z2787 102),(R Z7336 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3881⟩,⟨⟨(R u15 Z741 15),(R (R Z5491 u106 106) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1906 102),(R (R Z6757 u82 82) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3140 63),(R Z7617 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4228 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4712 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1088 22),(R Z6048 u88 88),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2217,Z7063,Z2217,Z2217⟩,Z3397⟩,⟨⟨(R u79 Z335 79),(R (R Z4936 u76 76) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z6226 u82 82),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7205 u82 82) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3665⟩,⟨⟨Z585,Z5189,Z585,Z585⟩,⟨(R Z1630 u30 30),Z6587,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2884 u52 52),Z7432,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z4020⟩,⟨⟨(R u15 Z759 15),(R Z5689 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6796 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z3203 u30 30),Z7836,(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4341 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1176 u88 88),Z6108,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2273 100),(R Z7094 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3465⟩,⟨⟨Z390,(R Z5007 u76 76),Z390,Z390⟩,⟨Z1390,Z6336,Z1390,Z1390⟩,⟨(R Z2505 u104 104),(R (R Z7231 u82 82) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3749⟩,⟨⟨(R u79 Z656 79),(R Z5262 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6655,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u26 Z2983 26),(R (R Z7524 u88 88) u104 104),(R u26 Z2983 26),(R u26 Z2983 26)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5817 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6863 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3237 63),(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4856 u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u22 Z1194 22),Z6147,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2345,Z7133,Z2345,Z2345⟩,Z3561⟩,⟨⟨(R u65 Z449 65),(R Z5043 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z6398 u88 88),Z1447,Z1447⟩,⟨(R u49 Z2706 49),(R Z7282 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3830⟩,⟨⟨(R u94 Z711 94),(R Z5302 u84 84),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6729,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u124 Z3101 124),(R (R Z7548 u88 88) u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩,Z4148⟩,⟨⟨Z971,(R Z5846 u106 106),Z971,Z971⟩,⟨Z2125,(R Z6916 u82 82),Z2125,Z2125⟩,(R u127 Z3259 127),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4662 u106 106) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,Z6008,Z1064,Z1064⟩,⟨Z2150,(R Z7038 u82 82),Z2150,Z2150⟩,Z3321⟩,⟨⟨(R u102 Z286 102),(R (R Z4914 u76 76) u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1287,(R Z6194 u82 82),Z1287,Z1287⟩,⟨(R u102 Z2383 102),(R Z7178 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3635⟩,⟨⟨(R u15 Z519 15),Z5167,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6548,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2815 63),(R Z7398 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3980⟩,⟨⟨(R u79 Z745 79),(R Z5601 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R Z6765 u88 88),Z1923,Z1923⟩,⟨(R u127 Z3154 127),Z7646,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4734 u76 76) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u22 Z1097 22) u30 30),Z6072,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2230,Z7077,Z2230,Z2230⟩,Z3433⟩,⟨⟨(R u79 Z344 79),(R Z4980 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1362,(R Z6232 u82 82),Z1362,Z1362⟩,⟨Z2454,(R (R Z7209 u82 82) u88 88),Z2454,Z2454⟩,Z3690⟩,⟨⟨Z589,(R (R Z5219 u84 84) u120 120),Z589,Z589⟩,⟨(R Z1657 u88 88),(R Z6604 u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2921 49),(R Z7492 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4034⟩,⟨⟨(R u15 Z763 15),Z5727,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6804 u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z3215,Z4346⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4773 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,Z6118,Z1181,Z1181⟩,⟨Z2295,Z7108,Z2295,Z2295⟩,Z3506⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5029 u76 76) u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1395 26),(R Z6354 u88 88),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2535 113),(R Z7236 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3760⟩,⟨⟨Z669,(R (R Z5285 u84 84) u106 106),Z669,Z669⟩,⟨Z1765,Z6675,Z1765,Z1765⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),(R Z7529 u88 88),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5822 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,Z6876,Z2039,Z2039⟩,(R u63 Z3247 63),Z4454⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4883 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1198 22),Z6152,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2351,Z7146,Z2351,Z2351⟩,Z3577⟩,⟨⟨Z460,(R Z5050 u76 76),Z460,Z460⟩,⟨(R Z1471 u30 30),Z6420,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2732 113),(R Z7288 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3848⟩,⟨⟨(R u94 Z716 94),(R (R Z5307 u84 84) u120 120),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6736,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u124 Z3109 124),(R Z7553 u88 88),(R u124 Z3109 124),(R u124 Z3109 124)⟩,Z4176⟩,⟨⟨Z976,Z5853,Z976,Z976⟩,⟨(R Z2133 u106 106),(R Z6939 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3263 127),(R Z4542 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4678,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),Z6016,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2154,(R (R Z7046 u82 82) u104 104),Z2154,Z2154⟩,Z3327⟩,⟨⟨Z300,(R (R Z4925 u76 76) u84 84),Z300,Z300⟩,⟨(R u26 Z1296 26),(R Z6204 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2390,(R Z7187 u82 82),Z2390,Z2390⟩,Z3642⟩,⟨⟨(R u79 Z555 79),(R Z5174 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6556,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2852 127),(R Z7403 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3992⟩,⟨⟨(R u79 Z750 79),(R (R Z5635 u106 106) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1958 102),(R Z6772 u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z3165 127),Z7677,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4744 u76 76) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1150,Z6082,Z1150,Z1150⟩,⟨Z2240,(R Z7083 u88 88),Z2240,Z2240⟩,Z3451⟩,⟨⟨Z360,(R Z4986 u76 76),Z360,Z360⟩,⟨Z1369,Z6290,Z1369,Z1369⟩,⟨Z2476,(R (R Z7214 u82 82) u88 88),Z2476,Z2476⟩,Z3706⟩,⟨⟨(R u15 Z621 15),(R Z5241 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6616,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2946 113),(R Z7502 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4048⟩,⟨⟨(R u15 Z767 15),(R (R Z5735 u106 106) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,Z6817,Z2001,Z2001⟩,(R u94 Z3221 94),Z4354⟩⟩,⟨⟨⟨Z141,(R (R Z4781 u84 84) u120 120),Z141,Z141⟩,⟨(R u22 Z1186 22),Z6130,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2304,Z7113,Z2304,Z2304⟩,Z3527⟩,⟨⟨(R u1 Z415 1),(R (R Z5033 u76 76) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R Z6370 u88 88),Z1400,Z1400⟩,⟨(R u113 Z2539 113),(R Z7256 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3764⟩,⟨⟨Z693,(R (R Z5292 u84 84) u106 106),Z693,Z693⟩,⟨(R u100 Z1796 100),Z6688,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7537 u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R Z4106 u76 76)⟩,⟨⟨Z922,Z5834,Z922,Z922⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6901 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3251 127),Z4468⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4888 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1202,Z6166,Z1202,Z1202⟩,⟨Z2358,(R Z7157 u104 104),Z2358,Z2358⟩,Z3594⟩,⟨⟨(R u26 Z475 26),(R Z5065 u84 84),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u94 Z1482 94),Z6436,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2743 113),(R Z7307 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3868⟩,⟨⟨(R u15 Z727 15),(R Z5447 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1892 u38 38),Z6746,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u124 Z3113 124),(R Z7559 u88 88),(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R Z4202 u84 84)⟩,⟨⟨Z984,(R Z5863 u120 120),Z984,Z984⟩,⟨Z2138,(R Z6947 u88 88),Z2138,Z2138⟩,(R u63 Z3272 63),(R Z4624 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4638 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z996 u52 52),(R Z5962 u82 82),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2143,(R Z6957 u88 88),Z2143,Z2143⟩,(R u127 Z3294 127)⟩,⟨⟨(R u22 Z250 22),(R Z4898 u120 120),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1274,(R Z6176 u82 82),Z1274,Z1274⟩,⟨(R Z2369 u38 38),Z7165,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3616⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z5095 u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u94 Z1542 94),Z6463,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u22 Z2766 22),(R Z7315 u88 88),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3877⟩,⟨⟨(R u15 Z734 15),(R Z5488 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1900 102),(R Z6751 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3124,Z7573,Z3124,Z3124⟩,(R Z4212 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4694,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1082 22),(R Z6036 u82 82),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2192,(R Z7052 u82 82),Z2192,Z2192⟩,Z3359⟩,⟨⟨(R u79 Z328 79),(R (R Z4932 u76 76) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1304 26),(R Z6216 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7200 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3651⟩,⟨⟨Z579,Z5183,Z579,Z579⟩,⟨(R Z1627 u30 30),(R Z6576 u104 104),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2881 u52 52),(R Z7410 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z4006⟩,⟨⟨(R u79 Z755 79),(R Z5680 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1969 102),Z6791,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z3200 u30 30),Z7759,(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4751 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,(R Z6102 u82 82),Z1168,Z1168⟩,⟨Z2249,(R Z7090 u88 88),Z2249,Z2249⟩,Z3458⟩,⟨⟨Z377,(R Z5004 u76 76),Z377,Z377⟩,⟨Z1387,Z6310,Z1387,Z1387⟩,⟨(R Z2502 u104 104),(R Z7223 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3741⟩,⟨⟨(R u79 Z646 79),(R (R Z5255 u84 84) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R Z6640 u104 104),Z1712,Z1712⟩,⟨Z2961,(R Z7508 u88 88),Z2961,Z2961⟩,(R Z4064 u76 76)⟩,⟨⟨(R u79 Z792 79),Z5743,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2022,(R Z6841 u104 104),Z2022,Z2022⟩,(R u63 Z3233 63),Z4368⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4831 u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1191,Z6139,Z1191,Z1191⟩,⟨Z2342,(R Z7130 u104 104),Z2342,Z2342⟩,Z3538⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R Z6380 u88 88),Z1411,Z1411⟩,⟨(R u49 Z2551 49),(R (R Z7277 u82 82) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3827⟩,⟨⟨(R u94 Z703 94),(R Z5298 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6716,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u127 Z3063 127),(R Z7545 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z965 u84 84) u115 115),(R Z5842 u106 106),(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨Z2108,(R Z6912 u82 82),Z2108,Z2108⟩,(R u127 Z3256 127),(R Z4526 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4658 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1031 22),Z5982,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2147,Z7029,Z2147,Z2147⟩,Z3317⟩,⟨⟨Z275,(R Z4906 u76 76),Z275,Z275⟩,⟨(R Z1283 u90 90),(R Z6184 u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2376 102),(R Z7173 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3620⟩,⟨⟨Z512,Z5143,Z512,Z512⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6488,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),Z7339,(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩,Z3884⟩,⟨⟨(R u79 Z742 79),(R Z5493 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1907 102),(R Z6759 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z3151 127),Z7625,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4230 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4720,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1089 22),Z6050,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2219,Z7064,Z2219,Z2219⟩,Z3399⟩,⟨⟨(R u79 Z340 79),(R (R Z4959 u76 76) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z6228 u82 82),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7206 u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3680⟩,⟨⟨Z586,(R Z5209 u84 84),Z586,Z586⟩,⟨Z1631,Z6588,Z1631,Z1631⟩,⟨(R Z2885 u52 52),(R Z7472 u104 104),(R Z2885 u52 52),(R Z2885 u52 52)⟩,(R Z4024 u106 106)⟩,⟨⟨(R u15 Z760 15),(R (R Z5690 u106 106) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6799 u88 88) u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z3208,Z7845,Z3208,Z3208⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4765 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1177 u88 88),Z6110,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u124 Z2274 124),Z7097,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3467⟩,⟨⟨(R Z400 u88 88),(R Z5008 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1392,Z6346,Z1392,Z1392⟩,⟨(R u49 Z2509 49),(R Z7232 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3756⟩,⟨⟨(R u79 Z657 79),(R Z5264 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1736 u36 36),Z6656,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u26 Z2984 26),(R Z7525 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5818 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2028 u104 104),(R Z6865 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3238 63),(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4876 u106 106),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u22 Z1195 22),Z6148,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2347,Z7136,Z2347,Z2347⟩,Z3566⟩,⟨⟨(R u65 Z450 65),(R (R Z5044 u76 76) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1468 u30 30),(R Z6399 u88 88),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2719 49),(R Z7283 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3831⟩,⟨⟨(R u94 Z713 94),(R Z5303 u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z6731 u82 82),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u124 (R u116 Z3105 116) 124),(R (R Z7550 u88 88) u104 104),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,Z4160⟩,⟨⟨Z972,(R (R Z5847 u106 106) u120 120),Z972,Z972⟩,⟨Z2128,(R Z6918 u88 88),Z2128,Z2128⟩,(R u127 Z3260 127),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4664 u106 106) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),Z6011,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2151,(R (R Z7039 u82 82) u88 88),Z2151,Z2151⟩,Z3323⟩,⟨⟨(R u102 Z288 102),(R Z4917 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1290 26),(R Z6196 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2384,(R (R Z7181 u82 82) u104 104),Z2384,Z2384⟩,Z3637⟩,⟨⟨(R u15 Z531 15),Z5168,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6551,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7399 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z3982 u84 84)⟩,⟨⟨(R u79 Z746 79),(R Z5605 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1955 102),Z6766,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z3162 127),Z7651,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4738 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z6076 u104 104),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2236,Z7080,Z2236,Z2236⟩,Z3434⟩,⟨⟨(R u79 Z346 79),(R Z4983 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1363,(R Z6240 u88 88),Z1363,Z1363⟩,⟨Z2465,(R (R Z7210 u82 82) u88 88),Z2465,Z2465⟩,Z3691⟩,⟨⟨Z590,(R Z5236 u84 84),Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6608,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2932 49),(R (R Z7494 u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4036⟩,⟨⟨(R u15 Z764 15),(R Z5732 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,(R Z6805 u88 88),Z1977,Z1977⟩,(R u94 Z3216 94),Z4348⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4776 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1183 22),Z6120,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2300,Z7109,Z2300,Z2300⟩,Z3508⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5030 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1396 26),(R Z6356 u88 88),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2536 113),(R Z7251 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3761⟩,⟨⟨Z671,(R Z5288 u84 84),Z671,Z671⟩,⟨(R Z1787 u36 36),Z6682,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z3031 63),(R Z7530 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5824,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2040,(R Z6884 u82 82),Z2040,Z2040⟩,(R u127 Z3248 127),Z4456⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4884 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1199,Z6155,Z1199,Z1199⟩,⟨Z2352,Z7147,Z2352,Z2352⟩,Z3589⟩,⟨⟨(R u26 Z469 26),(R (R Z5051 u76 76) u120 120),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u94 Z1478 94),Z6428,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2733 113),(R Z7289 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3854⟩,⟨⟨(R u94 Z717 94),(R Z5309 u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6738,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u124 Z3110 124),(R Z7555 u88 88),(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R Z4180 u120 120)⟩,⟨⟨Z978,Z5856,Z978,Z978⟩,⟨(R Z2134 u106 106),Z6941,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3266 63),(R Z4544 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,Z6027,Z1075,Z1075⟩,⟨Z2155,(R Z7047 u82 82),Z2155,Z2155⟩,Z3328⟩,⟨⟨(R u15 Z308 15),(R (R Z4926 u76 76) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1297 26),(R (R Z6208 u82 82) u104 104),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u102 Z2394 102),(R (R Z7188 u82 82) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3644⟩,⟨⟨(R u79 Z556 79),(R (R Z5175 u106 106) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6562,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2855 u115 115) u120 120),(R (R Z7404 u88 88) u104 104),(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,Z3998⟩,⟨⟨(R u79 Z751 79),Z5639,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1959 102),Z6774,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3166 127),Z7680,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4746 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1151,Z6083,Z1151,Z1151⟩,⟨Z2241,(R Z7085 u88 88),Z2241,Z2241⟩,Z3452⟩,⟨⟨Z366,(R Z4987 u76 76),Z366,Z366⟩,⟨Z1371,(R Z6294 u88 88),Z1371,Z1371⟩,⟨Z2477,(R Z7215 u82 82),Z2477,Z2477⟩,Z3718⟩,⟨⟨(R u15 Z622 15),(R Z5243 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6624,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2947 113),(R Z7503 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4052 u76 76)⟩,⟨⟨(R u15 Z768 15),(R Z5737 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2002,(R Z6822 u104 104),Z2002,Z2002⟩,(R u94 Z3222 94),Z4356⟩⟩,⟨⟨⟨Z146,(R Z4783 u84 84),Z146,Z146⟩,⟨Z1187,Z6131,Z1187,Z1187⟩,⟨Z2318,Z7116,Z2318,Z2318⟩,Z3528⟩,⟨⟨(R u1 Z426 1),(R Z5035 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1402,(R Z6372 u88 88),Z1402,Z1402⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),(R Z7260 u82 82),(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,Z3773⟩,⟨⟨(R Z694 u30 30),(R (R Z5293 u84 84) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1798 100),Z6696,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7538 u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4108 u76 76)⟩,⟨⟨Z940,(R Z5836 u120 120),Z940,Z940⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6902 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3252 127),Z4472⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4889,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,Z6168,Z1235,Z1235⟩,⟨Z2360,Z7158,Z2360,Z2360⟩,Z3595⟩,⟨⟨(R u26 Z478 26),(R (R Z5066 u84 84) u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1499,Z6442,Z1499,Z1499⟩,⟨(R u113 Z2744 113),(R Z7308 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3873⟩,⟨⟨(R u15 Z728 15),(R Z5457 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1893 u38 38),Z6747,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z7560 u88 88),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,(R Z4204 u84 84)⟩,⟨⟨Z987,Z5865,Z987,Z987⟩,⟨Z2139,(R Z6949 u88 88),Z2139,Z2139⟩,(R u63 Z3273 63),Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4648,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5964 u82 82),Z1023,Z1023⟩,⟨Z2144,(R Z6958 u88 88),Z2144,Z2144⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u22 Z259 22),Z4900,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1277,(R (R Z6178 u82 82) u88 88),Z1277,Z1277⟩,⟨(R Z2370 u38 38),Z7166,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3617⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z5120 u106 106),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6472,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u22 Z2768 22),(R Z7318 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3879⟩,⟨⟨(R u15 Z735 15),(R Z5489 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1901 102),(R Z6752 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z3127 63),Z7576,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4224 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4700 u120 120),Z35,Z35⟩,⟨(R u22 Z1083 22),Z6038,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2193,(R Z7054 u88 88),Z2193,Z2193⟩,Z3392⟩,⟨⟨(R u79 Z331 79),(R (R Z4933 u76 76) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1308 26),(R Z6218 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7202 u82 82) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3661⟩,⟨⟨Z580,(R Z5184 u120 120),Z580,Z580⟩,⟨(R Z1628 u30 30),Z6580,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2882 u52 52),(R Z7427 u104 104),(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z4008⟩,⟨⟨(R u79 Z757 79),Z5683,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1970 102),(R Z6793 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z3201 u30 30),Z7762,(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4761 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1171,(R Z6104 u82 82),Z1171,Z1171⟩,⟨Z2255,(R Z7091 u88 88),Z2255,Z2255⟩,Z3460⟩,⟨⟨Z378,(R (R Z5005 u76 76) u106 106),Z378,Z378⟩,⟨Z1388,Z6320,Z1388,Z1388⟩,⟨Z2503,(R Z7229 u82 82),Z2503,Z2503⟩,Z3745⟩,⟨⟨(R u79 Z647 79),(R Z5260 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6648 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2965,(R Z7510 u88 88),Z2965,Z2965⟩,(R Z4070 u76 76)⟩,⟨⟨(R u79 Z793 79),(R Z5747 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2024 u104 104),Z6842,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3234 63),Z4428⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4842 u106 106),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1192,Z6140,Z1192,Z1192⟩,⟨Z2343,Z7131,Z2343,Z2343⟩,Z3539⟩,⟨⟨(R u65 Z446 65),(R (R Z5041 u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1427 124),(R Z6388 u88 88),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2610 49),(R Z7278 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3828⟩,⟨⟨(R u94 Z705 94),(R Z5299 u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6717 u88 88),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u124 (R u116 Z3099 116) 124),(R (R Z7546 u88 88) u104 104),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,Z4130⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5843 u106 106),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2121,(R Z6913 u82 82),Z2121,Z2121⟩,(R u127 Z3257 127),(R Z4528 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4660 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1032 22),Z5984,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2148,Z7036,Z2148,Z2148⟩,Z3318⟩,⟨⟨(R u102 Z277 102),(R Z4908 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1285 u90 90),(R Z6186 u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2378,(R (R Z7174 u82 82) u88 88),Z2378,Z2378⟩,Z3632⟩,⟨⟨(R u15 Z517 15),Z5144,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6492,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2806,Z7341,Z2806,Z2806⟩,(R Z3974 u76 76)⟩,⟨⟨(R u79 Z743 79),Z5495,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,(R Z6762 u82 82),Z1911,Z1911⟩,⟨(R u127 Z3152 127),Z7626,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4728 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1092 22),Z6055,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2225,(R Z7068 u88 88),Z2225,Z2225⟩,Z3420⟩,⟨⟨(R u79 Z341 79),(R (R Z4963 u76 76) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R Z6230 u82 82),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7207 u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3684⟩,⟨⟨Z587,(R Z5211 u84 84),Z587,Z587⟩,⟨(R u94 Z1644 94),Z6599,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2912,Z7481,Z2912,Z2912⟩,Z4028⟩,⟨⟨(R u15 Z761 15),Z5698,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6801 u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u94 Z3210 94),Z7848,(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R Z4343 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4769 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1179 u88 88),Z6112,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z7100 u104 104),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3498⟩,⟨⟨(R Z401 u104 104),(R (R Z5009 u76 76) u120 120),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1393,Z6348,Z1393,Z1393⟩,⟨(R u49 Z2524 49),(R Z7233 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3758⟩,⟨⟨(R u79 Z659 79),(R (R Z5265 u84 84) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1737 u38 38),Z6668,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2986 u60 60),(R Z7526 u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩,(R (R Z4094 u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5819 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R Z6868 u104 104),Z2029,Z2029⟩,(R u63 Z3239 63),Z4446⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4877,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1196 22),Z6150,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2348,Z7139,Z2348,Z2348⟩,Z3572⟩,⟨⟨(R u65 Z452 65),(R Z5046 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1469 u30 30),Z6404,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2727 113),(R Z7285 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3832⟩,⟨⟨(R u94 Z714 94),(R (R Z5304 u84 84) u120 120),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1859 100),(R Z6734 u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u124 (R u116 Z3106 116) 124),(R (R Z7551 u88 88) u104 104),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R Z4164 u106 106)⟩,⟨⟨Z973,(R Z5849 u106 106),Z973,Z973⟩,⟨(R Z2130 u106 106),(R Z6932 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3261 127),Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4672 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),Z6012,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2152,(R Z7041 u82 82),Z2152,Z2152⟩,Z3324⟩,⟨⟨(R u102 Z291 102),(R (R Z4918 u76 76) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1291 26),(R Z6200 u82 82),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u102 Z2388 102),(R Z7183 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3639⟩,⟨⟨(R u79 Z550 79),(R Z5172 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6552,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2846 127),(R Z7401 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3984 u84 84)⟩,⟨⟨(R u79 Z747 79),Z5628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1956 102),Z6767,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z3163 127),(R Z7671 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4242 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4740 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u22 Z1102 22) u30 30),Z6079,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2237,Z7081,Z2237,Z2237⟩,Z3436⟩,⟨⟨Z349,(R (R Z4984 u76 76) u106 106),Z349,Z349⟩,⟨Z1364,Z6242,Z1364,Z1364⟩,⟨Z2468,(R (R Z7211 u82 82) u88 88),Z2468,Z2468⟩,Z3701⟩,⟨⟨Z591,(R Z5239 u84 84),Z591,Z591⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6611,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2940 113),(R Z7499 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4038 u120 120)⟩,⟨⟨(R u15 Z765 15),(R Z5733 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1978,(R Z6811 u104 104),Z1978,Z1978⟩,(R u94 Z3218 94),Z4350⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4777 u84 84) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1184 22),Z6123,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2302,Z7110,Z2302,Z2302⟩,Z3510⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5031 u76 76),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1397 26),(R Z6362 u88 88),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2537 113),(R Z7252 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3762⟩,⟨⟨Z689,(R (R Z5289 u84 84) u120 120),Z689,Z689⟩,⟨(R Z1788 u36 36),Z6684,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z3036 63),(R (R Z7532 u88 88) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z5828,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z2050,(R Z6887 u88 88),Z2050,Z2050⟩,(R u127 Z3249 127),(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4885 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1200,Z6162,Z1200,Z1200⟩,⟨Z2354,Z7151,Z2354,Z2354⟩,Z3591⟩,⟨⟨(R u26 Z471 26),(R Z5053 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u94 Z1479 94),Z6430,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2738 113),(R Z7292 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3861⟩,⟨⟨Z719,(R (R Z5311 u84 84) u120 120),Z719,Z719⟩,⟨Z1871,Z6742,Z1871,Z1871⟩,⟨(R u124 (R u116 Z3111 116) 124),(R Z7556 u88 88),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,(R Z4194 u84 84)⟩,⟨⟨Z981,(R Z5857 u120 120),Z981,Z981⟩,⟨Z2135,Z6944,Z2135,Z2135⟩,(R u63 Z3267 63),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4682 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1077 22),Z6028,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2156,(R Z7048 u82 82),Z2156,Z2156⟩,Z3351⟩,⟨⟨(R u15 Z309 15),(R (R Z4929 u76 76) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1298 26),(R Z6210 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2397 u106 106),(R Z7190 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3645⟩,⟨⟨(R u79 Z557 79),(R Z5177 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6566,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2862,(R Z7406 u88 88),Z2862,Z2862⟩,Z4000⟩,⟨⟨(R u79 Z752 79),(R Z5640 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1960 102),Z6777,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3177,Z7683,Z3177,Z3177⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4747 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1153,Z6084,Z1153,Z1153⟩,⟨Z2242,(R Z7086 u88 88),Z2242,Z2242⟩,Z3454⟩,⟨⟨Z369,(R (R Z4988 u76 76) u120 120),Z369,Z369⟩,⟨Z1375,(R Z6296 u88 88),Z1375,Z1375⟩,⟨Z2478,(R Z7217 u82 82),Z2478,Z2478⟩,Z3729⟩,⟨⟨(R u15 Z630 15),(R (R Z5244 u84 84) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6628,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2953 113),(R Z7504 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4054 u76 76) u84 84)⟩,⟨⟨(R u79 Z786 79),Z5738,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2003,Z6824,Z2003,Z2003⟩,(R u94 Z3223 94),(R Z4358 u120 120)⟩⟩,⟨⟨⟨Z158,Z4802,Z158,Z158⟩,⟨Z1188,Z6132,Z1188,Z1188⟩,⟨Z2319,Z7117,Z2319,Z2319⟩,Z3530⟩,⟨⟨(R u65 Z434 65),(R (R Z5036 u76 76) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1405 26),(R (R Z6374 u88 88) u104 104),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2547 49),(R Z7267 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3814⟩,⟨⟨(R Z695 u30 30),(R (R Z5294 u84 84) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1800 100),Z6700,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7539 u88 88) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨Z941,(R Z5838 u106 106),Z941,Z941⟩,⟨Z2083,(R (R Z6903 u82 82) u88 88),Z2083,Z2083⟩,(R u127 Z3253 127),(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4890,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),(R Z6170 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2361,Z7159,Z2361,Z2361⟩,Z3613⟩,⟨⟨Z481,(R Z5069 u84 84),Z481,Z481⟩,⟨(R u94 Z1529 94),Z6446,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2745 113),(R Z7310 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3874⟩,⟨⟨(R u15 Z730 15),(R Z5461 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1894 u38 38),(R Z6748 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z7562 u88 88),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,(R Z4206 u84 84)⟩,⟨⟨Z991,(R Z5870 u120 120),Z991,Z991⟩,⟨Z2140,(R (R Z6952 u88 88) u104 104),Z2140,Z2140⟩,(R u63 Z3274 63),Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4652 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1025 22),Z5968,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2145,Z6980,Z2145,Z2145⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u22 Z261 22),(R Z4902 u120 120),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1280,(R (R Z6180 u82 82) u88 88),Z1280,Z1280⟩,⟨(R Z2373 u38 38),Z7169,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3618⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5131 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6474,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R Z2774 u38 38),(R Z7319 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3880⟩,⟨⟨(R u15 Z736 15),(R Z5490 u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u102 Z1905 102),(R Z6754 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3128 63),Z7596,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4226 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4710 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1086 22),(R Z6046 u88 88),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2212,Z7058,Z2212,Z2212⟩,Z3395⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4934 u76 76) u84 84) u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z6220 u82 82),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7203 u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3663⟩,⟨⟨Z581,Z5186,Z581,Z581⟩,⟨(R Z1629 u30 30),Z6583,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2883,Z7429,Z2883,Z2883⟩,Z4018⟩,⟨⟨Z758,(R Z5688 u106 106),Z758,Z758⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6794 u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z3202 u30 30),Z7765,(R Z3202 u30 30),(R Z3202 u30 30)⟩,Z4338⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1174,Z6106,Z1174,Z1174⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z7093 u88 88),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3462⟩,⟨⟨Z380,(R Z5006 u76 76),Z380,Z380⟩,⟨Z1389,Z6330,Z1389,Z1389⟩,⟨(R Z2504 u104 104),(R Z7230 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3746⟩,⟨⟨(R u79 Z648 79),(R (R Z5261 u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6652 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2982,(R Z7511 u88 88),Z2982,Z2982⟩,(R Z4078 u76 76)⟩,⟨⟨(R u79 Z794 79),(R Z5751 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2025 u104 104),Z6847,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3235 63),Z4440⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4852 u106 106),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u22 Z1193 22),(R Z6144 u104 104),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2344,Z7132,Z2344,Z2344⟩,Z3540⟩,⟨⟨(R u65 Z447 65),(R Z5042 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6394 u88 88),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2700,(R Z7279 u82 82),Z2700,Z2700⟩,Z3829⟩,⟨⟨(R u94 Z709 94),(R (R Z5300 u84 84) u120 120),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u100 Z1853 100),Z6727,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u124 Z3100 124),(R (R Z7547 u88 88) u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩,Z4140⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R (R Z5844 u106 106) u120 120),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2122,(R Z6915 u82 82),Z2122,Z2122⟩,(R u127 Z3258 127),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4661 u106 106) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,Z6007,Z1063,Z1063⟩,⟨Z2149,(R Z7037 u82 82),Z2149,Z2149⟩,Z3320⟩,⟨⟨Z284,(R Z4910 u76 76),Z284,Z284⟩,⟨(R Z1286 u90 90),(R Z6188 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2382 102),(R Z7176 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3633⟩,⟨⟨(R u15 Z518 15),(R Z5165 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6547,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u63 Z2814 63),Z7357,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u79 Z744 79),Z5499,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1917,(R Z6763 u82 82),Z1917,Z1917⟩,⟨(R u127 Z3153 127),Z7632,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4236 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4733 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1095 22),Z6056,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2229,Z7070,Z2229,Z2229⟩,Z3432⟩,⟨⟨(R u79 Z343 79),(R Z4965 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,(R Z6231 u82 82),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3686⟩,⟨⟨Z588,(R (R Z5215 u84 84) u106 106),Z588,Z588⟩,⟨(R u94 Z1645 94),Z6600,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2920 49),(R Z7489 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4032⟩,⟨⟨(R u15 Z762 15),(R Z5725 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1975 102),(R Z6802 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u94 Z3212 94),(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4771 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),(R Z6114 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z7102,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3505⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5011 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1394,(R Z6350 u88 88),Z1394,Z1394⟩,⟨(R u113 Z2534 113),(R Z7234 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3759⟩,⟨⟨(R u79 Z660 79),(R Z5267 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6672,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u124 Z2992 124),(R Z7527 u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R (R Z4095 u76 76) u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5820 u106 106) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2038,Z6873,Z2038,Z2038⟩,(R u63 Z3241 63),Z4448⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4882,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1197 22),Z6151,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2349,Z7144,Z2349,Z2349⟩,Z3575⟩,⟨⟨Z459,(R Z5047 u76 76),Z459,Z459⟩,⟨(R Z1470 u30 30),Z6410,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2731 113),(R Z7286 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3847⟩,⟨⟨Z715,(R Z5306 u84 84),Z715,Z715⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6735,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z7552 u88 88),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩,Z4168⟩,⟨⟨Z975,(R (R Z5851 u106 106) u120 120),Z975,Z975⟩,⟨(R Z2131 u106 106),Z6934,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3262 127),Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4676,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u86 86),Z6015,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2153,(R Z7043 u82 82),Z2153,Z2153⟩,Z3325⟩,⟨⟨(R Z294 u86 86),(R (R Z4924 u76 76) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1292 26),(R Z6202 u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u102 Z2389 102),(R Z7186 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3641⟩,⟨⟨(R u79 Z551 79),(R Z5173 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6555,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2847 127),(R Z7402 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3990⟩,⟨⟨(R u79 Z748 79),(R Z5634 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1957 102),Z6769,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z3164 127),Z7673,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4244 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4743 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z6080,Z1129,Z1129⟩,⟨Z2238,(R Z7082 u88 88),Z2238,Z2238⟩,Z3437⟩,⟨⟨Z353,(R Z4985 u76 76),Z353,Z353⟩,⟨Z1366,Z6286,Z1366,Z1366⟩,⟨Z2475,(R (R Z7213 u82 82) u88 88),Z2475,Z2475⟩,Z3703⟩,⟨⟨Z618,(R (R Z5240 u84 84) u106 106),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6615,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2943 113),(R Z7500 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4040 u120 120)⟩,⟨⟨(R u15 Z766 15),(R Z5734 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1999,Z6816,Z1999,Z1999⟩,Z3220,Z4352⟩⟩,⟨⟨⟨Z139,(R Z4780 u84 84),Z139,Z139⟩,⟨(R u22 Z1185 22),Z6124,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2303,Z7112,Z2303,Z2303⟩,Z3512⟩,⟨⟨Z406,(R Z5032 u76 76),Z406,Z406⟩,⟨Z1399,(R Z6366 u88 88),Z1399,Z1399⟩,⟨(R u113 Z2538 113),(R Z7253 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3763⟩,⟨⟨(R Z692 u30 30),(R Z5291 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1789 u36 36),Z6686,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z3037 63),(R Z7534 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4104 u76 76)⟩,⟨⟨Z917,Z5831,Z917,Z917⟩,⟨(R (R Z2051 u36 36) u38 38),Z6899,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3250 127),(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4886 u106 106) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z6164,Z1201,Z1201⟩,⟨Z2355,(R Z7152 u104 104),Z2355,Z2355⟩,Z3593⟩,⟨⟨Z472,(R (R Z5055 u76 76) u120 120),Z472,Z472⟩,⟨(R u94 Z1481 94),Z6432,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2739 113),(R Z7293 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3866⟩,⟨⟨(R u15 Z726 15),(R Z5436 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,Z6743,Z1886,Z1886⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z7557 u88 88),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩,(R Z4196 u84 84)⟩,⟨⟨Z982,Z5859,Z982,Z982⟩,⟨Z2137,(R Z6946 u88 88),Z2137,Z2137⟩,(R u63 Z3268 63),(R Z4622 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4684 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1079 22),Z6030,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2189,(R Z7049 u82 82),Z2189,Z2189⟩,Z3352⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u26 Z1302 26),(R Z6212 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2401,(R (R Z7195 u82 82) u104 104),Z2401,Z2401⟩,Z3647⟩,⟨⟨(R Z562 u76 76),Z5178,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6567,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2875,(R Z7407 u88 88),Z2875,Z2875⟩,Z4002⟩,⟨⟨(R u79 Z753 79),Z5643,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1967 102),(R Z6779 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3194,Z7754,Z3194,Z3194⟩,Z4320⟩⟩,⟨⟨⟨Z88,(R (R Z4748 u76 76) u120 120),Z88,Z88⟩,⟨Z1154,Z6088,Z1154,Z1154⟩,⟨Z2243,(R (R Z7088 u88 88) u104 104),Z2243,Z2243⟩,Z3455⟩,⟨⟨Z372,(R Z4990 u76 76),Z372,Z372⟩,⟨Z1376,Z6298,Z1376,Z1376⟩,⟨Z2479,(R (R Z7220 u82 82) u104 104),Z2479,Z2479⟩,Z3733⟩,⟨⟨(R u15 Z634 15),(R Z5246 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6632 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2956 113),(R (R Z7505 u88 88) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4056 u76 76) u84 84)⟩,⟨⟨(R u79 Z787 79),Z5739,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2015,Z6827,Z2015,Z2015⟩,Z3224,(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4806 u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1189,Z6135,Z1189,Z1189⟩,⟨Z2326,Z7128,Z2326,Z2326⟩,Z3531⟩,⟨⟨(R u65 Z437 65),(R (R Z5037 u76 76) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1406 26),(R (R Z6375 u88 88) u104 104),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2549 49),(R (R Z7273 u82 82) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3823⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5295 u84 84) u106 106) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1817 u115 115),Z6712,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u127 Z3056 127),(R Z7541 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4112 u76 76) u120 120)⟩,⟨⟨Z960,(R Z5839 u106 106),Z960,Z960⟩,⟨Z2084,(R Z6905 u82 82),Z2084,Z2084⟩,(R u127 Z3254 127),(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4891 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1261,(R Z6172 u82 82),Z1261,Z1261⟩,⟨Z2364,Z7162,Z2364,Z2364⟩,Z3614⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5070 u84 84) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 Z1530 94),Z6448,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2753,(R Z7311 u88 88),Z2753,Z2753⟩,Z3875⟩,⟨⟨(R u15 Z731 15),(R Z5481 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),(R Z6749 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z7563 u88 88),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,(R Z4208 u84 84)⟩,⟨⟨(R Z992 u52 52),Z5883,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2141,(R Z6954 u88 88),Z2141,Z2141⟩,(R u127 (R u124 Z3291 124) 127),Z4634⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21924 ok21924)
