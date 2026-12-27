import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s32163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 7305712384087305895972) (lf 57349)) (node (lf 30239724199943) (lf 13423018008) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979639883) (lf 14362935382) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194349) (lf 1062954527768805432) (lf 16175194349) (lf 16175194349))) (node (node (lf 110511187370119) (lf 89619861962768) (lf 9003001997752602951730) (lf 110511187370119)) (node (lf 16040452239) (lf 117661166649372) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568553951382) (lf 9298276029010826690656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554793) (lf 1062977062656868447) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 13825761358) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 9150548926545760272430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843811) (lf 108864470089798) (lf 843811) (lf 843811)) (node (lf 2105583) (lf 945846091097194532) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 9664299024) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 1008906378532192310) (lf 1564735) (lf 1564735)) (node (lf 16712016101) (lf 891802892548751396) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 1062960572129968202) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204359) (lf 3375457) (lf 8560136017098110894116) (lf 1204359)) (node (lf 1515687) (lf 119856968712216) (lf 1515687) (lf 1515687)) (node (lf 1495254456089550916) (lf 14362001484) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 7718199347) (lf 1004413780731969604) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 10939170844) (lf 8707773031077955321912) (lf 11476770955)) (node (lf 92487031319406406334308386) (lf 16107044892) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510733439179) (lf 860280996443275272) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 990868892963012616) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (node (lf 136901614297241) (lf 13422297140) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876069) (lf 129751768203359) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 882798994848776234) (lf 8658067553) (lf 8658067553))) (node (node (lf 221199) (lf 981868287690506264) (lf 221199) (lf 221199)) (node (lf 680003) (lf 119859250413626) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 860288695038050342) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 6936714443421567451156) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 8707628905994274553894) (lf 13221568645)) (node (lf 1044936279761125512) (lf 927837185984806940) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13893181585) (lf 1135039055815114828) (lf 13893181585) (lf 13893181585)) (node (lf 13724918087124272316468) (lf 1004418178912763974) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140973575) (lf 100066497396790) (lf 8707908141265799938108) (lf 1140973575)) (node (lf 64325524299827) (lf 819750793988456494) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 990866691188293640) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 6936741458422261956616) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893319) (lf 783705503086903312) (lf 10268893319) (lf 10268893319)) (node (lf 138001260044443) (lf 138551887888436) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906676933) (lf 860290892853379092) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 846777894411141176) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 83567179104280) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 136347495530560) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135039063399416036) (lf 860285396771553322) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440961) (lf 6936804515414115024916) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 8707691958588081111082) (lf 11208302727)) (node (lf 7315365931) (lf 12482723868) (lf 7315365931) (lf 7315365931)) (node (lf 12470512451469747699730) (lf 138553095848026) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130775) (lf 1044957722653294666) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971784712) (lf 131952334995520) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 1008916279371497518) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 105014501670950) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 882786900220870676) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3825410057) (lf 819734301314039824) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860061) (lf 1135030259721961524) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 1062954525352886292) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 1098981672567603260) (lf 3522833) (lf 3522833))) (node (node (lf 123156108083344) (lf 8264961083723387158552) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466157489704943750) (lf 1117012562409111616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 1004411580500721714) (lf 16175194287) (lf 16175194287)) (node (lf 3342663) (lf 8707773011286746021908) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548869) (lf 3211609) (lf 6936804524210208047140) (lf 548869)) (node (lf 10847144907794593103878) (lf 1117002668952191000) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 16644636792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177961) (lf 882810542942093372) (lf 16175177961) (lf 16175177961))) (node (node (lf 13490004101) (lf 963877532305375248) (lf 7748479288848530505784) (lf 13490004101)) (node (lf 1433745) (lf 138551887888412) (lf 1433745) (lf 1433745)) (node (lf 6510272537) (lf 122608834625599) (lf 6510272537) (lf 6510272537)) (node (lf 141303956283577) (lf 1099008064269221996) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570453523) (lf 1008919577168183374) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 100059853537332) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990885) (lf 111060070424650) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 1098968478428069924) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 119856431841296) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 131953610063926) (lf 516143) (lf 516143)) (node (lf 16175145161) (lf 1004418176631062564) (lf 16175145161) (lf 16175145161)) (node (lf 3326245) (lf 1062964970176479314) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3490145) (lf 8707745998485074772004) (lf 1597579)) (node (lf 15637880999) (lf 8043744270026546003992) (lf 15637880999) (lf 15637880999)) (node (lf 12322920488879339913230) (lf 16643981388) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 990899676537126980) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 1335324) (lf 8560280143281303289912) (lf 11476885643)) (node (lf 133603213631667) (lf 1008923970718318620) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733373595) (lf 860290892048072712) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 6051198663690790535176) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836929063844724740) (lf 1008926174237950042) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064487979) (lf 119852807749684) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 134155385012340) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 1044928581434409002) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319067) (lf 6715398552731947221016) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 13422395456) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 882810541465698342) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424565) (lf 8707601874500905631764) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 8117396146029278461990) (lf 11074183301)) (node (lf 32438747488267) (lf 4295393308) (lf 32438747488267) (lf 32438747488267)) (node (lf 15101141137) (lf 123159127523406) (lf 15101141137) (lf 15101141137)) (node (lf 139104933028069) (lf 1044957722384859206) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301723143) (lf 1135007172595253302) (lf 8707908145663846449220) (lf 5301723143)) (node (lf 33538930286629) (lf 109962840244270) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718491165) (lf 1044957718224109576) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067180253) (lf 8117396129536604045320) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 9663905808) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 131948912148532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369543845) (lf 1004410478975811604) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 945857086213472312) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 10200973336) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 1008919572671742016) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554371817700) (lf 891817740988891178) (lf 138554371817700) (lf 138554371817700)) (node (lf 3547567) (lf 9002839851673342902292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 8560280135584721895466) (lf 11208417415)) (node (lf 164933992415274) (lf 13422297116) (lf 164933992415274) (lf 164933992415274)) (node (lf 1089988771729391762) (lf 136355548954736) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 1099000918181838922) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784712) (lf 13423108172) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 11677564974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 93467884380202) (lf 1827031) (lf 1827031)) (node (lf 9445872513899808129212) (lf 990873291277959188) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101715631349909) (lf 109960826978320) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362575901) (lf 109963377115190) (lf 4362575901) (lf 4362575901)) (node (lf 15503777959) (lf 1099000914557960212) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 990899679557025860) (lf 3277077) (lf 3277077))) (node (node (lf 417827) (lf 102264782405656) (lf 417827) (lf 417827)) (node (lf 15638012103) (lf 1117024657037197376) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 1062954527366152242) (lf 16040911023) (lf 16040911023)) (node (lf 3260747) (lf 6272640672762163413028) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 8117396144929766834212) (lf 286739)) (node (lf 15503581351) (lf 1080947480969445400) (lf 15503581351) (lf 15503581351)) (node (lf 1053955576127045770) (lf 1008926176720978010) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974509) (lf 1044940129527726140) (lf 1974509) (lf 1974509))) (node (node (lf 7379382255801213173892) (lf 1134996725959720976) (lf 9002857885863061717048) (lf 7379382255801213173892)) (node (lf 1466419) (lf 123151745384476) (lf 1466419) (lf 1466419)) (node (lf 189122443132952) (lf 122604942852104) (lf 189122443132952) (lf 189122443132952)) (node (lf 1153058410315284664) (lf 765688911594078216) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 14631067738) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 963870381587218484) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 122609640505426) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 846767998806491174) (lf 2023647) (lf 2023647))) (node (node (lf 10478020867438799962132) (lf 8265105194513416765456) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11806208975238779568160) (lf 9298276005921082507318) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 1044957720103157796) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 1098999264753647708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 8560235096289913225252) (lf 1409359877)) (node (lf 1908901) (lf 9150593950447406153752) (lf 1908901) (lf 1908901)) (node (lf 16040714439) (lf 1117010363385823308) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 1044957722250641476) (lf 16846315731) (lf 16846315731))) (node (node (lf 79174300680324) (lf 138549404860444) (lf 9003056044246666379320) (lf 79174300680324)) (node (lf 1089973376418857106) (lf 1135043453861691420) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 891817738707189768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8707529810309797806088) (lf 16846119099) (lf 16846119099))) (node (node (lf 83572884127876) (lf 684626310076760080) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648923) (lf 138546787123252) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 1004393986301149204) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 846774595876257842) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826977) (lf 7600842268271616311320) (lf 1826977) (lf 1826977)) (node (lf 11953940561512599404548) (lf 123158724870208) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742797) (lf 1004413778718703654) (lf 7315742797) (lf 7315742797)) (node (lf 3359035) (lf 8707628896098669903892) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3424627) (lf 8707709970787567370278) (lf 1105927)) (node (lf 129205167055019) (lf 131948911951900) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955221397648) (lf 9150666037728258162766) (lf 131955221397648) (lf 131955221397648)) (node (lf 136355885498596) (lf 1098987173548294214) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13892722831) (lf 1135009371618508858) (lf 9003074085033454960744) (lf 13892722831)) (node (lf 64325255864357) (lf 1080959575597252654) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034196186) (lf 1098983321566609416) (lf 15034196186) (lf 15034196186)) (node (lf 141304224719069) (lf 8707709954294892953608) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7896026202252887867526) (lf 900815592649768976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575931) (lf 14362001460) (lf 4362575931) (lf 4362575931)) (node (lf 7986815079) (lf 1004413777510744084) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 1098979473544347704) (lf 3178761) (lf 3178761))) (node (node (lf 4362346521) (lf 1080947480969248792) (lf 4362346521) (lf 4362346521)) (node (lf 113812943986823) (lf 14630469696) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211047) (lf 1044928579018416170) (lf 7584211047) (lf 7584211047)) (node (lf 3260741) (lf 8707709960891962720276) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 3408255) (lf 8560118010396182773810) (lf 1122313)) (node (lf 11142112669538808283150) (lf 119852807749660) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839151175) (lf 9150566962934502342742) (lf 5839151175) (lf 5839151175)) (node (lf 2039929) (lf 1062964968028889170) (lf 2039929) (lf 2039929))) (node (node (lf 1187983) (lf 131954818441328) (lf 1187983) (lf 1187983)) (node (lf 135802102669479) (lf 9150512897748741242926) (lf 135802102669479) (lf 135802102669479)) (node (lf 17248821469) (lf 105015709630520) (lf 17248821469) (lf 17248821469)) (node (lf 1056887) (lf 747687707492532260) (lf 1056887) (lf 1056887))) (node (node (lf 828750302635278484) (lf 1116971880478670864) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8389107765) (lf 1080963973643763766) (lf 8389107765) (lf 8389107765)) (node (lf 1621357445551800420) (lf 860285396368900132) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391773) (lf 909835985775837254) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 10201071640) (lf 1466531) (lf 1466531)) (node (lf 13490495625) (lf 1638476) (lf 13490495625) (lf 13490495625)) (node (lf 62129856946281) (lf 882806688410271800) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359055) (lf 8707610890496253411364) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 7231970443788607258660) (lf 1204357)) (node (lf 1368229) (lf 7896134288639582126104) (lf 1368229) (lf 1368229)) (node (lf 59928551710789) (lf 1135043458961997944) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 1099000917242314812) (lf 1990771) (lf 1990771))) (node (node (lf 5033385995) (lf 13087473688) (lf 8117459206319666413624) (lf 5033385995)) (node (lf 32439284424723) (lf 1117005965339246620) (lf 32439284424723) (lf 32439284424723)) (node (lf 1794139) (lf 1004392885984198664) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 882782501905924104) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 16107462768) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 102258876825652) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925283) (lf 127556167762024) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 1062940780920668198) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164998020038606868) (lf 819738698689249304) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705568800) (lf 1008908577555349562) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 1098983323445657636) (lf 16846266603) (lf 16846266603)) (node (lf 3457325) (lf 6125057704176870785044) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 9003056033251550101540) (lf 4630683653)) (node (lf 1515657) (lf 9298275989428408090648) (lf 1515657) (lf 1515657)) (node (lf 131405532717199) (lf 1080987063388209228) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867061) (lf 1098986074036666436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9463480452) (lf 10939269172) (lf 8117459208518689669180) (lf 9463480452)) (node (lf 31339638579221) (lf 11677368366) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555817037) (lf 909801897895477256) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366077) (lf 6936714436824497684488) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 83572547584016) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393243) (lf 117661166649396) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443580645) (lf 1004400583371014164) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 990889783952375858) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 9150368770466037219352) (lf 1826971) (lf 1826971)) (node (lf 125357748953282) (lf 622656) (lf 125357748953282) (lf 125357748953282)) (node (lf 8389501005) (lf 1062954526560845862) (lf 8389501005) (lf 8389501005)) (node (lf 3522875) (lf 7305712375291212873748) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 6936804527508742930474) (lf 2617368583)) (node (lf 1053944578863022218) (lf 1116992771199516700) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026216531) (lf 136353804124246) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 990902975072010314) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 1335360) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299797) (lf 927851486078681134) (lf 64325524299797) (lf 64325524299797)) (node (lf 16913268957) (lf 122605479755796) (lf 16913268957) (lf 16913268957)) (node (lf 141304224522429) (lf 765693309909024788) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 31337759285257) (lf 79169132593168) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504349) (lf 16643981364) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912794663) (lf 1004423673115541524) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 945859285236727868) (lf 3375377) (lf 3375377))) (node (node (lf 6510092321) (lf 819738699360550936) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489772093634) (lf 16912449600) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 860288695843356722) (lf 7449731119) (lf 7449731119)) (node (lf 3211591) (lf 8707745989688981749780) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188963496839159814) (lf 89619861766160) (lf 8560136024794692288562) (lf 1188963496839159814)) (node (lf 11745452175) (lf 138546787123228) (lf 11745452175) (lf 11745452175)) (node (lf 135804116164759) (lf 9298167939321234718810) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121131065) (lf 1062970465587028060) (lf 8121131065) (lf 8121131065))) (node (node (lf 10805715085) (lf 622659) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418967) (lf 131953073193006) (lf 135801968418967) (lf 135801968418967)) (node (lf 942181) (lf 103363489030204) (lf 942181) (lf 942181)) (node (lf 974959) (lf 846766899294863396) (lf 974959) (lf 974959))) (node (node (lf 1269787) (lf 963880281084444688) (lf 1269787) (lf 1269787)) (node (lf 16912982202) (lf 13423263798) (lf 16912982202) (lf 16912982202)) (node (lf 136904835915977) (lf 882810541331480612) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 1098987170125742150) (lf 3359007) (lf 3359007))) (node (node (lf 10773348927598900822020) (lf 1116976278525181976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 131954818023500) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723048) (lf 1004418177973239864) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539279) (lf 7231889378995314442276) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 90117) (lf 3293523) (lf 8560090981101837107236) (lf 90117)) (node (lf 56628540203047) (lf 963880281621315608) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918146) (lf 14631370842) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194345) (lf 1062950674377728056) (lf 16175194345) (lf 16175194345))) (node (node (lf 13490004103) (lf 927831143100301328) (lf 9003056040948131495986) (lf 13490004103)) (node (lf 96218744414351) (lf 119860189937692) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 9298276037806919712880) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554745) (lf 1062977070374420584) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 9150593962542034059310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 108861047169094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105567) (lf 990882087370981412) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 1008885487811264528) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 1116992771199696950) (lf 532543) (lf 532543)) (node (lf 15638241481) (lf 1004411579561197604) (lf 15638241481) (lf 15638241481)) (node (lf 3195173) (lf 1098989369148997706) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3408225) (lf 8707709969688055742500) (lf 1335431)) (node (lf 1368201) (lf 123155503644696) (lf 1368201) (lf 1368201)) (node (lf 1695823) (lf 14630469708) (lf 1695823) (lf 1695823)) (node (lf 111830139851395719213236274) (lf 945863686705791044) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13624254603) (lf 102265520603164) (lf 8117513249515194957880) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 16643981340) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139091) (lf 1004400582565707784) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 1044912088491556872) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004465171) (lf 981902379597906006) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622809) (lf 5100798004) (lf 16711622809) (lf 16711622809)) (node (lf 7315726437) (lf 129757338501228) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 891806194103533610) (lf 8658067521) (lf 8658067521))) (node (node (lf 516123) (lf 1008889885857382424) (lf 516123) (lf 516123)) (node (lf 1614019) (lf 123157785346106) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 1004403883113906214) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 7231862348601457147924) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 6789203551122010554406) (lf 10000375941)) (node (lf 1400875) (lf 11677319196) (lf 1400875) (lf 1400875)) (node (lf 16175079631) (lf 1135043453861691468) (lf 16175079631) (lf 16175079631)) (node (lf 13724936101522781798452) (lf 1004423676470984774) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3154255887) (lf 13087719478) (lf 9003056046445689634876) (lf 3154255887)) (node (lf 29140480991253) (lf 100067235512366) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057741) (lf 1004423672310235144) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067245805) (lf 8707628889501600137224) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282175639) (lf 79169132396560) (lf 12282175639) (lf 12282175639)) (node (lf 7010609527555859234970) (lf 622644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676901) (lf 1004406080929234964) (lf 15906676901) (lf 15906676901)) (node (lf 3195139) (lf 882806691430170680) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627507527822) (lf 109961363750936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 138546787221568) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 860288695306485802) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473729) (lf 7231952420594004721684) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 7231970447087142141994) (lf 13355786375)) (node (lf 7315365925) (lf 1008908577555300380) (lf 7315365925) (lf 7315365925)) (node (lf 12470512453668770955282) (lf 131956428636256) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130743) (lf 1062960575552520266) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784712) (lf 136350381572160) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 1117002670428586030) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 91268861124646) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 891794099475628052) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84122774184073) (lf 100065222246416) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 1135039055815114804) (lf 4362575925) (lf 4362575925)) (node (lf 16040911015) (lf 1062930883168428052) (lf 16040911015) (lf 16040911015)) (node (lf 3522835) (lf 891820487754694724) (lf 3522835) (lf 3522835))) (node (node (lf 303139) (lf 8855256894083166552088) (lf 303139) (lf 303139)) (node (lf 13490512069) (lf 1080987063388209216) (lf 13490512069) (lf 13490512069)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 8707854076080038838292) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 90119) (lf 3277145) (lf 7231952429390097743908) (lf 90119)) (node (lf 10847144912192639614982) (lf 10201169944) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 16913072252) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177961) (lf 891817742196850748) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268844169) (lf 981874338628845584) (lf 8117414170323392626744) (lf 10268844169)) (node (lf 1974447) (lf 622620) (lf 1974447) (lf 1974447)) (node (lf 8120885273) (lf 122610311200831) (lf 8120885273) (lf 8120885273)) (node (lf 141303956185273) (lf 1099008066416705644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 82814444134824463330082835) (lf 1080977171206242382) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772813337) (lf 109963377033268) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 122609103634506) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 765703205513674790) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 123154966773776) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 136351656640566) (lf 1564859) (lf 1564859)) (node (lf 16712016073) (lf 990896932388569124) (lf 16712016073) (lf 16712016073)) (node (lf 3162407) (lf 1098993767195508818) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3514795) (lf 9002893903664964468772) (lf 1335443)) (node (lf 15637733513) (lf 8855401009271242670104) (lf 15637733513) (lf 15637733513)) (node (lf 13893198023) (lf 16912449612) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 1004423676336767044) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 1597468) (lf 8707854095871248138296) (lf 13624369291)) (node (lf 837769598262853778) (lf 1117012562409111580) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855819) (lf 882810539452432392) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 6567707497755597504520) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836931262867980292) (lf 1135026963804553306) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665754) (lf 123151745286196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 860277698713649172) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 1062942979943923754) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 6862972505321892069400) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 113263120072768) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 1004410480183771174) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 9002749779680795328532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 8560118003799113007142) (lf 13221666949)) (node (lf 58827831894059) (lf 13422198812) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174882961) (lf 131955220676686) (lf 16174882961) (lf 16174882961)) (node (lf 1135043461982863588) (lf 1062958376529264710) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 102265520652346) (lf 9003056050843736145988) (lf 5301985295)) (node (lf 33538930286613) (lf 927837185984954414) (lf 33538930286613) (lf 33538930286613)) (node (lf 12839492374438441861196) (lf 1062954524547579912) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 139105067180221) (lf 8707691939896383438856) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282159239) (lf 1008885487810871312) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 138546787221556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041038983332) (lf 891794096455729172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 990893082487259192) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 963853888912785432) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 1117005965339246656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 138554573168868) (lf 1004411579963850794) (lf 138554573168868) (lf 138554573168868)) (node (lf 3178821) (lf 7231970434992514236436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 6936804531906789441586) (lf 13355901063)) (node (lf 164933992415268) (lf 5100797980) (lf 164933992415268) (lf 164933992415268)) (node (lf 1089990970752647314) (lf 138554572243056) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 1004423677276291154) (lf 16577781943) (lf 16577781943))) (node (node (lf 149535729000456) (lf 13422395459) (lf 149535729000456) (lf 149535729000456)) (node (lf 101717107957927) (lf 1008901980485681198) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 105015306977330) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 1044916486806503444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101715094446217) (lf 927820693310537744) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389140541) (lf 100060658925622) (lf 8389140541) (lf 8389140541)) (node (lf 1908841) (lf 860278799299035172) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 1044942875085570116) (lf 3293461) (lf 3293461))) (node (node (lf 1351843) (lf 109961363849240) (lf 1351843) (lf 1351843)) (node (lf 13490512009) (lf 1135039055815114816) (lf 13490512009) (lf 13490512009)) (node (lf 16040714415) (lf 1098983324385181746) (lf 16040714415) (lf 16040714415)) (node (lf 3293515) (lf 6567788577942053109796) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 8560118002699601379364) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 1116976278525280280) (lf 12282290311) (lf 12282290311)) (node (lf 1053962173196812426) (lf 1117015866312949856) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952553) (lf 1044957721713770556) (lf 17248952553) (lf 17248952553))) (node (node (lf 1138699) (lf 89620398735384) (lf 7453367412465659838520) (lf 1138699)) (node (lf 32439284441139) (lf 136347495530524) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549304248956272664) (lf 666607518017028104) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1121531563521933496) (lf 801717708613107720) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161191059) (lf 14631329882) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 1008906378532012084) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 120959097995356) (lf 1892515) (lf 1892515)) (node (lf 2023615) (lf 882796795825520678) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875818004) (lf 9150548910053085855760) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11806492703664705601592) (lf 109963645550650) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 1062954526426628132) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 1062977064804384872) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 8560280132286187012132) (lf 2483101701)) (node (lf 12416491657) (lf 9298167903037351002136) (lf 12416491657) (lf 12416491657)) (node (lf 13893165199) (lf 1008926169741606988) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 1062957277017636932) (lf 16846315699) (lf 16846315699))) (node (node (lf 79174300680324) (lf 11678277678) (lf 9003074058645175894072) (lf 79174300680324)) (node (lf 8929061901273685835922) (lf 837765192095268910) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 891787499385962504) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 9002677715489687502856) (lf 2072701) (lf 2072701))) (node (node (lf 10000416900) (lf 684626311687372816) (lf 10000416900) (lf 10000416900)) (node (lf 138001394393267) (lf 13422395444) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564517) (lf 860280997248581652) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 882803392895287346) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 95667712540696) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 131954818023488) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930637) (lf 1004418176765280294) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 6789203541226405904404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3178869) (lf 9002857875967457067046) (lf 1006706695)) (node (lf 837765199679471754) (lf 138546787024924) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131956429406352) (lf 119861129461846) (lf 131956429406352) (lf 131956429406352)) (node (lf 138554908754148) (lf 1099000917913403462) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222795) (lf 13423108160) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 1116988373153087534) (lf 64325255864341) (lf 64325255864341)) (node (lf 138553499295962) (lf 1099000913752653832) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224719037) (lf 9003074032256896827400) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253401) (lf 95667175669776) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 14630469684) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 945837291984273428) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 882808890453426236) (lf 3211529) (lf 3211529))) (node (node (lf 6509830169) (lf 1116976278525083672) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 15033172032) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 1044957720505810986) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 9002857866071852417044) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 8707691962986127622194) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 123151745286172) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5839151127) (lf 8855446079352376918102) (lf 5839151127) (lf 5839151127)) (node (lf 8658034805) (lf 1062972121699680338) (lf 8658034805) (lf 8658034805))) (node (node (lf 9731940489) (lf 113260637044812) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 9298086850338686091310) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304993) (lf 101164465774648) (lf 15101304993) (lf 15101304993)) (node (lf 1056879) (lf 765702106002047012) (lf 1056879) (lf 1056879))) (node (node (lf 828746454143238280) (lf 109960827076624) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570810909) (lf 1116992771199598646) (lf 68723570810909) (lf 68723570810909)) (node (lf 1621361843598311524) (lf 1004400584444756004) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473693) (lf 990900779068653638) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 981868287690801176) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 117661166649420) (lf 128106595131529) (lf 128106595131529)) (node (lf 70926084186217) (lf 1004410481391730744) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408207) (lf 9002758795676143108132) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3244381) (lf 7305757420083579682852) (lf 1335429)) (node (lf 12416508069) (lf 8265069170114444247064) (lf 12416508069) (lf 12416508069)) (node (lf 59929625469003) (lf 13825065036) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679251) (lf 891820491177246788) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 1008913529116033048) (lf 8707755016679445807160) (lf 5033517067)) (node (lf 63225878470707) (lf 14362001436) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 860278797419986952) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 891789701160681480) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 16107724912) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 109963645501492) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 127552744915039) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 1098969577939697702) (lf 2105473) (lf 2105473))) (node (node (lf 10478164998020239958036) (lf 83567178907672) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 565315) (lf 1116994970222854202) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 1004396186532397094) (lf 15906726091) (lf 15906726091)) (node (lf 3506477) (lf 6272631656766815633428) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 9003074047650059616292) (lf 4630814725)) (node (lf 1908921) (lf 95661001654300) (lf 1908921) (lf 1908921)) (node (lf 8781650092016033906830) (lf 1117015860944044108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 909835989198389318) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9664831620) (lf 123156241842228) (lf 8707755018878469062716) (lf 9664831620)) (node (lf 64325255864371) (lf 1008901980485484590) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057755) (lf 1004413776705437704) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 8560027915313891016712) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838675991) (lf 7895891089861657165840) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 119860189937716) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 860288693830090772) (lf 15638241477) (lf 15638241477)) (node (lf 17248952545) (lf 1044932979480920114) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 9297942723055982067736) (lf 1237135) (lf 1237135)) (node (lf 109964384813188) (lf 117653516156992) (lf 109964384813188) (lf 109964384813188)) (node (lf 110016824881924623630630988) (lf 1062972118746890278) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3350935) (lf 8560090972305744085012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 7231952432688632627242) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 102258876825628) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026183699) (lf 123159932829786) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 1004423676739420234) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 1597504) (lf 13892968591) (lf 13892968591)) (node (lf 64324987297813) (lf 13423198254) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 105014367453220) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 801722106928054292) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1677893641) (lf 109960826880016) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860085) (lf 16912449588) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040927463) (lf 1044940126843371540) (lf 16040927463) (lf 16040927463)) (node (lf 3408145) (lf 990895281510514748) (lf 3408145) (lf 3408145))) (node (node (lf 10805780625) (lf 900819991233216536) (lf 10805780625) (lf 10805780625)) (node (lf 7896134315035445444742) (lf 1008923970718318656) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194347) (lf 860290894866645042) (lf 16175194347) (lf 16175194347)) (node (lf 3227975) (lf 9002893894868871446548) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188963496839159812) (lf 837759150552727568) (lf 9002857882564526833714) (lf 1188963496839159812)) (node (lf 16040452267) (lf 13422395420) (lf 16040452267) (lf 16040452267)) (node (lf 135804116066455) (lf 9298276025712291807322) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658034793) (lf 1062972122370768988) (lf 8658034793) (lf 8658034793))) (node (node (lf 1187981) (lf 1597516) (lf 1187981) (lf 1187981)) (node (lf 135801968320663) (lf 136351119769646) (lf 135801968320663) (lf 135801968320663)) (node (lf 876647) (lf 107764958462020) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 882795696313892900) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 981894679593959440) (lf 3959660571) (lf 3959660571)) (node (lf 16912982202) (lf 1117002670965456950) (lf 16912982202) (lf 16912982202)) (node (lf 16712016103) (lf 882795693293994020) (lf 16712016103) (lf 16712016103)) (node (lf 3473695) (lf 945866981818122314) (lf 3473695) (lf 3473695))) (node (node (lf 15369281669) (lf 1134990677303099416) (lf 15369281669) (lf 15369281669)) (node (lf 50033081294923) (lf 136352864600140) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200706664) (lf 990893079265796152) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162451) (lf 6789203550022498926628) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155653) (lf 3342675) (lf 8707664933691781955620) (lf 155653)) (node (lf 10846928735012479320070) (lf 1008916277895102488) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 15034024032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974511) (lf 1098983324787834936) (lf 1974511) (lf 1974511))) (node (node (lf 10268778629) (lf 10939924496) (lf 7231970454783723536440) (lf 10268778629)) (node (lf 131403384971407) (lf 123158724870172) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 105014367084580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 1099005865245966440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570207763) (lf 963883583041880142) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 9298167915131978907694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 122608835199046) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 1044925282899525668) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 113259361976336) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 119858981978166) (lf 516155) (lf 516155)) (node (lf 136905372803273) (lf 909832139095752740) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260709) (lf 990907376138420306) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3440993) (lf 9002857874867945439268) (lf 1204363)) (node (lf 1908903) (lf 131951596797976) (lf 1908903) (lf 1908903)) (node (lf 12322848423038629232654) (lf 15033172044) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577896691) (lf 945863680263340100) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 10939269148) (lf 8707809059874974351416) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 16912449564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439131) (lf 860288693024784392) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 1062926487001071624) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004497941) (lf 1080981571400237142) (lf 29139004497941) (lf 29139004497941)) (node (lf 136351858475160) (lf 113254932676660) (lf 136351858475160) (lf 136351858475160)) (node (lf 7852597349) (lf 134153237528692) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 909820592613048362) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 1116976278524887064) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 9150593969139103825978) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 860290894061338662) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 7305649324896429572116) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 6936777503711955402790) (lf 11074117765)) (node (lf 3959808043) (lf 100059182432284) (lf 3959808043) (lf 3959808043)) (node (lf 15101190289) (lf 117661569302606) (lf 15101190289) (lf 15101190289)) (node (lf 13724936103172250566708) (lf 1044943978019749958) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301739535) (lf 1008906383028650038) (lf 9003074060844199149628) (lf 5301739535)) (node (lf 64324987412517) (lf 9150404811357684154414) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555702301) (lf 1044940126038065160) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245789) (lf 9002812823478508863496) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429659287) (lf 109960826683408) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029098) (lf 117653516156980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547845) (lf 882810540257738772) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 891813890684928056) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 83567984410648) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511682) (lf 13825065024) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131957302051044) (lf 882810541734133802) (lf 131957302051044) (lf 131957302051044)) (node (lf 3506497) (lf 8560117993903508357140) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 9002857878166480322602) (lf 11208351879)) (node (lf 164930771042340) (lf 1116994970222805020) (lf 164930771042340) (lf 164930771042340)) (node (lf 1089990970954113218) (lf 136354475212896) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 1062960569982378058) (lf 16577880279) (lf 16577880279))) (node (node (lf 149534722342920) (lf 138549404860480) (lf 149534722342920) (lf 149534722342920)) (node (lf 30239992635415) (lf 1135017068938100782) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 122606687715366) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 909808497985142804) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101715094462613) (lf 9150404794865009737744) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738221977629) (lf 102266795671606) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 1062972117538930708) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 909834886264209476) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 9150404799263056248856) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 1117015860944044096) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 1044940128856637490) (lf 16040943791) (lf 16040943791)) (node (lf 3195211) (lf 9003001981259928535060) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155655) (lf 3293529) (lf 7305739405685070168100) (lf 155655)) (node (lf 12282355879) (lf 963853888912982040) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173398212802) (lf 1008923977697722454) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248952557) (lf 1004411581171810364) (lf 17248952557) (lf 17248952557))) (node (node (lf 13490069641) (lf 1008895936393117712) (lf 8560136028093227171896) (lf 13490069641)) (node (lf 1974417) (lf 117653516156956) (lf 1974417) (lf 1974417)) (node (lf 8120967193) (lf 105012756807688) (lf 8120967193) (lf 8120967193)) (node (lf 1153058410315284712) (lf 666609719791747080) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 1135020366734786638) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 100060658843700) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 115461539856466) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 801732002532704294) (lf 2056383) (lf 2056383))) (node (node (lf 981886983751221386) (lf 131951059927056) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564855) (lf 9150593966940080570422) (lf 1564855) (lf 1564855)) (node (lf 9150666052579048063176) (lf 1004423674189283364) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260711) (lf 1044956069225103452) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 8560181053094384680996) (lf 7158066364012550996100)) (node (lf 1515685) (lf 9150566928849641881624) (lf 1515685) (lf 1515685)) (node (lf 16040714443) (lf 981902372551442508) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 1044942878508122180) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 117660831105052) (lf 9003002001051137835064) (lf 13624500363)) (node (lf 1089973376620322978) (lf 1117015860944044060) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675210) (lf 882780300131205128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 6789068426640514777096) (lf 16846250203) (lf 16846250203))) (node (node (lf 83572884127876) (lf 1135039058432458864) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 131948912050228) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 1004392886789505044) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 1098971776962953258) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 783709902341521432) (lf 1319055) (lf 1319055)) (node (lf 1459221259950268482) (lf 1638464) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 68727060930667) (lf 891817740720455718) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473719) (lf 6567788569145960087572) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221798021) (lf 3506545) (lf 8707691956389057855526) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 426012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131956429406408) (lf 136353267253326) (lf 131956429406408) (lf 131956429406408)) (node (lf 1135043461982863588) (lf 1062958370959122502) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956875) (lf 13087752250) (lf 9003074065242245660740) (lf 9731956875)) (node (lf 64325524332597) (lf 11677466670) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103322218715) (lf 1062924286098661384) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067049149) (lf 9002839845076273135624) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642887) (lf 1080943082922541072) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 13825065012) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 1004411578487455764) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 1044936278015803448) (lf 3326211) (lf 3326211))) (node (node (lf 6509830173) (lf 981868287690702872) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 1135020364117164096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1004423674591936554) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 8117414150532183326740) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 7305739413381651562546) (lf 13356032135)) (node (lf 1433647) (lf 113254932676636) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 138555109113976) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 1044950575089516626) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956877) (lf 1638595) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 113261375242286) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 122607493021746) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 1062930885316018196) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6789122479188201341064) (lf 9664200720) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 12214337590) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044900) (lf 1004393987374891044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326229) (lf 1062957273595084868) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 83567984508952) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 1135043453861691456) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855513644349823500462) (lf 860290895269298232) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342667) (lf 6789149506826970382372) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 8707691955289546227748) (lf 1106053)) (node (lf 15503646887) (lf 1134990677303197720) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 1135030264822464608) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974505) (lf 1062972120223285308) (lf 1974505) (lf 1974505))) (node (node (lf 2885804043) (lf 109962102767640) (lf 8117450199120411656248) (lf 2885804043)) (node (lf 63225610018867) (lf 138546787221532) (lf 63225610018867) (lf 63225610018867)) (node (lf 189124053745688) (lf 860277697908342792) (lf 189124053745688) (lf 189124053745688)) (node (lf 1153058410315186360) (lf 828739306377379848) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 1080963973643681844) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 120955675074652) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 909818393589792806) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 9150593946049359642640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 102259682181178) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 1062939679261450276) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 1099005861823414376) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 9003001990056021557284) (lf 4630585349)) (node (lf 15637880997) (lf 9150666008041444212760) (lf 15637880997) (lf 15637880997)) (node (lf 16040714383) (lf 1117012562409111628) (lf 16040714383) (lf 16040714383)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 79174300680324) (lf 13087653934) (lf 8707746011679214305340) (lf 79174300680324)) (node (lf 33538930286643) (lf 95661807009838) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956382669815962) (lf 1004411577682149384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 6272631650169745866760) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10201768068) (lf 6715299469142098378768) (lf 10201768068) (lf 10201768068)) (node (lf 103916399583387) (lf 113263120072756) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778560549) (lf 1004396185324437524) (lf 6778560549) (lf 6778560549)) (node (lf 17249050849) (lf 891810592150044722) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269903) (lf 7895990173451506008088) (lf 1269903) (lf 1269903)) (node (lf 11953940561512599404548) (lf 136352864600128) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8389533805) (lf 1004423674323501094) (lf 8389533805) (lf 8389533805)) (node (lf 3440955) (lf 6936777493816350752788) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3195253) (lf 9003074048749571244070) (lf 2617319431)) (node (lf 1053944579064422562) (lf 100059853537308) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131956429357200) (lf 123159664394326) (lf 131956429357200) (lf 131956429357200)) (node (lf 138555110105316) (lf 945866978798223434) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13892706443) (lf 10939367488) (lf 13892706443) (lf 13892706443)) (node (lf 33538661720085) (lf 1135002771931004974) (lf 33538661720085) (lf 33538661720085)) (node (lf 138553499295962) (lf 105013293711380) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224653533) (lf 738671712144752660) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13745439023113) (lf 819734300642934800) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311931) (lf 15033172020) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 1004418175557320724) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 891816089708183612) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 1134990677303001112) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 16107044928) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584210991) (lf 1098983323848310826) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 7453367392674450538516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188959098322862084) (lf 3539327) (lf 9002839868166017318962) (lf 1188959098322862084)) (node (lf 11142328850567594819598) (lf 131948912050204) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164807) (lf 9150666042126304673878) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121131113) (lf 1099000918718709842) (lf 8121131113) (lf 8121131113))) (node (node (lf 9731940489) (lf 622627) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 119858445107246) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564941984) (lf 122607895674936) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007735) (lf 801730903021076516) (lf 1007735) (lf 1007735))) (node (node (lf 828750302635278472) (lf 927851484065415184) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107741) (lf 1135007169977516086) (lf 8389107741) (lf 8389107741)) (node (lf 1621361844068098150) (lf 860288694903832612) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3490077) (lf 1044943974597197894) (lf 3490077) (lf 3490077))) (node (node (lf 3557072901) (lf 1008889885857677336) (lf 3557072901) (lf 3557072901)) (node (lf 15638012041) (lf 119860189937740) (lf 15638012041) (lf 15638012041)) (node (lf 1657386792662171752) (lf 1004411580903374904) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3457359) (lf 6789167521225479897124) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 7748479277853414228004) (lf 1597573)) (node (lf 11208532105) (lf 9150512885654113337368) (lf 11208532105) (lf 11208532105)) (node (lf 59929625468997) (lf 1008919572671742028) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679219) (lf 1004411581708681284) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 1116982327987077144) (lf 9002902921859335503928) (lf 9597722763)) (node (lf 63225878437907) (lf 14630469660) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961242) (lf 747672311309844488) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 909804099670196232) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161436819) (lf 16643981347) (lf 14161436819) (lf 14161436819)) (node (lf 12416639129) (lf 12482723892) (lf 12416639129) (lf 12416639129)) (node (lf 1990819) (lf 127558315245672) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 828755799320231978) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 927825091356753944) (lf 270363) (lf 270363)) (node (lf 581699) (lf 1135009369000771642) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 860285396503117862) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 6567779561946705330196) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3260777) (lf 6789167522324991524902) (lf 9463472261)) (node (lf 1908873) (lf 95661806960668) (lf 1908873) (lf 1908873)) (node (lf 15101190345) (lf 1135030259721961548) (lf 15101190345) (lf 15101190345)) (node (lf 112434676557187077582389300) (lf 909835982755938374) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1171471) (lf 131952334995508) (lf 8560280145480326545468) (lf 1171471)) (node (lf 33538661834789) (lf 1135002771930906670) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555816989) (lf 945830694914506760) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 8707601867903835865096) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 8264825971336519286800) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 123158724870196) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241445) (lf 828743701672427540) (lf 15638241445) (lf 15638241445)) (node (lf 1157563659344281824) (lf 1062947377990434866) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1564823) (lf 819738698689445912) (lf 1564823) (lf 1564823)) (node (lf 1026930679425286276) (lf 123151745384512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091627) (lf 1098983323579875366) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375425) (lf 8707664924895688933396) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 7305739408983605051434) (lf 9597689991)) (node (lf 4093992997) (lf 109963645501468) (lf 4093992997) (lf 4093992997)) (node (lf 12470512453668972421186) (lf 131956025983066) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130803) (lf 1044946177043005514) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 119857706909760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593337364) (lf 963880283097710638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794719) (lf 90169349496868) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 828743704692326420) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3825410069) (lf 9664102416) (lf 3825410069) (lf 3825410069)) (node (lf 4094124061) (lf 1008923970718318644) (lf 4094124061) (lf 4094124061)) (node (lf 16577798375) (lf 1044916484390510612) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 1044938477039059004) (lf 3457297) (lf 3457297))) (node (node (lf 15100813465) (lf 819738700165857304) (lf 15100813465) (lf 15100813465)) (node (lf 8486430125394151096454) (lf 1080981565829988416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 882810542271004722) (lf 16175194343) (lf 16175194343)) (node (lf 3260743) (lf 9002902902068126203924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 84122371432583) (lf 89619861864464) (lf 9002893911361545863218) (lf 84122371432583)) (node (lf 11745419407) (lf 113263120072732) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951430) (lf 9150666047623862812768) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121032761) (lf 1099000919389798492) (lf 8121032761) (lf 8121032761))) (node (node (lf 1187977) (lf 117660831105100) (lf 1187977) (lf 1187977)) (node (lf 7010591510958326464662) (lf 138550143057966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 107761535541316) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 891802895568650276) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 1008916277358231568) (lf 6107144219) (lf 6107144219)) (node (lf 16912982202) (lf 1135017069474971702) (lf 16912982202) (lf 16912982202)) (node (lf 15638257865) (lf 1004410480049553444) (lf 15638257865) (lf 15638257865)) (node (lf 3490079) (lf 990902978091909194) (lf 3490079) (lf 3490079))) (node (node (lf 125355399856260) (lf 109961363947544) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829174317131) (lf 13826064462) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192107241) (lf 1004423675531460664) (lf 132507192107241) (lf 132507192107241)) (node (lf 3195219) (lf 6936777502612443775012) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 9002812838871671652388) (lf 286725)) (node (lf 10847144912193109418018) (lf 1080973871933161496) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291233316286277107722) (lf 16107765872) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 141303419347177) (lf 1099000916973879352) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 110511187370117) (lf 13087408144) (lf 7305757431078695960632) (lf 110511187370117)) (node (lf 8781505959233624260750) (lf 136352864600092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120967255) (lf 122606687084582) (lf 8120967255) (lf 8120967255)) (node (lf 141303956283625) (lf 1099005867393450088) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422773267) (lf 981897979403911246) (lf 3422773267) (lf 3422773267)) (node (lf 1515577) (lf 837769590141796404) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 111063493345354) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 1062939681409040420) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 117657408552976) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 123157516910646) (lf 516151) (lf 516151)) (node (lf 16712081641) (lf 945860936114782244) (lf 16712081641) (lf 16712081641)) (node (lf 3309861) (lf 1044950571666964562) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3473761) (lf 8560172045895129923620) (lf 1335435)) (node (lf 12416508041) (lf 136349643374616) (lf 12416508041) (lf 12416508041)) (node (lf 12322920488879339945998) (lf 16107044940) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 1004418178778546244) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 10939367452) (lf 9002956965054864048184) (lf 13624270987)) (node (lf 102816619585683) (lf 981902372551442460) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139083) (lf 828737104602660872) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 1098955284020101128) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182728842672787832836) (lf 1135024766928781398) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1531963) (lf 524340) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 134149814779999) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 990885385905864746) (lf 8658034785) (lf 8658034785))) (node (node (lf 86441664369572614215221262) (lf 1134990677302804504) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 9298276008120105762874) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 1004406082137194534) (lf 15772246187) (lf 15772246187)) (node (lf 3326259) (lf 8560027921910960783380) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 6936804525309719674918) (lf 13221601413)) (node (lf 3154468875) (lf 102258474123292) (lf 3154468875) (lf 3154468875)) (node (lf 16175079625) (lf 119860592590926) (lf 16175079625) (lf 16175079625)) (node (lf 139104933028083) (lf 1044943972181205062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723147) (lf 1116992774085738550) (lf 8560280149878373056580) (lf 5301723147)) (node (lf 64324987412501) (lf 837765192497971246) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 1044909887320743944) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 6936804508817045258248) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159251) (lf 927820693310242832) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 123151745384500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547813) (lf 882786897200971796) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 909828289194442808) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 927825091356950552) (lf 2214830105) (lf 2214830105)) (node (lf 12027664488512300269574) (lf 963883575726948416) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 138554573168874) (lf 882798991828877354) (lf 138554573168874) (lf 138554573168874)) (node (lf 3522881) (lf 8707691946493453205524) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 8707746001783609655338) (lf 13355835527)) (node (lf 164933992267812) (lf 1135009369000722460) (lf 164933992267812) (lf 164933992267812)) (node (lf 981902380672499858) (lf 138553498501216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 1062972121162809418) (lf 16577880247) (lf 16577880247))) (node (node (lf 149535729000462) (lf 13422395427) (lf 149535729000462) (lf 149535729000462)) (node (lf 93696104730989123407855638) (lf 927837185985052718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 105014770106410) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 945837295004172308) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88520954912905) (lf 102264245534736) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311925) (lf 8043618185729653817398) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 1098983322371915796) (lf 16577781927) (lf 16577781927)) (node (lf 3195157) (lf 945863683283238980) (lf 3195157) (lf 3195157))) (node (node (lf 352291) (lf 9297978751853001097240) (lf 352291) (lf 352291)) (node (lf 110514274869385) (lf 1135030259721961536) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 1044957721042681906) (lf 16040911055) (lf 16040911055)) (node (lf 3244363) (lf 9003056024455457079316) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 7453313358275015016484) (lf 155659)) (node (lf 11745419399) (lf 1008889885857775640) (lf 11745419399) (lf 11745419399)) (node (lf 981897982089117834) (lf 1117010368754810966) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952557) (lf 1004423675799896124) (lf 17248952557) (lf 17248952557))) (node (node (lf 13490135177) (lf 1080953530431176720) (lf 8707709980683172020280) (lf 13490135177)) (node (lf 16107552912) (lf 119852807847964) (lf 16107552912) (lf 16107552912)) (node (lf 189124053827670) (lf 76974941528072) (lf 189124053827670) (lf 189124053827670)) (node (lf 9445854497302812360888) (lf 738667313829806088) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 12214255668) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 115458116935762) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 828753600296976422) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 136349106503696) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 9150666024534118629430) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 1044940127917113380) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 1062970467734618204) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3162467) (lf 9002902910864219226148) (lf 1089541)) (node (lf 1351817) (lf 8855446045267516456984) (lf 1351817) (lf 1351817)) (node (lf 13893197967) (lf 1008923970718318668) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 1044942872669577284) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 123156241842204) (lf 8707908139066776682552) (lf 7453250302387237781643)) (node (lf 1089971177395601554) (lf 1135030259721961500) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 1004410478170505224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 6936642379230459625480) (lf 16846250171) (lf 16846250171))) (node (node (lf 10201768082) (lf 1135043456478969976) (lf 10201768082) (lf 10201768082)) (node (lf 103916399648939) (lf 136347495432244) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693605) (lf 860278798225293332) (lf 7315693605) (lf 7315693605)) (node (lf 8657838145) (lf 828760197366743090) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564833) (lf 900815593186639896) (lf 1564833) (lf 1564833)) (node (lf 1459208065340948484) (lf 117661166649408) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7584194667) (lf 1004411579695415334) (lf 7584194667) (lf 7584194667)) (node (lf 3522871) (lf 6936723450620822208532) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7231862348606289805445) (lf 3539313) (lf 9002839861568947552294) (lf 7231862348606289805445)) (node (lf 102816082649227) (lf 123151745187868) (lf 102816082649227) (lf 102816082649227)) (node (lf 123159128375440) (lf 9150593980134220103758) (lf 123159128375440) (lf 123159128375440)) (node (lf 138555110105330) (lf 1062972120894373958) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9731956871) (lf 1008908582051905594) (lf 8707908158857985982556) (lf 9731956871)) (node (lf 31339638464533) (lf 1008901980485582894) (lf 31339638464533) (lf 31339638464533)) (node (lf 138553499295962) (lf 1062972116733624328) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224719085) (lf 8117414143935113560072) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 783705504295010320) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 1008919572671742004) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449944167) (lf 909808494965243924) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 1062950676525318200) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 1008889885857579032) (lf 2214797329) (lf 2214797329)) (node (lf 118211393167559) (lf 14362001472) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211051) (lf 1044940128319766570) (lf 7584211051) (lf 7584211051)) (node (lf 3227973) (lf 8560136008302017871892) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 8117396152626348228658) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 524316) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 8265123247394833252438) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 1044957723190165586) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956873) (lf 117661167542358) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 8265069182209072152622) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695200) (lf 101164465512504) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 1098959682335047700) (lf 1056891) (lf 1056891))) (node (node (lf 720660063086346376) (lf 1008885487811166224) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094074909) (lf 1008906378532094006) (lf 4094074909) (lf 4094074909)) (node (lf 13282196226605860044900) (lf 860280998322323492) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 1098986070614114372) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 927825091357048856) (lf 1400995) (lf 1400995)) (node (lf 15638012101) (lf 113263120072780) (lf 15638012101) (lf 15638012101)) (node (lf 1974385) (lf 882810542673657912) (lf 1974385) (lf 1974385)) (node (lf 3391821) (lf 6936723459416915230756) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 9002839860469435924516) (lf 1138821)) (node (lf 8486322024707295297670) (lf 113259898847256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 1117024662405972080) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105585) (lf 1098983325056270396) (lf 2105585) (lf 2105585))) (node (node (lf 5033287691) (lf 10200834072) (lf 8707746009480191049784) (lf 5033287691)) (node (lf 32439150206995) (lf 13825064988) (lf 32439150206995) (lf 32439150206995)) (node (lf 189124053827608) (lf 738665112055087112) (lf 189124053827608) (lf 189124053827608)) (node (lf 1153058410180968632) (lf 846753704886894600) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 1116992771199516724) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925315) (lf 122610311594076) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 1044926382411153446) (lf 1958079) (lf 1958079))) (node (node (lf 10478164998020239958042) (lf 83566373601304) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11806492703664705601568) (lf 12482773050) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 1062972118612672548) (lf 16040960235) (lf 16040960235)) (node (lf 3391789) (lf 1099008060846669932) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 8707908128071660404772) (lf 2483200005)) (node (lf 15637717129) (lf 9298239960631389061144) (lf 15637717129) (lf 15637717129)) (node (lf 131405532717255) (lf 1135026961187029068) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 1062972120760156228) (lf 2007157) (lf 2007157))) (node (node (lf 9664831626) (lf 102265520603188) (lf 9002893916859104002108) (lf 9664831626)) (node (lf 31339638579237) (lf 109962840145966) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 909832137216704520) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 6567779555349635563528) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 684626312492679184) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 1638452) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906709733) (lf 860285395295158292) (lf 15906709733) (lf 15906709733)) (node (lf 17249018097) (lf 945853787678588978) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 8264925054926368129048) (lf 1564827) (lf 1564827)) (node (lf 125907571875973) (lf 138551887888448) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584194637) (lf 1044940128051331110) (lf 7584194637) (lf 7584194637)) (node (lf 3506491) (lf 7231925398996240449556) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 6936777505910978658346) (lf 4764803079)) (node (lf 1053937981793255562) (lf 12214255644) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 131955757547606) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1004418179181199434) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 113260637044800) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299813) (lf 109962840342574) (lf 64325524299813) (lf 64325524299813)) (node (lf 16913244378) (lf 81373256474644) (lf 16913244378) (lf 16913244378)) (node (lf 141304224653501) (lf 747678911399510036) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18143619751945) (lf 837748699420852240) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124085) (lf 16107044916) (lf 4094124085) (lf 4094124085)) (node (lf 7449927751) (lf 990873288258060308) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 909830488217698364) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 6863008534118911098904) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 16643981376) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960527) (lf 1099000916034355242) (lf 7449960527) (lf 7449960527)) (node (lf 3162439) (lf 8117450179329202356244) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188963496369373188) (lf 89619861569552) (lf 8117414167024857743410) (lf 1188963496369373188)) (node (lf 11745452199) (lf 136347495432220) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 9150593986731289870426) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 1044957723861254236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805715085) (lf 1335372) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418983) (lf 123156980039726) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 105015978065980) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 828752500785348644) (lf 1007727) (lf 1007727))) (node (node (lf 828750302635262088) (lf 13422952464) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1548474) (lf 109963377213494) (lf 1548474) (lf 1548474)) (node (lf 1621361844068098148) (lf 860290893927120932) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522845) (lf 1062958373106712646) (lf 3522845) (lf 3522845))) (node (node (lf 6778429477) (lf 1080947480969347096) (lf 6778429477) (lf 6778429477)) (node (lf 1044945627757707400) (lf 123158724870220) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657395039200723052) (lf 1004413779926663224) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490127) (lf 6936741473815424745508) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8117414159328276348964) (lf 1138823)) (node (lf 15637733541) (lf 117657945423896) (lf 15637733541) (lf 15637733541)) (node (lf 1495254456089550922) (lf 1117005965339246668) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 8255332403) (lf 909834883244310596) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403029131) (lf 1134996726496591896) (lf 8117477220718175928376) (lf 10403029131)) (node (lf 92484965266054652776169490) (lf 15033171996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104576584825608357357895706) (lf 1004393985495842824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 945832896689225736) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 16644595832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1135009369000722484) (lf 16711622839) (lf 16711622839)) (node (lf 8929278100447367282850) (lf 129755191017580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 846770197829746730) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 10200776728) (lf 270351) (lf 270351)) (node (lf 614467) (lf 13423296570) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 1004400584578973734) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 6789140490831622602772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 6936741474914936373286) (lf 10000343173)) (node (lf 15637880969) (lf 109962840096796) (lf 15637880969) (lf 15637880969)) (node (lf 16174932169) (lf 1117024657037197388) (lf 16174932169) (lf 16174932169)) (node (lf 13724936103172250681396) (lf 1004413780866187334) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1140973579) (lf 138549404860468) (lf 9003002003250161090620) (lf 1140973579)) (node (lf 33538661834773) (lf 6863008546213539004462) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398229021) (lf 1004418174752014344) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419772) (lf 9002749773083725561864) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893331) (lf 9150269686876188377104) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109979) (lf 131954818023476) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443613413) (lf 1004403881905946644) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 1098976175009464370) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 837753097467363352) (lf 1826967) (lf 1826967)) (node (lf 1026930679425286276) (lf 131948912148544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091621) (lf 1099000915765919782) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408193) (lf 9002812830075578630164) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 8560118005998136262698) (lf 10134560903)) (node (lf 7315218469) (lf 102259682131996) (lf 7315218469) (lf 7315218469)) (node (lf 12470404365078690807826) (lf 136354072559706) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130791) (lf 1044946171204460618) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 123156241842240) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 981894681607225390) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778331) (lf 122606553497636) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 846758103201841172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214797321) (lf 1008885487811067920) (lf 2214797321) (lf 2214797321)) (node (lf 8389107771) (lf 1080987063388209204) (lf 8389107771) (lf 8389107771)) (node (lf 15638257863) (lf 1044957719029415956) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 1062952875548573756) (lf 3490065) (lf 3490065))) (node (node (lf 15100813457) (lf 100065759117336) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 1008926169741606976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194319) (lf 891817741525762098) (lf 16175194319) (lf 16175194319)) (node (lf 3293511) (lf 8117477200926966628372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10268778631) (lf 109962102702096) (lf 9002902918560800620594) (lf 10268778631)) (node (lf 16040452263) (lf 1638428) (lf 16040452263) (lf 16040452263)) (node (lf 999917328870719638) (lf 9298240000213807661152) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950943288) (lf 1062977068226936936) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319057) (lf 131952334995532) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925158) (lf 8265105211006091182126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843843) (lf 122608700981316) (lf 843843) (lf 843843)) (node (lf 2105591) (lf 909817294078165028) (lf 2105591) (lf 2105591))) (node (node (lf 3959644179) (lf 1117002668415320080) (lf 3959644179) (lf 3959644179)) (node (lf 2064573) (lf 12214435894) (lf 2064573) (lf 2064573)) (node (lf 136904835899593) (lf 891817740586237988) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522847) (lf 1044946173620453450) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 927851484602286104) (lf 1368103) (lf 1368103)) (node (lf 43435877294091) (lf 1117005970708299854) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175194349) (lf 1044940129259290680) (lf 16175194349) (lf 16175194349)) (node (lf 3227987) (lf 7231925407792333471780) (lf 3227987) (lf 3227987)))))))
set_option maxRecDepth 524288 in
private def p32163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x474e0ee817088d3047423451d187ee10ac1f051cf808644a28e6c4e503ba1cd427a434787160d1a8e5c1a9036605b28e4c1dd09e91e563dd8794a38f044c23551c589ce13a423245638ace158c38c42a383d20a8a5cdc35d06d22e6a8e1c3a9022611a28e0c6a7068d45463999150a37f0ea423451bd8aa6015c8ddc573237301dc88fc83f0eab207c3aa479da23e1e728dbc50304161d3c41b434987160d228dac38b0d4e0d228d9c5a7015a09620fec1eb0a8e07f28d8c5270ae546be2f485e50a3d46b62388494875f0e6c1d751ab87ee10c41f04f7d891612246094b2f82c2056c76e49d393a62cbc7b484191f1d2cbe4e98b2f082e3db27b2c52707652cbe20d89d2962f10b420a49d39f023df420e8f64937b27644de89d316120c6c58b49d3861e0c4c59749bd93b2274c4de8311138146a6024812ca34f1c1c37e8694a34b051424051a3835206cc0b751a18716189c3158344a33307ac8cc519f8a5a0ed23e9c81f0fa546760d481b302e9466e2a3864c8ed7207c3b546138c26180c38c5199808a07f28cbc53f0dba19328cac6df0c9d464e3ea876d8f761db28c8c41d1d49463e2ea8389018609ca8c6c5d50b6a17da8c5c4dd0e5613ba8c4c61d020604a415187a30ec9461e8b387310e313f0e1d284eb09d20f82345c16102b63f0a342c6850d161c628c2c15b0251460e14380a701b61042882c61d0206190c88282a48f47218c3d151818b6a16dc61e417782ee14cc29790cc82ef40a4295902a82e705cc0d58176a2ff047423642e7870e0b9a8bec7530f9945ee2448a0aa2ab0e0c8aa43b1806a0ec28bcc3a500ce036c1f051778146103a8bac7bd22e721bc3ce517189ba13bc0c9916f90461dc64348770a2db05140ba516b8bf245a688f87f0a2cf1a8c350851e8177167c2f640b7816e005c05d5165814610428b1c5a30822103401386a90a3d45860d080e6a2bf05f424f515d8146104a8adc5370b3617128acc4dd03b2455427791578f8a20a64158828a2ab07641cc51538d3e060419551518bb61c628a7c4e707161ac438c43bd80960ef28a6c635023a0aba8a5c6250a3e197c328412b858e040c09551498a5207e28a3c55900b60f2a8a2c1db02e9450e03a91418f061d4e4328752a27f044486b513d81f602d234bc6a70e311a4e34b86ff0d2544ee39986e2a2731d043e55137807a03cc05a484390ba210a89ac66d029e0c023f1c7e310c61f2a899c16702c6070a28dc53100720ed21e0c51b0a120f02303c6070bfa1c62898c66d029e1202897c7850ed321143b4512d8d021a1c38c512b808e0ef209ac6a5096104be09a8019025d44a605080b08e970e9c3a55127821a070c0b2812c8e97169c05684108e8b14943a987550e8a1d2c42a883f0c8213f42b951258d5e0d12891c0a104ee095a086c10f021a070a88cc47b0cdd44163d1886310a5001e2aa800721db15cc3c5d1050f1500262a9911900113fa627585eb08751bb67f482611fdd0eee1d183ba8dd71bac37e86ec9ff307c48764791a03209847fc474f8e9e1e42890c78f0fbf207c3ef511f90de211a3ebc8630fc51d063a087d6800f001c0008555041144763eb910590c620e23c9c8630f2543de06f910521ed443e0128132a1ef43dc01a8033005e3bec1d1910f1e0e446e2a083c0a2331f7c2b9874b107d443e01990f7006a3bec1d1802f078243dc01980351df61514784910f0a46031401791190e8219d488d5119806600d477d83a3005e1f5c0049118a23720e41d185730aa644661dd83e31df943de06f910521ed445e0a281c2900320e442991128e8f1d1c40040098012000488ac553079143de87b9115005e444241dc7451075445601a82191e25444e2b984fd0c75443e87b80df221e441487a510fa20a443a3d2c7470f49443e10c82311e2d1f663a287d8a1ef030c06280df005e0024003800121ee1554104878b0f1e1d043a588390fbe0f2488780bb006a00cc0178efb1dfa0e8c1f183bf0a4215142b986751e11443e87b9105005e443c888c54921f9443e00080070aaa08243c58741107200d4017822d1e8643f429085470ae619dc7b750f7805e43dc05d90f4a1ef00bc05d90f6a21b0e8c1df50f7806a00bc87b510987460f0287ac035006600bc87a8efb22123c12885c53b22130e8c1f783bca20f0e8c2a283c0a1ef07ac87b5105805e02ea881c11102651fae3a587eaa2031e644258772a1eb43d477d853b1e0943fe431878aa1fb07ac0fe50fb8aaa15ca87cc113026543de0fe90f58a7a15247b550f381d6209c3aec84b0eb9172e0a4814d0059171e2e585070b8d052e0a5814700592dce0a0813f0059279606180e8872f0e0c1cb465582220aba327c6550a12193a4ecc9e516e60c6418689d896e727945b9830b13f1279618b8309062a2792878c36321df0d5c5cb50ed822218ac1574c31942630ec2448c30a1d73d7c20e8f5aa1cb0bac19250e383da14441548216a1c3438c87290e0a1d33cc477c82c51ec143968729025056e41ea873c67d02c2284a871d0e3059a0ad41649006a1cb0aec1688ffca1c34384871d0e305820b5c7fd50e3a02e0af483a50e1a01241ac1629090a1bf019403481c2a1bb1c0c37e818b0961436e18e814302e5436602383c0a1af010c09950d5a1aa435c0198ed4a1af3a3486ac031006e3a3a869c1d90729) (ReplayFast.packedGroup 6 0x1abc1a452538d4a1334374525186ea3d7a927c0c30baa1d82926c1b52369492e0bd8353032d481e1b69206a2e345c407352498186039a923c4c70e4213ba196c17b0d360cb2922d14d068d490e2ce8254a22f13a488b522383aa488a920c1d923f148fe02383baa43f1cb490f523d83f248ee3c487d4a31f030c12280e7231e48e68b98758a46f1a7c1fd849ea46b032c21452338b6a1d82918c4c7245948be35884b4a45b07348f88867104e0684915c75d01cd0c060a18300a3ef174c8fb52298a120aba913c0c32445489602180b2a4470e5c910d1ff01cd487e901921d909e17da90dc8110edd48660c584b2a42f065c3b980e6a42b060424f5213854e0bf2908c1ad037605ba907c1430605448e89184eea41b45840cb520b8a820ee2904d1ff072d481e3918396a31b174c213516f8ad20f7a433c1cd22dd211e34d88670baa091442391730f6246341395205a2e609ca2fdc18b0d6212ca2fac5fb0de617d2901c1cb24031cb41cb46c18d821bdc2fb51ff8ebe1f12135c39704d647f63cc87c2a3f71cbc1cb516fa3e245bc0cb5101a20209928fcc72f072e455e8ab84eea3ef031421351f5909217e28e8c0a30171467e35284b2909f1f1c427518d83420cb28c4c4ef230720a442651718fe21d628b1c5d904e9457e0e4819722b303ac3b9c75d0ee545463a387d0a29306ec0ba51238d822114411511583ae43ce87984eea227017402f81c28e931d243bd4833834e20ca3b0c0e70bee1d844275105879e120a869c11d0c6a0ac27b2c015004204ca58bc3a723a127961d38b1690eb1494889487383d24412438c1e9231121be0e6917090db0e9c8c148018a4a2002434c0312309219e38f918c90cb0e0c8ac40cd89ce0332431c0351ec9217e351915090bb0e6c8cf43b187360ec242bc4df22bd21461ce91149097078c8a4482b874e458a095c0390255207e0f79122853f07a414f439987060e62139c38904e509360f3824c88130e7c20447f783aa2792277c4dd09dd0f161ce83c487970e741e542e9870e0ba2105c1e50415081e0f2820684130794104420583ca081213ac38904e909c61c48270880b0e7c20241f983c607e2152c1e905490a860f482a08f930e0c869439587060e521c9c38307250e461c18390875b0e6c1d643b587360ed2230c3a108c10f1e1ce83c687930e741e443cd873a0f3222ec3a108b9117e1d0845e893f137c24f442789c6109a3b1c7c90ec5042e3e4810a8f8f1f243e347b98f921ee23d7c7c90f5d1d863e48760834f20ac0d3477590561dd23ddc82b0fed1d7e415875e80271eec00947898f761e223abc7bb0ead1e9e3dd87a68e93207c3a4480d903e2032401c81f1005212642588488feb212c3fa479f90961e7a3ccc84b0f31188e42f86228f53217c3d4484590d2219a409c86910251fbe43487ee8f6721a43d9479790d21e5a418c86f10611d36437874c902321bc40847f190de1fc23d8c86f0f6120de4228856903b211440e480b908a202a40dc85d10351f9e42e87e690132194404477f90c61dfa39fc8630e7d1fee43187fa8df721d437d483590e21bea419c8730df520c643686fa8c47214431145039066140a417c8310a051dfe41785028efb20dc281477b906a140a0d3c77d034d1de63bd81a68ec71dfc0d3474d8ef2069a085c7630215004e3a680128e931d2400947438e86004a39fc73f002547ce2158414870b012c884432b870a0caa196c3850659127626f849c884b138c212442989c610a2203c39f080d100e1cf840288c70e8423151e983de47a288dc3a32235478e27391e2a3bb0e2c8ee43bf87460efa09ac4e70269472627291c8a1b30e8c86c51a589d246928e0c38b2381471e1d491c6a3e3075c8c551558e5e45528bbc3a722ed45fe31a917ea2bb0e9c8ae451b8736146a8a9c38522a545961d39164a28f0e748a343c1808e0f021dec3a3077944ae1d1912aa24b0e2c8924287871e0a1a21dc4eb0875094e0f7825284af07bc12b425583de0952256c4e709590ee61d183b8882b0e9c20a440f874e103a206c3a7081919560f8865485ff0e3417f4303871a0c0a182c38d060911961d4846486970e2c1a5434587160d121a1c38b0685085e0f6821684b307bc12c42ab83e20aaa157c1f1055d11b61d4846c88cf0ea423343df874a0f7a242c4e90909120e2748482890313a424042fd871a0bf2180c38d06010ace0f882b2855b07c415642b183e20ac212dc1ef04b50f861d283e087bb0e941ee43d9874a0f621edc3a507b510461d3841088270e9c209446b875211aa23ec4e908f911fe274847e89eb139427a44b589ce12d2258c4e7096112be27384ae8967139c25940d7874a035a8efc32123bd47161d491c4a36707bc8d9513189d244c28a6c1f1229944d61c69134a217011c88551ef8096441a8f6c039076547ae288864c8f57217c3d551e984f2029412b51e78ed621628f2c5bd0b7e147a8f1c18902694786030806d07ed035e036856907c1034e06b80d300590ece1cd83b2a3bf0e343318143060111a61d48468a3ab05148ea40cd831203340e14777839a20b40ca87c90eed47763538344877f01041df45db8bba176c28f51db871a050c17e4f8388323e0a8ecc6ff0e0e1b8a8ebc39b007204a48c983b288d318d42344b9b973629dc1a88a64a3ab13a433483d30905)) (q (ReplayFast.packedGroup 6 0x3a2412f8dd49bbf0e2c1c682b3071e096c6ef8d711b82097c6f44ddf87160e3415981bd0e0a1c4c0f4861d09061a348df932d1bbe19d41c5838f04b6154c96d85731ade4d3441c532d8c3a39146c78e6d00660b14238810903f24cb4230534f80660b14425534d8aa60e743a0877f10a216542c984230822398a9a5cccb192a4d2612f8ca0a48b49142b95257a4ae15c29a2c5930efd4b6e2a9857310821e241c68033237a212c0a98161058a4d126efce451afe377c72880330c3a0b1433a864125b6212a9a3ca13267b4cf45c15345864a37629a1c73f26831e040fc4c3188de30c4243848b141d4cfe2878410a67b0c3c1898bc0a677085c00a91089a0334044df51e7a3ce21a2997c525058e4cba99cc3cb09fa118299bc4610e8e1f7292cc52924b2212a4caca2d097228c24c8c48b091a26424c9c993127e12244ca53358a4a19d48de4935926a0c4449b533384a63702998c2551b8144be08182c3225d4cbe30e92de9a034cac0de81af071a1c4c1c79109002a00640258041008e085c288848302de46fc66a8d0d1a0232340ad8471143d4cb64018786a6570e341c793298ad201b410b5327806e0b3c0ac912ea2bb166c8ae5325803e02ca991c38f0c224c8607d828ea63f058403b531d8a760e1298dc42b0e954c662a983c4a62f018c1ef53158136165420353138c16171a988c545261f0fc41df530787161b7c1be52df8cea19026dec54521b126b65608313135936961f783b89b4318a43254d9d8a760ee26b5c38b071a047431a82b29a5f2fa41898b7099c318541474c9b87160e3c9854b1f87160e3c92149bf963e34bc6d48da51b3a33846b581bd071606bc117822d193605b46d0815913820d444df4d9d87160e3416c82bf1b7a367496ec62b0559291e1b48351148d36e62a19198963f33846b58049163e49fc6dc4b1fa5ba36f41c6838b253e367438687050b5636a46d286e505821ae4529cb3114a60d4c58f52dd99c235ac6dbc04903f9338696f8d9d19c20af46d28da987160dda670d2dd047636dc2948ce11b5248ee01d923b109536b636d864e99c34b749838ce11b6e14a496e838d0066212c3c387830eaa20ec6d68671064a054c9874dad8ae6154c6d6530f80ee015c6d6c3e31b590d565248a4706aa294a986c38b06f14c2e0508252a25f04a4897884aa61319c419253078472326a670d2dd071a338419283b90e0a1c4c2a2868c99c34b749838dbd0a8a44340238ce0a60f36dc19193058cea2d6297ec55325d7015c1e552dd83e6368497592f71b524bf45ac92dd1b6e090433b808f1b7a4c0e2a283bea5bb06f40d792dd2603023c0ba52ff806e04a489781f8a5fb4bb42c592dd8a7606f40d792dca5f7154c8d852f9871e0a3a97bc03b0a6a4bd691d81f8a5e71f4c1d952ef8c42042423052eb9b420e344de92ef0b164baa978c11302614bbe1c68da1137a4bb638287130d294bae1c692e99616270c1878b20a5cf03f404852e58e0a1c4c34852df87160e3415682ab253e18ac0808d2f1b7a0b6c01b853303f21e1c3c2876b106e04a496f81530ce20c944de8da0a5b720dc3c243f387e64b6a971c61d0c814b8636e8378a5bf0e2c1c682ad0c3218ac3208dbca5bb443496d804b02d94b6e29d83bea5b318a48e352d78e5a488a96ac1d903ae25aa317c6330c5d4b4e0e48196a5a316742e0526181964982967c14502dd4b36019853305a2450603b914103f10ebe02a803500ee45f41d752cb83161ac425852c98e721a428ffd1ff07314b1e3358304906b075c93b42e98cb604f417447b38f6620d2962c53507654b0e18981390cb20ba28c0d18118fe16e461c4f7d9efa42bc33c90d09efb19d433e90b2981f122c62a4a05940a30367be8c0c890b053c2424a03a586303c2468a02a587121c2448a08822f046c08b81c2a58316dc51b52bf87e24a2a871c4c3098a2a92409d0e310254af61068286a52f04f494b52bb809604c295cc0a125714a3e94783b4a3fb47f413452b98b3a095a8fdc1d923f5485634f9214a56f0c244b252b58c561942959c1b523d20d22906c1c90ebe1dd49065247839248ac92352758e56075c93a50dd8dfa43723bcc77901cd4ac601e80b0a2b345640c852a7a54e061415552af8a7e1932956c05504154a9e8a692a705594aae2d28258a553073492352a78c6612c2952c03f01211fd63fa8826a5470a4c8a952a185260caa94fc11105554a760a784828f5f051424146fb8f5e1bea578c0c501862bc294dc1cf24e9448e3909122a5330ea41d384ae98e3122463852978cb60b9a94ac18909654a4e010812ca4671c7c0e492328ff31d8c3fc474980aa15543a45291828a4412922c83b105d43760c5924521b905fe0bf832aa51f15cc946c83b0f99446e023911aa4bf0e2c92f528b80820eea944c36924f54a1e2b283dea50b1dc40cb52838a0e1454328521984ae094c2d39218a5030a342e3527f8a8643f293ec5390ca149ee1cb819724f31dd43e25277818a039a91dd23b076549d62e980c50ec149ce31491c290270bd415747798eba1de23f9c8130fe549c62a28650a4df030c8b8526d818648ae9158826a4d71bfc38386e8a4d31c8c1b59222a4cf1fc421352658cca1c62931c3fb24c31764213525f8d560d1c317c62f0e3149762ec8272a4b7012487e52598ae6495e41d8782a4ab) (ReplayFast.packedGroup 6 0x35c46bc8cdb26aa35d464d8d6f065208ec6f6839b00c20e3c1c58ab3071a2c1c172820304de2c6466d8c8503ca0e0499180fb1b26255c2c981d50ef2041c15287a70ef94d863948398a6b3126c5a953578fa20eca04ac42b01461284207405983ca025402c8012a6ab35c46d48d77056a0184171838b071a2c2658383511611362e08990d69b0f43e46c3474f8e9e1f526b5cd6b1b16336c1c5838d26620aaa711c3e90b19362e1c5838d05560ab400c850921f935ae1488d6b0a6a14cc6c54d6ba6b202dc9aa8e2326a64d6405b8cd51ad6343401d9356a6bf0094059535da2a211829adc025003202d29acce2300764d4c6b580fb1a1a33549ab9355a6aa34929abc2db26b1382e29b8e0aa6ab0e2c1c692dc9c474d4c6b582911c46351401b935526ae4d660fc861b020a1e043c387850ff61dac41b84610252122c32053578522362a9aac2db1b154d4e1c5838d253d092e101824b0efd26a6188831b135132c62848cb0a69b16cc3b0534b8c2a16329a4c05500ed4cce33b8640a5cf006401092e6a663006489ec02522794cae3c4884aa61b037c97c530580ea447c2b852ed8cfa15ca966cce7265a341a949c5530ae13a1631491be9c77058496649bf9c7607e2030c9bf044a0182736cb6906262ed2728c51504b5392e6b88d6b1b0d39168be83b29c3700d41d9917d00e9382e304858c80c326fc10c80609a77040c69d47df8fbe1dea702c0350faa1f343ab883b00ee0c4c8d84d018eaa32da030cd0100c237b66f685290a4e35e26f6ce2d0a6a363a030cd0100c226fa6efc50f0b8137562f785c49b3314fc6f64d858a2a1702668c5050a1e1712662d323191932c628a85c880c3361466887050e2601846588cc51b321a546bc81bd035e089c702816e9b3336140308cd11af232c49958d99044e381464a8d2b07ee056c4e14d999b0a01846688cb125da33161c68cc5137a0c946ba4cc599a22d646bc8d8f1baa35c40a98cc51a56381433e8d74998b040c8eb4cb19b1e3664662930480c33614668932b0e0a1c4c0308cb11c8a39446e4c68d260932c6658803b25e93316382871304421a3a65bc05700ed32c638287131c5a38e47428cab044e37bc347867716b101866c28cd12656386c0308d8519a200dc97a4b39806e05648a040619b0a33449958e4b00c201c4658934b1ab606f4389848307ee2ce423892731cd932c60388637269233449958b1f1b924cac6588e891c1532c61c5832907ee2c6a030d32b196201846ef4cb184463312030ce4b196200ec1cd853f03c61c340db838d071e07e43c087870f061d043e9883b076a4bec338864f0ca21b6c28886190a2a18a410b877f0962014400f80610792104c1fe8cb69c974cac70dce1b1c5a392c742c553071a00cc02b81f90f0e1e0c3aa883b00ee15cc0a98671137a0c946f74ded8b8214543264cd19baa33446bc8ddd26620af416182b71c7238246a28def0a7e1b747424cd19baa4cac1c68cd11afe35c46f68d75044e325401a80572526366430e82c11aee4c3435983b30faa1f443ab883700ee18ec984c15326114a4e6688dd51ae237b46ba8e051a560afc6bb8e898dba4c32702d32b1afe089c64a8057006a363c2a981bd0e26120c1d987cb0e820f2c23892731b0d37b61c582bb056a36649708d7699a34ccc9a482bd056e3344702930d1bd93a161c6838f0ca6193c2888217064600549494ded80764cac6f64e0580764cac36e8ded9c22382c6f683b3269a089c6544cd180764cac7288e851c0a154c1138cd100ae3a241d953499baa37ac1c58b1f1b8209749708ddaa667375416282d104423762998cd79058a377272ec03d01ea028c0594d859b0a3972979c05702b201da72ec38b071e37546b88de91cba143c12f93309cbb0e2c1c6838f042e007c12f93329bab0e2c1c6838f055a0aac2888021042d362e1c5838d1c724b746ee4d859b0a38b46c78e7f0446331401d8d8b1cba10641d887d50f1208840fc82b71bfd362e996825f1b9d36166c28dd51b15392e1118caa9bab37541118cca9bab37547258223196d392e9968223269137561fc8dd499634cac1c6838f0a9a154c10b806119613756386838b0e2e0e341c78dd50a1e16a410b801f04a538ee3c387d30769377e1118cb09bab0e2c1c7825f04aa088c6504d8b9b0a088c64a4d85a6560e2c6c28e1b1afe392c01d8d8b1c7610641da87d50f12212c15e83771c15362e995932d04be37226c2cddf1af2364c6ea8d8b1b09375601a855300ae10641da87cb0faa1f343a087571ba9362e01a855300ae0e740f4932d1ade164c979883f0ef615cc30c86211b0e362c1da87cb0faa1d043ab83cb091601da6c5c38d071e10746c58cdb0942028c23584130042143c10b52f3806a4bca6efc55300ae00cc9a58ddf0716212c15e935186ee38229a5d34d26960ec29a6c0330aa6015c1c787d50f9a1d5c41d80750ae2037c2f7828ea69700cc2a98057073a218c3e587d50f9a1d043ab883b10a201dc03a85710ae6073c06287250b6e174c3b0532d87160e3c96dc5a7015a096a744c38d0faa1f343ab8789107601dc425857302a60c6433883251c09377e3c087870f061d043aa8dd590760f2c03b848b0ae534064df932b07160e341c78d010a0a148428385090a9214ec2a28541042e014400f802100c2096c9a58ddf1b32))) (q (q (ReplayFast.packedGroup 6 0x339e67387d4a733139c2759397815a169c20a539582224e4e31582b0899f139427384cea7230f8c8865381a6fa4e029c7c4e709d6103c20680170a0e4422064c4290de613ba063c0c701921cfa9c6c70309ca1c443468c30a333151c8cc538b865e0de29c0ce7709ca139c9c0538989d2139c9b75387865e0dda9c2cdb70dc54e0e0888130a703288451184bd133d4dfe065925ca6fb139c27284d0a6ef4ddc27384e918a613ac62283fb18411ece0e687b309dd464e8c98126a6f712449bcc8090f994dde730936989ce13ac9b45375a6e639ba9b4d1771a394d5639685d303aa4d0e8fa83988f67460c2fc469f8d3e1ecc951529b8e5a0e4a8fad1f50f8536b63e2875f2491303633884e509d21234606415f9a3a149c6d6867d19ea4d0c1d98d1d0cfa33d42d582390faa1f3441d87570f9643fc68e867b09d213ac648815f01ae341494d8cb682bf324468e867b19ca155402a82090ae201dc03a80c30baa057c3b05343807600d466f8233192136b69b48d1d0a4e0e6c381871126aa20fc3e983b3075a218c01d8c9119be4d949a182331a2e1a546d653699a3a34a433a852726aa20fc3e9936907652d762458b5c99db13a42738101020a040c6888ced0c6a11b29b8c4e909ce4dc29b9c62923894dc60898466a6df0ea48bf536d85b607e294dc7cd10761f543ab87cb0e82154c6c980570ae24a6c03a536b9a0a035c6725369807600e466f8cd926cf150c92d536589ce13ac9b1c59b08194d6603183daa6ab149c27484eb25f6341406b90fb19c94d0e20b8d0a8d371ac40c583488c3f187c34d82a4a2df01b48b7532b8e6e1a5234bc7330d2d4c8e18e830293274a342b849919322264a96fc52525bd4c861938258a5eb016c1044ea9a5ea0b141638ea8a5eb3aac16d8eb6a5c3157c1ee52cd8a2a096293dc32f236546de33a863a9bab16746ea51858d4a12b289ec59d0b8937566ea8570a25f18442e24e898dc21722731c59b082138265058ded891a30923b4c63b0b6615b222bc5a708250ede0238041009a012c2a28541076e14ec22b424b84960a92281c27704ad115e2838019002e115c2818e8d1dda3b5477787690f0243fc12f8ed904ae09b413b8ed71ac3155402a82088ed31424131934f1dbe3b6c12f8ed9065e0ac2281c5070a4214140178019002e00546b087691d1e186c08283a103c60b6c7528ded08c2118c237849907be104c74d8e9d0aa6164424d85031d4220dc32186b309ad37b616d932b10091da628485210a0a1da26c9c55300ae0f223b4c7690742186c6c98b369bd715549564d9385b60b6416982af05623c1c77c8ef705c20bac1978ef11de607942aa80550b2646da3b4c769058e0b6c77a47698c3604140ad81290eca1d9c3b487fb0ea61e14230884b08de0f7c65b8efc9ac31424290802f00323c247538d931ac23cfa6e0c5530ae5364e0828f091f2e364c0fc87870ed646126c9c2d505623d841978d6f84be3cb26b0c15b225d34362d98c0688af1424282802f0032005422b8eea99cf1db4094445788ae339c1ef846f22623e54751815b020a186c23088050eda04a416382db055e400a673cf7508e2115c600847f028a28040ad8ea2890b19b42424cd58a0e141421583dd003e104264dc0331d310a66021913d0265080638681b719d6080415e8cf7260e344c14c8d0d25b212cc1fc92cd1d12097c68f4299857a33dc29a803b1d12347c14c841d1a8245441da4299857a33dc7448d1f0936097c966424b849607e2100cd6f19ee4c1c64d92cd07160e345878b1d0532080264dcd130e1a06dc1fc84b325b24d6468649578942471a14dc72f09dd092629a803b03f1080e1c082030491092e3d18780849333ec6b58ddd1a8a0b0c1c78ab9193637141c582451639080e4ab83811ad6092466a8d6b19d6092c6738103058614d401d839b07160e341c78b0f163a2ae414d81f90f021e241014d378e9a1ef2100c06107160e341c78b0f163a080455c4d33839649ea561c0fb016d092664d8535007609246e08d931a6509261248ac31a6e37941c78615264134de69b8deb05b6359a124cac31ac24bda100c2490401359e29a923a9ac30b141618d6695870e2c6f68ac304be0de436e8d609587026c030838f04be3824161810315862ae4100c53500760e6c0f2820126852b0e1c5838d071e2d941228ac29c130e2c9708de89bdb37b4744825f1cc537b612f8ded1ac237a4125c53500760b0c0fc839b049538061718e009bdb1b746424d4182123502125c24b0f013506310846292af0e046b589571bb638246a0803b0a6a364e16192f49b0f1b6c6b8c53f0ca5092e03081e507160e341c78b0f163a2ae414d824a92af0e044ab8d6e840701840f2838b071e080c100877d0e7e163c049825a9adf09741318ce7163e347a4abc3811ad6255a695c15b00ed321629f859b0b91255e1c58c851a6e0af458e832912ad32161c582d516132c741a88b26960f0b8c5844ab38a0e19424abcc9b1a6521863e38860870335ac6b88cdb26aa35d46d483811a5635dc15f81031af20e6c030838b071a0e3c64d8d6f06522acc5838203047608e46f68d8f192a218c8eb87cd02a620ec19286710ae50e066b58da91aee35c41c6838112ae0a4c1a78b6c92af35dc1c58363172d0e0666d80431ad635c41c086211b0d0e066d48d771ad6) (ReplayFast.packedGroup 6 0x13a42758e529a87028412b4d3f8b3a207a69cc4cf0adb2e442b64d35806601548dd4d2d89d213ac9ac4cd98eae1f825aec03300aa45024e5c9cb16ba273a4e5c487091a272a2b6c15f19fd133e8f782078d72000c66c8d2d040e3594267856c9a6314fc32844cf8a52446c6a4803b099e1f3441d853f1a9a34fc30c8d311a6a46c4338825d232e350a5c8c4e509d6184463644cf89ce45746a883b5082e133c6ac456d9ad22e442738cd9040e35948ae8d51073e000c35c8d2d0a52078c6a68d391a9200ec6aa850707661f2c3ea877f0f1215b26aacd2d007635a45c88529076634fe273915d1aa20e7c29481e31a9a1f2c3e6877f107616546988d349a733364103911b1ac934c62948d4d1ba915b62ca8d35014209640fc82c505ae355469c420799b236e435c8d2d03c637dc1038d691722000c6a68529073e20bc41d8cd901f6000c35c8d2d0a52353427284eb08a619d42f7856c840f37dc00186b91a5a14a40f18d4d19b234fc28385451a920e6c01d84151aa210641da87cb0faa43fc3bf878904be34d41318d43103e34c40fc80a104b2095c136832f1a720a54103441589ce13ac05184149bef16442c98d51273234d269fd39b0d7234b466c80031a7e43646a44d3f9a7e36e66078d509aab0cbc6a14d3f83c614a46a683a1007610641da87cb0efe18643e6883b236219c43284c6d81f6114a5c8c4e909ce186c30e8d5526de34e235cd37d0d711af627284eb102d1aee0f3852326891ae638587031b7234fc9c28d3f1b722e4402481fd06fe1ae47458e7d0d7a386235cc6b90d6e1aec1bf8e148d7339ec35c837f1c1d2e4669f804900061c0c38881fd045a1a3c6368e7d1bfa19dc10c8dfd037e1c441818db517220b8c6f18c81822248a492d4c7b855e0d2a636c7030e2201240fe822d0d1e000c2728c7b274a4dc46fb8c6d1cee4e8c6404c6d8936000c6368c0f1cd137de6fc8c0f093637da9d2c4e718c131ee27284e71a5233d433b8c8118f64e8e25e8ab09a7f35646dc8d65274635a435b870b0e061b8c0018711045a34fc3478c6d8cee31b29d1d19919b136e69b38db919b14e7e30885c6a7374dcc6aa45ad8b5a15b29b4c4e909d615542a99368a71b00940965381851e0884143537582d604ba9b4ce4f01ae36ea743c2d116b13a0e2aa85709cef39d433b8df89cdf167412c4e618b2a1dfa729c5550aa639266b680d71b05116e39f845b0efd353627484eb0aaa154c69880d71a9938c654984bd1875387627484eb0aaa154c6d880d71c7d1fe63fc84269c2713a427585550aa6379e6d580d71c39374e27484eb1b7e035c7294d9189d213ac2aa85531abf36d406b8e429a831b747074d1d80a213a427580d707b636d41f580551985315608882b0981f139c2759176902b1d043fd846108be13f41fd83c48ec71d8c27284e9102a31623b1c4e509d204aa001c76318aa38c400191ef1abd000e3b18c551c621514607800298ab1d8c68e8c55007200ec6af8db71b21347629685351d0636446dc8d1c9993016c2ac83c898ab0ecc6a0876326e639bc00184e509d2374c62a84711c92379c6af815b07d633226f3c0590005374e3e580030e0613a43888489091a316434a8003091213a42468c590ff61d8c9b98e6f16a2384c23086211bce374c6af81251535374e6e987629c271d8c9b98e6f020a04246af8de71ba70c7c7fc4d41800613942748c4598021224602476389ca139c3b18c451c624da47308417274531163b184e709d634748bb8e61188a3a0c20d939e988b446c68e4c0fa61e056c664481781f6113a40ac48918c91ee6626848b18891d8e001815309d24e34610461f89d2139c23391c5004214447e1432d889e0a34226412b891a303a02cc153025d003e30e876d0a620e6c163812b0206190c32081c702fa187c15282a3098212741b08139102a205c3d587b90ec64b0c02c832c80074da4730939b0b224dd4718841926fa39dc9d28e6f0936000c6a08e870c36118c0078005080e1f8c42e4d41a74a39bc9be8e7726d2398424d93751c624e6c0018d411bce4e9c6af8ff91c26374c6c84003883216443ff87470fce1f44203800310b9384e9c081bf03621c4418e9323043a05d26e9d3a71abe4dd4718937d1cee4e9473793691cc2126c9cd84190b2200ec42e87cb0fae1fec2038d410136379c6e9862b02220ac419782631c254e9e9ba8e3126fa39dc9d28e6f26d2398424d939b0832164401c810510ba1f2c3ea87d70ff61db42038d41024e026c6f3818f1ba64e1c70953a5a7364da473093751c62106427484e7075245fc6f393711abe00e4081885d0faa1db409482c70586347474391991b214dde0318fc2a6eb139427384d126ee39bc9ba8e87273616ac9b48e610e161c0c2738e770dc6126c35b8c60a6ef4dc49c081bf09d206c42738467238a0064284910d07e205ba9bad3750a8a4e049bb81bf036211c472493a102de012c9c853a189d213ac9d0539b89d2139c9cd8e6f075245fc9b88467238a4dcc6f38d5f003204042848e87058e4424718853123ad4e6e27284e727364e8e2688e76a7374e8c9b48e6126ee126c9cd53a39d064da4730937709ce133c73b849b08e2392460183e31846105c71853a180c60f9c1ed44cf8db6133a9cfd37d1ced4e762a08384a73713942738c5b0e061c44346848718bd)) (q (ReplayFast.packedGroup 6 0x13a4273937d1b6a105c1d687d1106e133c6d984710936314a267c4e909ce15ac1d4917f26e24dcc6cf8207265e36fa22cc45926fa36d222ccce5008e11cc6d8911b1b76106c38187110ad644242a2868d08b230a2239cc0f19c9116633a8dbe882b0b6c16784151b7e089c7034415859e4c446d582271be5100601892f282bf013488840c782be10540638527196a01342909108818f031c6d7815f04321052080c16f07ee056c50040c78ad6057c20a86b9103e327c094861f1ada0e84080804d018d04060af84150ad61ae42808dd30a8e187c6b683a1103e327c0949391018f32d443187cb0faa1db41d08101193e00c409084cf037e139427481b109b6139c275816f02b6287c5118a171442225c093845908e6031c3bf817d039a10042eb87f88a03187c6b683a10cea0e943b1863709d613a406b87030e2215ac34681290ae613ac62684e718be247440f8c9f025220e441f877f0fa610044318db1271e32d220ac4e909d639220afc56b1912081c0af93711ad9057e2b58c8919a6207c64f852903c604a41d08d351ba6186c0af8daf082a1dfc3c0934f1a7e1d9a20ac58f082a140471f415f9a6a374c30d83a1191215ac1038cd30a52078c40f8c9f025213a427384eb01ae34a48ae8db102be1dfc2c785951b36028412c877d0f0e1f4c431939d19691df640f8c9f006614a40fc934f05ae1d9c197884282bf15ac669881f193e00cc294878103f20b440af877c9a6b32242b58cd3040e13a42758d391a52035c727825f1b9634b607d91ce9a5315ac644820719a6010c6dd825f1b36337e07d9128996b13a42758de68203041408181011ada18d43b3484389d213ac4214b398a520b3c993800d167132262948129191215c42f784e509d631b46694c89903e327c0ad8033107e1d5403d80df016e334a40fc81f1ac911b692b81f8820313a42738101020a11b46b64c878dba170a40fc3eb1a591d8e27484e70c3618746b6917f0ecd14062ca881f1b9513fe01b936c88c71e8c0f4877f054a163c99041298a9a15542a98463193e4ddc09484ff0ec61df227fd3771ad104a62aa855308c6327c0948daf09fe08746a444ff859e089c3be44638252154c2aa854d09fe1d9c2318daf1f86005428082c70586374c0fe8d488a0315342aa855308c636bc7e180210ad634d410344638aaa154c27f876708c61df409484f709d213ac2b580d70436352416182c5040e337c6e98cd326d247bc709805900660ecc3ea875704be01ec6e580df239d118e094856b056e0ae423144ff80e2154c2aa81bf0e0606c4388856b09fe1df40ba869502c2360a27fc1290aa6155464384ff1ba60b6c1168d4889ff321c2aa8553025218ac27f82d51a92466466944ff8aaa154c6438d2919a615542a993891ada04140ad803109fe14042a684e909d6035c7e18cb51b4e014401087510e7e0ac41978d9b0136303c70e4c878ad615542a98d3e8ecf13a42758db88ec704a42a985550ad61ae41038cd31a920adc89f8de0899f13a42758c8901ae321a231c6b91a9104a62a98555025235546e941298aa6155409493731ad904a627284e902522d542448b5082531d8c23185530aaa15342b58d91193e133c6a486b9043604140188daf025232d43a98766899f15542a98c9f09ee15ac01981f90f0e1dac3aa8077001a368c2674d9188c6154c2aa8d909b4700dc0944d91a74235a61138dae9087383406b8da68ec7384c27b856b0ec61ae491d8d488b771f3c42185ba8ec713dc27e84e5020a00e48eb83b30f961fec230848916a9118e2aa85531baa35b43be856b1b461ae46a4820719a6010c33e87110e061a5427b84fd09ca139c91d8e13181e38743b18dd31ad2214c42d87fb0f1207e40028463093613446c84763837e06c42a2910d0ec64c045134dd58ad6368c6e4d371040d36e66f080d71b3d368e0df81b1024205c42a985550efa0574388856b0e061a546c1c67d144d35b627484eb1b66035c7204d6989ee13f49994d65844636ba65acfc300a201da64fc4e909d632d406b8c9e9aab18dc38187110ad6372269fc207022234d686b8cd29a5308846d7477d89d213ac6fa80d71b45057e273915d040e337c0af8d390efa167405082570512473a3bec0031ba61ae43be80030d72374c38187111ada367c1628dc88efb149427484eb01ae360c71f8de11b96078c1cf861d0b2a1df43c4934f044e32d266fc15f1a72081c35c800309ce153428084ff0aaa154c6a48dd319a6457470e8cdf1b5e367c7e1805100c6327c019934f0f021e1c3aa807501be473c6cd809b0e7e04249b88db299bf000c27484eb01ae34fc2a9870b03720d2c6e5837704ba3832669c4e909d64daa0afc00309d213ac0af85550aa64dac89f820682bf000c66f8207022234e40af8d29008634d46df813109ce457473493891cea0e8429481e302a605ac669803300aa01dc3a890ff041237ac13682e10caa4ae430c8e611bad34d6273915d1cd24e2473a83a10086000c29481e3022207fc1758d351ba619546eb86190b2a089c3bf812d19a61d440a98033196d057e110815e9a6b0bac32a8515103d057e66f82070006057c0a9816b227e34d26a8d0ff0ea134d62948ce5192219d469a415f840e04446a8815f257633fa6a8c111008604c266fc2070d7244fc66f4d4d80aa15cc3c582089a93) (q (ReplayFast.packedGroup 6 0x121c51553bf8c560aba9dec7270e522f8a067c0cf00dd45764f1831113ed34be8ae8d2ea77707640e681d313354ee62458c00a76f12f460153b599a6280a947c539251d4ece01282b09cc3398459653b18ac20f629d7c1df09e94e8e28293a28047008c00f80150426052c0375075857e41d28bfd0911f820b1c8354a05a2fe289a501ca031409299e1a7836506ce299a9d6c9f5038e29ca9d5c31b062e270a9d4c31716f54c86394872d182d46ae8d5856107ed2b762438adc83370d94990927903354e9e29b928ea74b1c5c38487150e0232fc94793a38a0e17b2619c4c9098230ca588c65716214e862968dd2a737167c208519b8c56466a9c8c09f013a070a9c2c015002e03729bbc5a104ad4dc61499296a6db02a40e1536b802a43f29b4c487143d4d7e00a801f01714d76021938d01714d662468bd2a69f07bc0f888dd1c4e232a9a2c01f07b94cce2d08254a65f049452b53278b6a16dc5a54045808a44a2992c1f106094c8e0458143063a4512990c1cb06ca0e5297dc5110a2a17b297ac31516b1369e1a28da7068d4bce0c38256a5c31c2438782a925770c140d9834aa573165c2e1529d83da07c417f528f8ab61632606c5970b89179e2f38c0ca513053c24286350609498e240847d029a0f7292bc3a9074a11f2925c58b0d2948ee3148650a46f0c8c9955231839a250a83fc1d906ca41fa914c3fb0ff1455e241915708f9489e0528256830306043f98d82a40f0fe493051f98f560b9a8ebc4c50331473e19782548d3f137c34f51bb804a008406e5197829e0c12729caa1024a2d5a709c7010e1e1a3234fc3870d3d1dde3bb84ee98df31bc729865b20711bee02b92fd19b201d20cec19d1c25196e16382db20050ba61c3865b0df60ba28bfc1251545457618d830f171d455e0a4846aa28306cc18247438ea61d0a888c4b3095a06148df507f898a41fa841c72f20ff455c3e44e5398de3e9a644cc891ca540be26684b294eb0dbc53a50018912315a6f0c0571bc24a4a7f3c7170e2a1c3c182833b03853f761e785ec9f873d3c7a184191e8d3ee635a8830879b15641e64fa588322172759c14f06053aa601080909d17156497a4e078232381a0cec1f31d523acc1618ec4833306640ce819a9cef0b1479e4e75820621a263acc7d146a122463a4e6992c20c344ac4e6193ee0c645f44e53a05e3e9416390009c93309c2da8c2a9c8316d45e14e0d9c1a31a2713c18b069538768be807a9c3315546b08e158f1615c2709cea91d7d3836512848d18c5381e19882b09b1336245004df9802a4c926fbc4190761375e0218dd69b73005c6dc4df580ae386a6f9c33504b1379e086812c9bc3447c03a4dd7a6be04b26eac20d0605374e01a8dd287db0fb403192e09ba701d46e5d17d076136fe7ab84191ea536ee77d84191dfd36e600f80909b6704541574db1806a01546b08daf9aa201d26d5c06307b9264e4c983b48e9f1d3c6b04da78152095a6d1c527251d27962cf89e49b3f149499942019ad60802409c0691025211e1af88469b3707549134873858e21ca438c2c710e121b61c7886c995f156c6574415897a10522ebc0370bad321e29f8c869b23149c8f6469787161a5a6c4c48d1811360e06592628303060491b4d7d83aa49226b9c375246135b60eb91f89a7f14d469f4d6986d2480a6b2c1432645326e01d8c9a9aab072c9034d4983ba45b2431c39b10c51f2639787c89a7f00ec1da4d358a4e0ec2694c53107653446250841299eb01240994ce5821a04ca669c66d253932fe2ad855d0e311fd632c82e6885313bc3fa8428996b01ac1ed4caf8b2e14dc28f4ca38ac20f7264fc7170e1e13a40a684831933019c0e14425818a1092644cc89058a0b0c7ee4c899f720b6c83f4c6f98de420c16d8fba98df0b141618fe68403080467d4c5f8c5e0ac2629c4eb01a2070a498c1cb03aa07444984c2f83b207445184c2d94de2c9c09289f085bb0a4c16e4c0d8bc6147a554c1cd0e5e4a22432c72f10c924762da871f0bed210e06285d30851207e05584a908251df605082588ecf1c0438486e28d7b1cc4346441582fa10520cac1cd032910560e6819687fb072c92542a386220c3c51842278e821dfc1fe8d928203187415140c7818e04049be8d16818f031c27284e909ce089c23884150d7a30bc25f8c6e8d7b13a427384c508b312f4616441589ca13a42738a8d154e12e4554422782024dcc68841019b7a1df42b58415040e4dc4063810108b20f0c3b3856b0d72207c0638459073a1af4113891d1ae6362442184710c4204249ae491d8a4e00ec1d987cb0faa1fec3ab8cb7197e328c44bc47125dd207e29380c708b20e7440f8c0d0d7a089c97d883f0fa6210c01d83b29087218c64c481f818e11641e1856b0ecd1df606383c30ad6105410384591ff20bac35e876784460fda35ec7110ad61c0c34a8c090cfa1af467a4763897a262220ac4150446116220ac0c707861394274856b07ee311409081b1037e05bc06383c30ad60fdc5004101818e0f0c0df81b10ad61d8c0908415020232ba20ac41526e6389a20ac763018e11642748471043a35f420a8b508ec7031c2b5820726e2389c23880c708b20f0c274856b04460fdc600461f8c5619322ebc2cf03f1140613b8252899f11c4600447380020eca22cc4591b56149c2398db1018e) (ReplayFast.packedGroup 6 0x12ca1e2c7410789523e4b09130a91b04945aa548b8a7e1702a44c18b0d620d1a0cdc3150335521e2a283b8a8eb0e9c29f9474a90b514c3148625037a1202686cc0b1a1a2fc2a41c1850059520611d8174a8ff06d425a522f831648baa3ed3e31ca91aa635486ad0a3d51ae298946aa71b005c9c6547b851a02daa3cc5990b3612b2a3bc789101d51d62cd851ea8e7180438c547189c6137c04d85950811367e1698d9ea55b100c9569464a8df19843464e719ce24f8c6b143e787ce0eea051c0a3244951b616d8eb2a8cb137c26e9464a8d70ecc8a8845d89be138430d845ca8d3028c0165467847e37c2a31c4df09c2186ca31885ca8cb1adc2655463a2a21172a30c7fb100d517e00b9108a8bb202c3ee440389c6137c2c88402a633138c2709318a8b7202c24852ad8fae20628a2c1130059381602b83c6894b19f42bb4467894a11ac23386650f5d01f603e91448a7b155402a87cb1c0a43fc9564235846e14f492d823502e550a60659428a107076484154598c8e19242f35457871a198c38c4457815a115aa2ac06d28a9437e86f8216a437486c16d82c51f6d3ce678182c51e7151562b483dca5570cdc955521b9f460b1c7ff4fe38c5e0ab27f0d21b25a518e66058b370c7230227eccfe31fb2105c7f046318c6218b438c54538c4e189438c545183920dd40cb544f8a8e194aa26c6a70695512e0ea836b072d1d860e48760a89307541a88396a2c7032c8b154478a6e1632a22c65f0cba147a8f2c73723ca1974323868e8aff07542bf54438642483a8ffc585265515fe8ff80e88af315e42bf43d38d4a1a8438386bd0c92455c1e99166a2c345840c85441847a1a4a2bfc57f22cd50fe39886e2a87b3b541638ef480f7191c35e40798cc2120a000c07b000201e2a1dc5050a12498c8ab846b00420f72a1cc3d9276250de2b287188bef032c2fb5435997e1632639c5070a2a31caa19c541221950c62a4910ca85f1ce427a4c738d4631caa16c1ed050d50ae8d982868f3b07541cb45f78baa17dc3ce8274a8531764930941104e948268ff80e681c3075490480e0a84f14442c64a47a1de0d8c52350efa1de2c9aa12c287051d508ea118b2106d62d02a11c36306e22edaa10c23902e1507e2e993f2a83b4824075541b8ba64872a0cc0c525ad377e2828ddea82f012c1dd54158b461032a09c5990b8550463dd87a0818f031c001521d8e5a48741c947b38e561ecaa07c42d0e955036395872117d54fb601883b29027045440953e98bfe4fb29dec53527d14eb62d593ac9287073c4a153a78e4a4ef2817c6a5205d4da62fe93a6a51319b494452358bb248d28d5c0351a513ace019884a9c6319b4759445b8742116a3fcc4e30ff131969e691aa98b310c46514c3f987e30e42468a10986b38c461a412b82563164632412b82564da2a05d4051ebd50266028c09090e3002790cf2104be3beaa02cef32809501e2cf840c9de709841318ef2a80b3be412f8f1ea807018c65154018ab617b29ffc3cf19a540068008c62a7fb2f4c53784bd17a1206e2a083be8f9f206c3e753fb897e131462d49bf8a6a00ec4df53f997720da454553f79df609747904bdd89122f72800d00114492f6e8c48bdb17c9462639591890bed213e42793dca0bf097c82f53f58a52015c8a1505b8ac210c42f64a6394c6416a9f9c84f24014fc69d18c0c909f213c9e84e9184ba3a429f7d1e31cc54fb62a08c0ca7d714c481c50d18a5243429f4c52d0a4e40da864c5290a5e14d4864503da09a097c81e53e380864bc29e7c61b0c854f269e78bfa993f0f6465193c927c6129464f53e79d22097c74753e580aa14bc8a1c033228607e2833c43701753876814906704ba42d21d8c3b1006a38729f1cca32792008423549618c6a25829f0c52f03f14eb62968176a0b74f845394b93a0b6097c8054a5d94ba29a41ae8b929347268c9d651f58e5a47d490153e186ba2e629e5c4bd184529761b4835114b94d669ac8bc0933326649e553bb8b6e4f429d6d3bb27592e561ae8b9493330c6c4cc40b98036009c05c53df848a4dfa9dcca01277230229e4c70f0ac2498c9d842a385464f2418d89e0832b05f425e8194a7bb1cb41cc4bdb97b6122c4fa53db86220c6c4ee4b6782fa05ec5b353c786d20e428c1d1830be936269e38d8913e94f665eb9359a6b227c2531c36906a2298a9ebc15b1f81316662c8489144d4f562aa9258a7a7213c9005369a6d2288a979d1dd25e647029e8c72d0bed4f3e24689fca79b0e941d183f693474eec0e881cb13454f2e52c830f13494f261518b8c9fbb15847ee42dd8f520b729e0c1b3037602bc5b952b78b3e10b4206507f80b6082a734c1ab09e90d6e1ac835b14f11eb606280c315dd1e7e3cf87ac833704940cd46fb833a31bc37d8c88928707440e3894292e31cbc83f40e38ee6038a4b2d3c113d5258608e846a92b313343714933926625644b88319126d256618a8317127d24ce5ac8959063624ca4aac9551cd225c24aac961062e0c444aa4961a56e2d621e6c05b079924d64b2893506360c4c4b0496592e224fc1878964a78f054c9e2cd8918092c062448b0095ff12342458afe9323054c4c853c38036009c05953c186322c82914d32f161d31d627192289333266c188899898e719443714a2b98ea31cc5158a2e98e712342458c729457))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0600b818ca5db3f4481182db2189401e80382d71a2d401e8038fab05823e72803c2bf05b2401a255c719095635e2932c6d50d921c6291ecb3d091a270a90dc42b1cc5466626a89d2a32f159433693168eef073425e8776a31f12e42628a9ca247131c0e69122a30715943309316a2d3177ca0143eda4360fb289bc1d3226d45162cb85990e3144de06585d9085144863148652a21b1cc434a4bdd93ee2f745f14e7b823a44c24f1c9e31cf60c3c1858b2ca1930b3c97b507d829237ba824c0a5014e16a27dfc70f0e021a52790d0c9277a40a429190269cfb191c324851e9cf7274418489f693c72c544f1831516e139ae12b82530b4a0d1a72dc5650cc20f82721cdb70d2538e67d382bf20052eee5de8487177538ce2938555132538b62aa90489c57404c33a90169c1f053c1f043b787760edc1dc4dfd828a37be33084809bc7073425e84ee9bbb16dc2629188819303140644dd78cda465a1f6c3ed205537362aa92ec9b8b015498f45698ad2088489a82169b6b447c2b94d9f9b2644846b044a78b46129c2094d8d815a169c12b4d798c6211aa6afd45b0fb93366053842f081d20be66c8cb68ed3141c9a5463b8a2214242c645ad894e5052008c4710aa60e7433a861b0ed2004400683cb0fba1d043ec8837107220bc2d6863a9ab33354215910d002a005c99f83dc8ed3186c2a9852b08e219d423087fd0ff620ec42987689a8b15143294d019a021e1a6a0c6df0ca534b6250846a9a3b0b1416b82db1f69345e68b82c305aa41ea68bcfd3057a3efa655ccab27b933ee0ee8143063a4c02661c663288532ae3e2875f03aa49da645c1d506d25072533c30f109d296e28385150ca50d6e29d8da486ab0d54533835b14b532162749264981f18bc1594ac78e3e4d32560c5090b812afe0a7866d041a0c1250cc47b07c1067e6978a3481d700fc8a240e581ca067c0754a13835e06f40b746f58dea0caa506c5050a22194a4d5d18323e121768b48d82908f094c052936c8f4b005c12947a38cc61a523c6c1c9231d1de61118e308d731ae497a8a128d730c5c18d89c48c7b27b45b5830b164515be2bd85810a3d08061008cda8a03146428685c889b73c1c12e8f2a87db07cc90d907d05863f6a1f2c52727d50a962db85b918d50a865058c21091630a214fc5170a16170214bc50f0a0e1632105c1ef285908262c38737063e1a520b6c08f02e5055e7908f6c82030e2c9a881011af2098c12e8e33163e3712080c0611ad63774118822f045a38b46558def0aaa0154171820b0f1a1e940808157053e0a84081861d1a8a36dc71c415799f608b46f78d6b1bba0aec8cc8e38820333ec03082311c5a15546b58ddd045a37bc171822f19560154105878d0f4a055c8cc8e39057604020abc061046238b42aa8d6b1bba08b46f782e3045e32ac02a820b21fe20e43c6883702ae0a5c14e81031a8a36dc71c86770a4a18f4423856e82af08b4030838b071a0e3c6f781571ad637741718ac106a24d420abcdef00c206f41c581af071a0e3c55f8ac705c60c3c6ee89ab26a608bc0b6415588560fb2093c03f19c902660e881d51279025e5458c2b098e3092049c3e51c56025c6c685010d7200e40018527076602643e587d1106e024c6da80c71cfa526c6cf821b1bf9024e1f28e2b09ce13ac0aa8093081e396c20c949c813302640938cc282ab0f9471580971b1a140435c803927120e6c0f2873f1a3a016c7214127812e08bc6c640998132396c6078d1681330a941f28e2b0a02000c29380971b1a1ae401c83b50f9643fc9c481290736322c26d8127018e07941d782090e7e374c0aa8157018602643bc41278faa1db41f28e2b012e363428086b900724e243d1815b024d1e8e28080971b1a1ae415287d50eae0f9471580390f46049403b47a39cfa526c3e888370a024b7c0014501812e08c46c6404d809a50c21f2c09702be3632152c4e909d6015402b8d5e849711c497e40979a2e140472d82a519860f94715853500760e6c12581e31916136c5c88e7b1bee10643e587d50eae1e8c07d80772742054c0e78dd71ab24e240aa873f0132025c3bc47a380aa031c1128db48a03092c9cc8dcd04be35046428e7a854b0a9468b8463814244da1f2cd1704964dcc7358545037e13a40d884e7181e011c72d910d261e47bc1f18cc31ab205bc721815b07ca11c451483fb14190f9666193731cd604840df84e9036213ac0ad847102de2862125c24b054b373412f949c8497345c73e8d2d05b64e2470793991cb60e7ca4d85330142092c42e8de3247a1e8c23182a50a9a0f9419385011b6948f616d80370a664d0242ec0a105b600dc9cc8e5b073e526c29981e3065e0964129858f0a1e09dc6da83e50efe4d021f2c4e909d604a42ac80031c860f941ec424b814239f469682db006e383c9cc8e5b0a6638ac1258de3065e39bc42e424b9a5a39f416d803727124e6472d949b0a66092c42ece7b083248f442e424b85b600dc2998e6f064e092a696cd591a5a345aa4fc0fb2449383e7078263293b345c5c88e7a9a83097c12e8d411cf54e2608281032711526e30e861b2713378c9c48e6aa9331b6c36e8f5a85bb0b743da549781861de2a4ac66108f9524e1c785e90e31520e7498ea7058a3a3aa34c4cd026906260c49482807b00f4a345491814e1042a3ac6a928ea) (ReplayFast.packedGroup 6 0x47744504501841609be136828e834f07bc1ae828d03d6143428c85c5281504b60f78f1e805700ac0f581ef0a0202e4a05402b80560dac1ba88a4805723940158369116100ae105851d03e207ac28681ef117e00ac468824520ae3fdc14982c511924194483864c805722fc485830711ca07c40f581ef068605e445881cb07221f143ba802b20ae3fdc16181908057242c18388e5041607c40f783431162072c1c887bd0f8a22ac49584df120a23240bc83450d3222dc448838900560c8c49787290cb220c42ea828d125900ae47288b1039622fc1058389005607b400d889f025a04e409281a704de3eba485c20b11ca07c40f7890d048a23444558343120a24ac0bc88c91162137c0e588bf0612242c3e28390921b23940f881ed03de40fc82b905905c6232448391db125e0c6c44f48b7841607bc472890d11a20d4412288b71192241c0f58ff703e2415c28e850d0c9a22fc1629064916f082c0f788e5121a23441a8824503e222dc82b490d91ca075410580c301be0e240f8802703da07bc00d88ab068624144958179119202c445884df06d23c4479882e305ca34dc1c8490b84160e240f881ed03de0c24835904720b20b9413781a6920f07c40f6831f294524160f881ed03de0d141a18707228122de14988be91670f841fb420b91660a2410548a191420d5c1b788a2914322dc1ae88a09207051403c48ff9f520ae480248fb8ad60902105c8b311f6082c145845291fb0dfca26837691e71c8ca2548e190fa21ec1a9887691bb174c42748a9922a22a425e8910911f0d441b488a2910307ac0f78886841722cc440828b0415220e0ea941e84170a2428c88fb004e104428693c30b8a223c48c88d50b6e23ec0f581ef1f023cac783825d11ba0fec44188d703aa082c96b48dd83d63c1c0f78f2b04ba23ec483888b2832237246ac50d0036133488489d2911f23ec44788fb03d607bc2db88d51e563c1c12e88e1121a506447248e191f6238446b85d3018a48cc45248e1a4d20754105c0bd27e6173410548d5910621f444885d306d6487c43b488f911e242c470892d114f0314934488191660a2444088b32786229c14588fe914f229c39688d4914f229c45988fb11e6174c06281eb03de1d8477992d711a923ee06d85eb04151fce1fd87f291df0a342e248ed8d4a1b9a37ac4c524811afe38f85b50d7d0b9e37a82e69157062c45548db8bca0a1a2bfc7290afd23360ec85d3111116ee27d85ba8983305454284c11821230e2aa85290ae522d601c9193076522b60e681cb039225ba455c1f103de1ac41a544af896a12bc35284d881d700740dd80d501b205d407581709137226c1b383651549226e5ad836d14992266498839091131cb49a145c18a6e170242ec5d510ba4f42443d3e71d491fe638486e68f6b1ce492547438cc60c0a28bc2570691142e38386e6890b05f425f83a986d234ca1d2cf971f063dba1d1c353072d0a7e7a984171ead04ee3a18076816b07449ee40b3a23a3702014c0c52955007600e93bd0a160e941d4801d08fe06ac05a92570dfe13d49de89231135007609d80b50052007447683a3239a112422380b3053e4db21d1c917121e121c1d1891e870747e43da413b921e02d449394a911da1ce42248447087a236c27a8931070606a40d69299113204ec455891b1226221c4819373116a23ec0be8c7486c3031491140b5816a0d82230c1b302e10e9e8d6847102121884a30846086c30d841d38485121e4ef4285d34d11311216243891e874f0d849c483a387464f3447643a389da52a448740d181a210ea1b0c917090a22ac1d188fb11860d8468e891311da10f47b8890286c30e9c1d4892109ae0d8446643a3890a142c28b88fb1d120e8a242c485277a23bc24293bd0892111c4448925087a22b448288fc890b0e941d383a9121e226492b847f090a4d04383870f036606ec1c388ed089212d4223843b110e244c48d890311f6073c45a937307f61fe40be88aa958f0c8c0b645f98e5a17e21d1c3a3074a0ea47bd8ac71ec63d9a7bdc3a507523e242388f769ec711c47b14ac788322b1a7b8c3fb158f0e941d383a91ee211c47bd4927923e122c44c4923a69a245a482c9050392174c0628ac701ce249c3ac8d1d0fe2248ca55c3fb23194f3604793cca953245c24488988eef05f43bb48c3874a0ea47aa84711eb112161d283a9090a230a466d22f1199529e3318690a94b198c96441b983721c62a51c66305fd038e0cc81c901c5528600987ed081152763af8d7ca93714f469a42098cc608226fbc52d1bed372e6e58076a62b1c1c37e86908937126c98a507f8ab241faa2dc68f28871c1c372418189720602a18c1d701cd50b60eb922ba45613ba9f5c5d52311347626693ea9a2f347468b541d8ba64622840c1d723111dce3b98414a06b40d416190809d233a5c7488e8e9e733ce47c853eb874e0ea48c247f3a31a1fcc42b53cd8b164f329dec3a507524e860a2847ea7330774a1753898cc2495a9a8c24526a14dce1d283a70b9a174c21d8902a6db0e8c1d389d311f54d4641a923926fd02d607d8029003a02d245ac3a5074e030c06288b4a69b1234244934d123e19844875341874a0ea409c813b26814d362449257121d3fa606d8fe8a683230c242890e916b240c7f488b4a67f0a2c12b4dbb9b763c1a98fc53f0b89)) (q (ReplayFast.packedGroup 6 0x184e00186128d2f000c34b462f800618ba08bc003022d235e001925e91ab000c889485f8006217a2b1c0030ac51a16001868491a7000c48a48cf800644b2303c0030c0d232e0019126821b000c086471980061c620e1c0030385231e37085c6918b248c34848bd800632641ee48bb8e7251ba45ccd8d0bf522de5aa848716a122ae5d7848913d51aee30d86ba913f1444328487980664b148be881780664d2238ac02504b1024e49e893b090e24fa001c00326fa024a29ec53d10c51c46157801921f91c0e01f808f270515b601f813289d70c2c5b744e988e2451a273c51b0072339a272ca57170a12f45c3444f82b646f2225ca9f1536121c55142278d722f044f683191645081e8bd8c20837f06c454a84bb151d06c625e84c7186d000e00184e7113e04a69e58a8a818f145428485c48007000c227844a800704a427284eb089a105c20d80031c6e2e4467f400387de089c2b682270252000c27284eb089a0f8c5c88d048007089c09484e509d6000c22683f117223242001c227089e112c00181290362031c69c803103ca015c1cf84e509d6114c06f80750ea21d046c983ff0e7e2e4467641b1844e06c49ce82068363048403881bf0e06139427481b10e221a340b7812a844f089c227d3651155112e1138b911a15089e09484e509d631b445b412989ca139c27585ef0896103411386150006184445b8e6701f622e4291844f07c60fc471f8cbb00ae000c0948571107220fc3a08755049624bc6e48e56844f089c27584e7089610342728611102e22da113c6110836105c71b83e31c9e0fc466786150bde000c113815f1b2d089e0948529044e15c430c88390e82092c8e28e72844f0e7c0f185290ae2089c41c444b8c22112a385c05710f1112e38a870b115616a445b844b1172399c20b8e369173107420d8e208897011c283912b089644a245bcd230836342a455c4e709d645dc9c78cff083a348a44fc4e5153e139427393fb18492276062925c8c1f183ca3948939dda0b6c783488b8986420a43ec9b3091a2bea43cc47102b6041424888070e821fec99c47df81664bf23d0c7df029211fa28ec675075a14063e887cd106e20ec43a41ed83161ac434d83471b1a4534917402783da21e40f6802711721404396872f117a110c45d45018416030c015834d2445091612280c30f421f1413986f3289107b6280851d03e207b443e8307113e22ac4458893062e22748ed88c691170b84186888a91570c1c452c5870d25227e18c830b062a227a442c4c3248121f6442802b069a082c45588a503aa21f2457d49d0f8922ae0e4820b018600ac280837f0a3a0ddc353873303de07c4a2686110dc612dc0bc834d242d22a677b8f51058a3cba446c2db1f65222e463830911c521fe330869090ef0aec77a40b1907637ac17080b08a3b147428686510a02009c015834d0416241c221843f10fe21dc46f88c503aa0c2443ecdad072121de469820b00560d343978d9a8b6716cc427477383ae49ba058c573261201da013c20b10ee030c058802700560d3443e8773116e22923b9c1d700560d34105877324921d7441387c3255247ec47288cb0d4e4d3a43ec20b00560d3446788af1156072492489290eb605f43b888a9032d21ee3b894508ee7075c015834d04161dcc92448778162009c43b888d10f622ac44584bd00560d34920887c81632214013820b01622424457824503924dfc91c92488163082c061802b069a02c446b88b78e5e488a058d3510415009e28088b70172006c2238027016223a428c8027082200ac1a688d51202221446c8caf122134ae486816e9a3b14e43294c9980d63262657c0c503aa488c1fd8c9f81ce1bcc9338758825b174c09642dd85ba4a8a5b9d025058e3ff206cc0d900592aa61b492408fbf11f46698665055d0f263ef83c8954b033c0164a198d4a1b924e5c1cd1bb915de38787010d1d15d62bb84f70ae924be0188d2a925b1584a1b492b844a0a1a00ec01d1cf915be00e856e924f0074a3a403d803a00f2354c01d0d51062600e81888af300742bc43d3803a0f4a492c01d23c9248e00e944492430074a2c491f803a4f02011c01d0045179e00e85e6923700746574917803a46ba2edc01d0bb5245600e9186922700748a5490f803a459a0a5c01d0295243600e8b728b9700742e5402d803a00b228fc01d0a3d0b9e3e087bd0f561ec4173490b93962d62460d43d1e11224e0f881ed112623021bdc13506f5241612f8f0a91c312f455445858b0a2346330932a837306dc0dc48c983aa0e622fcc5d50bf115a61a6900680db01b42b448bf89d2521245bc37f005522c62b28a1887cb14d41f248a38a52175a03ec14100f902660ec809880f7197403d488f8e5e5032418c3e31ab1034e00e826d0416034a007c4df001d0ba62b08c9e833707440cd426f89c20ba20d3c587246d04b62db93f28173143428c912e805700ac41881eb0a1a14640f780b9116100ae41881a703e207bc01591dd1146082c013801b0162091409641a784de07c40f7802b23ba082c013801b034e238443d80b1048a3c7a0d3c02b017207c40f791dd03d6143428c81a71196223c458c8ef281509be41880df03de07ac013801b04de02c4308940a91431cd4929426f8416037c137489f91c6241c4604893a3b6224a448c5d527e520c60f881ef0056) (q (ReplayFast.packedGroup 6 0x12fc25e8bf6a76f00e476a4ec38716070a544c02b003a1b92260cec31d7912ee26084bb276e2a22820c06b028a0f8281fd0411fe138562aa8e151bd51bb6376825f04c640fa768c5291ef53b0e7688ec2a0b34164804825f211d38267048c28a817143c1f04f29807638ca760c25f1e513ad67608eb504c23ae2760c25f04c63b0226dc4db2815503678e82611e8147ae28291ea9da3097476853ed85a24bda830c18b09a105461798150a0a3418412e908ea083410412e9050a7cf12245f9490d921a00b40868170a7b7169412a53d7a8be094a9e8c2631e814666a0a9198a79b375ca2a8cd2a7973d3c77b825f1e394f262628864a67b2fdc9208ba8917b05143374335a6124cf41c5892d267a0cd445e53c38776005c12b850707710d569a28354a68f1574337534586d20dd41ae8b9ca67b0954129850f2689498e39986e48f171e2c83f4b7b96f628244ed831113d529e61b1836f06e229e2736c5bd0b7e243c9314b7b9cda0c3c18d8b7aa47b30944328bb89b934d1c6e493db13d937266e4933c860346b418051f9a47a47e29e0c04b286537ce0548df2a77b0cbc15685150ef94eb62468b54a72f46b4182539188ea1c629c7c5370b8926de4db8aff16054e2670381c2a6fb4f245fb471d8e4e1c7463f53738a6214d49d6903aa497242432849158a721b1c48a46ab86961aac9254df599120fb46fa819c94b30c5c1848a58a6db29dc524830d14a93266197914d193216a29b2c70f0e021a429a8c6ab0d5e15ba73dce7b226945068a08846a69f248c346534d952a170a984c5a526114d2608a8e3e9c4f1ac471353438306070c08a834aa297007c8a5534187ca0fb299cc00307c14c2619b8254a60b18c48df513795aa27ec89b8bcca583394c512529980060f7a943c02501b949be48486510a0a19ba488c0ed12220632934c6cd0d4a50544e952678ac623a2932cc9913a5487e366921ea4c746b438c525f840e30927fdd0171ff60b1c7cf525d80060f6a839d01520e63f1a642c73111c91e868a687a089d72cac27589f48cd33214334851e9e3f3c7c5f2512b93e22f3c2448bd29aa3354403b4b6f96de44ac5f2488b964e2d6c5aa888b168537860ce8c6f1bc2322292bc1d3126d494e00e85768fbf149433b87dea4971abc28f5249871e24b48bc51878a1e461a758c16102ba3ac291ecb2f02ba3a3291bcf4f1e8e106c7a54117822e46fa90fc6d90e3147e65978e94a3db19d47a64dc99b9247b2772cee11dda106477251ed86262daa8f2c5b92581471649683dca35f0ddc1bf86d71c7e51328d6c66b0cce147a4c8c26d04160e3c1278335121a070a049c9910125464e28a82b28b47168c38c5073858641ca8c3c5150cdd45f634186890e3145ee0128e6ea2cf19bc38c515d8b3a147a8a5c02502a145163178654a2870cd41bb5141866a070a455c8ab176144ce36586d70e3144b65b4830d176944ae18989f4a24f0dd44fd4eaf82c23aba23dc06b08f5444e05280dca187444c33e867921852b16562830f1371228e451908ea24330149db8a7ea227424433a908c8b932a5449f85c8a1f719bc49f50df9c862b1a757c15d1d5d43069eb8ec6a17707fc030862f05ee2a5428f48a39146430285ac4af09a141963ab8000a0af1cc437250078e0e1bf4347500591362f641ba8a6e916b056c9f688b50faa00347fec757125d3fde02391289f83424416d8fc09bbb46ac33a8ddd0f993f8e49188d29fa310ec2294faf8a821712280c6750a0246aa7c4c9090a3d264e29389929f070b6c7b04f7b80aa1554982492585a64092303c563042d177639b86a70b7e248c38c86070bba249207bd32b0d2614fc49140ed81ee03b40e14f718a8a44827b1c93912ba04944a44f579eae3c1c2918f049eaf14a42978f929e57243c3714f23969e293c5af85d323e93c7e1868b6e9e170c445ac4ef5a47a2d62697c1890961067e697915d033d3bce38684b289ff14cc27f4e4f9c9e46ca744c5cb08fd39f6a2e848e9ce7202c2474e678cc2498a72bc0ab014e237a727d2cb272d224e4498f969c7f18bc15743419dfa3ddc12f8f2284b70d0412d4e37a1a617ec9b744bb898e12ec5414e21830e379e0c1802c8cbb1a4432e82ae9bbb20ec2ba447b88f64a1a6edc0ab08253726187831b170536b66c6869a9b2f023c8b74d17871a050c0e14b739a2e2dcc7d04d7988161ab4a3f843a9453121c2468a289ae31cd426684f49ab34a2ca0b816e9a7307740a281709a6f034c1434d2384ee3632685c42b01ad341629282c5228501a603480650385228e7e88ed1217610043ab87530faa1e0c45190231a0a057c85a4d059da2149c9f64cff8a4a43ea676c53123d9126e20b849a99cf12048d281490261339670b82c51bb5333e01f8b90997f02a40e14cbb864605ca64cc411081e168c2584c918a7e35c452d86250c4e183c2e14c6d8cc21a5262fc1870385192e1f584828c27192c61b86250c4e184a61bd4270c95000e0018c98925b000c496460f8006183a607c0031fc52e460018de6952b000c8a244ab800612aa547c0031af124fe0019264908f000c423493d8006303a49dc0032925049e00181269253000c62f4915800650d2488c003272118c600186309213000ca294901800650e2474c00321bd2396001945691c7000c67248df800644ca46cc003197d) (ReplayFast.packedGroup 6 0x264e1b589a689833ad4260496592ca4eac5b78b588627266452a899b062629da4b2c965176923264c98f4c915f22bc46449939d2a3d0c01a8f0f0aaa3d344c98f4294632e9c8508a3113e9428618c831517c9427e7a18f4f083a3d2a849d13b211b1a9c1bb5059851636327fad1b50d3602aa7d9c69b23320d22720d0eb1ea52fb616082d91f652e9e5ac8b2b0636273a518c31714612e4e4fd831917d929965329093083a427a532d0972156105c85045bb876a16ec4c9435d86ba2e9a49ac37506be299243ecb93212d16267208ff520b104c63088589026221f49e2932b04121984455c9db115521f62c4824107ee10fc846813105160a349ec812b1c620a8c49a872f10fa030c9d98998a1233d4c7ae8f110a7a3a5a098c1310b1242448ffd32b237319846225091a78a04c62c4824107ee10fc098908da3fe1a4c72d801503f904c60958589087e09041468585211a0124704925b0262141c012935b296d42362c2858907ee0a349ec80991c1242341a683910f8a1d7c21f828d2122288c49c8835142d423605b908c942b3d3450a8f42a12302dc8fc508d9f864c6c82845898b0e16249e25085a37215c2763d091211a42146ee8ec6a127425420d9092942b3ab450a83b30f9a20ec2b885551e1d2a3e8848019151d53de2689305095d53d636d85c6a9e7505c0b94e878cf23a1aa78c449016d247648e88ce9537122c54d54dba8aa536aa77d459055d53ae63294eaa9db012c47154eba9a20fdaa74d26f0e3111ee23d843aa9cf07bc46954e5835e06f40ba5149835a4522037c3d500dd538e2af9298a9c31cac3bb54df870a05ca45bc8b716b150ae2f58fe901b650aaa6ec8d90a3d536e71883d9196a159418154d9a27a303414354d58bd65352a6bc66107bd535606d8286a9a7495428f54d18e3224b4337540da35a0bfa039c03500e53fd613082631fe93ab6293852d215d285601a80391d59284650885b514294f462d085a5119d4146a068f4e9c83414480a463f8c7e3d3a5dfce41177d39ce19d818c8c8b1f4433a8e728c7f4f4477b44f98c8a13e431f51eda3da3d42a67c3632445533629f80c70ca145c642180c522e1532e13d937691a71a1c34088d2923b189c3628d1c91a7234c4848d1c8d7f247437b86bea74f04641a44fc19f82402271bd4590561379e157914d20f936b66d68e3696770d141a3824f1bcd263e9d38c7c800f001c9ea485d96762ccc5908ab7167e217459a4987930e24e4245898e88db14a42aa846ca993245c1434e779f2e39dc78353fba7f62a7aa02cbcf17ae122c4f844dba80a136a19bc33706f133263a08cc8948317542e98a409fff0bb419881c296e740ac1608ffe8ad315a45b954c79f46408225ac189096953163498661292a44347b854c38e261c1434654c185624bec49454bf805a516608a945895272a4c2e354bd8e721cd432747a38e721e8aa5dc6630d1952e638987050d1d41c67a58f43082e3d1a7e2cfc520260b0c83854b788223f0aa5ac1a9205d52ce29f8a950d86170a696c59f0819344668885151a5952c69df862b1d87046408a8ec3055952be2cf8412a95b248470954ab8e621a3aa54ca01166e049453f54a1803a134aa49c6530b474bec484459f8b3e168a622cc451401522e52d948aa5eb0c6c97a54858d8e4b6aa3fc6c525b52f1e4f78489178d4f9e469913300552fde9f38bf6a8eb16942d0917ca8e7171c3988a930d19512e01d944aa8df1ecc5d654618e721a32a2fc7310dcd51769cd8411081e1ab48be4e518676394415944a7894e10eaa25c0371dc14b6e38386fd0d1941e622b948925b53f3e28a825698872a7c54d8489133d2a4e29f86cf152a17121b6cc4317820db45494ac18a2a2b027d1cfa305aa0af47dd4fa3a0f20b0c7e742bf9ffe3e8c15f90189dff3bfc77d84171e054ece1b4922281d706b407547b383a21eca88cc56522314d260de9348836313140d8492b8bd624aa1e9c57907a54b16319944a8e3b1c9438e4d798bc635e2909c1472425438e01d92c490370fc440d48b180d622c2633c4a10a0e104c012850908d52eee19785090a0e4ecc12c47a78112020c04680270059158e0ff8562801f1e9c0074a67873e52823d9c5d514cd004629280108193075c0644467898a1eca08dc11b08cd2d868718c67153d2abe16a82d71f910dce5dd8bc086cf2abc1b9836706da293a1b9cb2b06e629ca557caaf17ce0d945b053a9a38612d2594c2fd060607c48d64181956a2c645948b2b03022c92972c31917ad44b618b8315144d2dbe18a8a0896d744b418493a893c30c5c1868b6a85470a8c5b744eb89d64b944e7830913c14b9618783151625276e9748309062a276a7f1cfe3003a4b9284fc419213d50d6a1a81c2a8b304640e15457890e309263dc025030e31ea633c4c918cd49e693c81989117222c44d8b26a68f14542d293470e31172e2e5848093db074c4f64e9d9d3a106475250e389da438c04b53e7a7ce27f2a29c661221919a63348718a8a31ccc374544b86660ab2055c0ab081d5126484927ca88b1c24374543d8e520e4aa1cd2cb08d2389a2b1c0610ac53bce0db8ef294bf0974793435186a20da452f41838692060c71f8344840308041015437871a052c01681c302320c12a1ac1891bb5509e0128e62a83f131c53f518f984a04a68c78128a82b)))) (q (q (ReplayFast.packedGroup 6 0x1cd481a938f05de0bb41c680c70b5624fc2e68285050215a4557832505de439449280b7004e46d415381b5030e1e9c0278b01005a0f54a028a9b27aa509c63446e7955e15a42e3873521ca031c0d684f30ff21b9c35382b1004a39bca124439955e15a417680c70b8e078421c8c790b3a3d6c8bd82b09eb70e347ad4c798ad2031c2e38dcb1fce0ac4523811918f23f327f3c5c70ff246d40da942488730bbc176838d09a21b5449f9035050a372c34d82b11c6e009408c84af087210427adc6a706764acc0e14285871a0a147f38e36850b0a1491342819c6e0a041474ec39d862d5252fca5f1eb53f4e8708f9e9f8308347184faba9b20a3a7d0caaf1f3f4ba45ac4c778cee33fa557caaf124b3f4c63b89251f4131de16682cb1f552abe7e08aaf202e0b647cf4b258dfe2c92556caad097e31daa80c3e9087553e662a94f8a463075c9184aab898a12e45554fd3859e0b241688fd2a9ff478410b54fd842e09027dacfb522fd39a637f8e68a9f70fdc21e83e0a15b42b433a90a8a9f343841aa94dfa1862d62a6bc3f129bd534e8a494e5296f01244714a9ba80a0d9454d549b87de0902524ca490636265a7eed459055530ce7ee847c936f30cc4db50bfa2f2035c1434fcd9f9a407c16d90bea92f0c8c09750938b320e2c8928183206b0e341778a9497b7268c51589b50baa4f545ed4b45968e121c5a24fe5a06a3f927e8cfd108a93afe4c08c271d7e2ee2815c1dd02dd409e0ee92ce99cf0f8c66940d5804e0f8c06a84528ccb19946734fd187c63f42744c1131d113aa600c8ea887cb424c1f2902b0a4a409a85bc2ef06661c627e5cfcb05b642daa2bc38b0555497603183eb18b1294616b82bd1e7d28ee51d8a5098f304d47214c539c1a515c9ec403d804e4d6c01e4a4598a6497251dca3b1492265c3d98a44962319645884b01804650da57fc1ad09e92a6e54d899e937315a448549b7987a12fc63c49b5936e2bfc4da89b895ff26dc57f8b0080cf029403380dca8af026442749b5890e12344da543597e2300c25f8a7ea84f3d8433a8f5ca50f3d944719287026541ee318907aa6830b841924c219852515c610418183022c8a623c5a30ca12a0e25c84c5150526269a08df49107311c4c48bd1110631729fdc43307ed4fbe17682ef067e06e40e15021a04219d481240d581aa10ea9c8c3d719a53ade38e87210e56320a06cd3910e31035606a80d896e72a5482d871885832dcc78482c12006140475b47f98e021fe2285c6ff0a154f56498884ea75b4fbc9b1521d88ca46fca13911094ab207c52a4d778baa4872672cce51aed3f6e16a82d71fb54e462b185eca38f157449f507ba38e128c9c8907aa75719d49ea52e9a75a2722909c6751c2146464e18ab7167e2c843d98b0aa31f243c3734b1396562c4c55d89cf0f662d7a19fc1c3067e38da880caa114de25244418a96a1d729345a184bf16a5424e1f285330a52432a848cb2716ae506c5a650858556303c1569459086a4bea83dc63123853b0e5a984b916853afe4418c1a9c8704a49fd918e828b051424086698dfe19a25b0cb2710ca2d5204bcb61012d19a6383870f0cd1376e32a82af027e05ba6e5c9610d36434a6c2cebf05823ada5cac389292d2e2e29f94bd09ea361c36d8d84967b3e9c16c9038954719d47824a9b95362a8a592c7070e1e1c4c3344a6b8b36376a269cec3055d12ee31c864f284612ec26990be9433166c2179434938f24b428f493d9c2638fc2b4471596b2271c18d8b248bbb464474c45878b7a17720ccc5a5067a1c5449e4131833204c42c38a191c8605ca50cc2410b0f161c0cc436d86da41ec18b8309171525de01a80551b95229e5d689771816229c5fe436da0f62db41868bd6833318541208131033242141b64a15a1222cf2464cba917f60c5c599436d8c2218541b681310332483c383866724c609042a38650833306645b58a14833318440cc435186a22e54535419982620db430a824111920db450c84b7069a185412081f30262111c50a8173233a496c28483770332484c67a419982420c4432a9241289a4db412191010331286630a824106da04c4464861504820db43998131088e134450c8db702e542161bb92132109424660983171761421667a81729f6701542aa9084919305cc6db909286db184430a947b11920db4223942306fe42421b6c8c928f618541b694231f660dfc7a984d921d53ece1bf8b6e86db0db421f828b28f604c41bf919d09b2274c6c68fb306aa39021b6c37f02621854a3d88c9048205cc6db8b6f06da3b1e33c867d1f292326a3d86150bde3b1c84f88c89d8f185412081310bde1364223817306fe36dca118ec6a127424c37547778e5e1dda5c1c30917050c465c68b5916560c44589507b96b22c9c1888b0e9f6b41ec16982bb1f6941ee7e982b920f5466620584d09e3f243c3724b8d9e3e0c2418b8b8c978346b49074b6b96d646624f0cbc113c22c8a65fc0a5197d46665ac8b0b06222c8246bc8d729a5449e0888928a143389c6c6922e932742844c9899aa1430da48934eb5944e27c418b89c8974f00649824b6f9ea63c447ae949b1d2d04c650a8131088e259410489da942b184430a82410bde51ec7a68f431d2a37747a88db714292da632f94d693b74ba44ed89eb06162da252ac42f0385269e72d801f1cc5) (ReplayFast.packedGroup 6 0x1cc01a8e4483030fb41d8819c826b04d48e08a911556060458492411e452aae5238e6c95232aac188863e93c31954284925b231d24d6a7792fb1c7d0dce1b984599f860e947438dba86e72a441b989e1126a0c5c5c1437386e6420c22c8487186930e67d18e39298d2fd625480aa94f74cf453d941517e92a465488c39177a314c57550bf948e43a485f51cf84a6095400f940aa36f0ddc1c59140949f2cac1b48a4e9b7f36fc7af4c1f9ed63e4c20e8f8c919b233460f5193836e06d48c946fd8e0e1bf4a595193a8b24efa356c38d1a2e5164356437ba5960dea8c7c5110a121634a7e516fa9c645bc1205179865e464c8e750658a4a46da81bd063206e14ac81c50638a521494291903a9fcb41943f04f8b965a21945af4e739d82221c1a080010ea21d041258f011f1607d499a46ad815239ca256d2cb2366096435684ac9e473c8c5954c11950a2ec42428c109fbf171c668918e9d833c147608f92958349345604fb98baa272a75fcddb25f64d22728cd8d299610ea6d6c1c328b23942560d2b91bbe2b02629c5d523e92aae22c848715192a9e0e5812c951b13b45558c3488b32a9c22c8a8c954f131425c8aa68be317c47dc4b618132490a0e7c09916c2073c4b74b4584aa136a558d36f1b5a434a4c8c279132124d65a28b588d5706a4355435d926a0d745584b618132490c4fa49a784be418a49fc1cf172924f620e84191fbd1e8666987a0840b08e41024925a43a4eb2460c8c11dae13fc78d42058c22009c11d92f9040a14fc64886cf0d8624943418647138e0fda492c20507271844a66426b8a4e0eb2102c26b273e0814398823b0c2216ac1c9843d29e213d41fb92db0d7a269c0d4945f069a3afc92b9100872709ac3088205051e4e7c39883230d6608b411d92f904420c1c1fb8e1325b61af403d892d28be19848bc8287263644441c9812f270e390c1f6819d18de14047f243939d862d82135d39f0dc21844102828f0e620c8c18f92f9045a08ec11085ab072610f4a3083f704d604bc72d802112790e4e25b85ab060e24fc229866129aa090c5b0912b20020d8c39691fd072508169cf861125f208ec8b38205063a473414080c70dae1b2c492420584761844147826d273e459c1168221060e0a04192834d0dae1b2c1708c53087a13d40d480b7025e435406384ed07ca16ac8488ebf2202495c9d6921d08de08141d98efb1dc20b6c7b742058f961f4487f880b040a123c2488675024a3bba92bc6b3205e220c25f8f8d1f223da42808ea098a7184419285ab060e314a102cea31e2e0154102524d99a2031c606866f22652a8e5518f08a487075c92b52278a864daa71fd4571c7d271e54a89c6a42f111c2e3517f86c64fca49fc93f0bd6114a8bdce4314bd459e3708280927719ac49d46b18b361d2c2068e630d6231ea498c931133545760ce8c6f19124cd47f25113a67653fa695c0811a5543962b1821696eb0c2c5ba50dd8cfa368a85fd42716b1422e5919083168d29265248b58a0ef2d545a184c316b50a0e14191129cdb407c83b82b7211503de30580f694e329cc25c8a70801b1d5400680769bf3162c3494c618972130c63049b7871a39b201ecdf9007906c60d889b69feb1d2c7fa4e518152394275bc4ed1d6d31b639c8c6c9257036c49550bb896e274a7f3c1ef22b923c6013828d11e12466013828d123132661988c98801f00e40074fcd8d524ea2488c6ff24dd03e607c89109f57072490b4f5b8b424d1a736c7331cd9245636989149e4b1b2c9344ecf83e242ea309c5390c25249e29f892695131cc454445878716161a560cac128261cf48b34dd5a9960662629c12b27fe383462985d3189b285c624848d18992b165628ad294bf297c781418f9e82063c76e4dcba7ea3b3a63cc22118bf53541474b9da9961c621abc36306ae0dc45ce4bdb855e4e9c1564b0186de0d8c5394a5198be00b2476d3f704ba105c792451d8a4a14723fcc59d25e6490a0ccc1990e311c0e85f828e85030a0438185ab273a09aa381cb01011e0a049b380b70b8e1acc0638703063a19549ce823b058343a452882c08e074d9c06385c721c2315408886550e0623b429b913d0ff246d437f81b31baa0a3a580c12f05012a6e8d183f7259e4ce245ed27516990a06140808f02e608b4140808f1426436c9088cd1018e171c2d58a9b04d615042e28c0d0b363f4439a902b117a2a5254dc281011e284c86d80c70b8e15a46ed8119055a077489e86a708a6150429b892507ee1b5486e8e43079e3f34225c36f089524961fb845308620f3ca6846e78b3a490c91394ef25e5046615782ad023246d2140c5ab0502057c13582810a86171487e8019227a031c492822d0a8643f400c913d018e171c10c828f0dce536492682b0924b26f419282af22fe449452346e7841a0bf40dd94d88503171c14086e71f3e10e41ea48ed8482235e106828e8ff344f46068cd1018e009c15890bb11ae06d47d546e78a82442400c85c5227a031c2e385ab0ad22abc4928dcb055e0ac487290350d3646d439a8e43036a53648988bda850316ac140826a88731cd426688ec84d702dc526895d16ae2c9c0e4872d06d209ac97b8f5287ab29345ab8b43164e2d4c3968484850b3d0c97b8ef68503171c2b48aaf21ca0c9421c87350dce13d42b48aaf21ca0c9421c86e70b8e)) (q (ReplayFast.packedGroup 6 0x76c8b6919d0462006c1f4916e8037144c03e853903b6022c0ba814302e63fe409a8231051245b48ce9149051a238c00b801b03020dcc22294bd1716168c623856f27a2136a1b9cfe50a7250242bd84db26ee234a0c0c539051a0dfc36988fd122a1b1c46c937729cd04fe35387350dc901f609a8513011608c40ed828902ea050c8ce817322920a34471801700fa111409f851721c22c540c0413f80fa1114045914903b604d42898231051205d40a1828d069a0dfc39a84f5126a231c146813f0303292c5908b3516662a9c59f413fa3ea39da03ec08b2292076c0b988e30036005c09a851304620a240ba814322da467403e828d089a3f9409f85170d6104fe118828d06fe0ddc353813f0af616049b2943f087646647f1413f93c20dca09ac5130116112422085830b16159c0ed8175027e45b4742814302e63fe411882890ad64674146864f188e39b40c086d30269159e11881db051205d40a1916d233a05cc8a488e3002e159c28b90e1116d145e7ee86550c66145428b46b19cd6136a2b3d14903b605cc471801704620a240ba814322da4674146837f15820dcc8a689350db20dec9328e4306da48f21b9c34d0ad623f412b8d8d1eb6495c1b945138116076c0ba8143027e45b48ce817322920a34a7688e3296e005c120828911d2141428785110ace095c15788fd068612ec44f851329f243846b883d48a27090499483f7281112ee349910d0ca512be2a2868928ea3e221efc735275d0ec649683de866b301c5d691f5217107b65d68865180902a61ec93b10aca02a20dcc5111c0e4b1a045c0fb01150506015854b1e3d046e31d927c81174c8c04581db0282112408d815f1ab20eec1dc81b3002e141c284828904ae376c47e8e3882370504222844906464c8c04581db051a046c11680f1051206e46ed8935018e1cd40f641b9805606e42e387f91ae247749b1833502de070c086930111c50cd60b2891e837307b46b887350372468c08788e3002e06343538ab30dc906e60f691170372136a0f6c64f20d106e68e0933327b653a4372411b8282111422483232646022c0ed828d01be0dfc6b8873509ea231c8ca822d047603c414489350236450419a81651312407a08dd19506fe0ddc3538153051a037c47e91a31eca471408d8e7307a9050619193230116076c146814102be03c414494ed259e05bc8d1813f037238e422083b11bb63f749df8ebf018e07b4921873c876353b40af83b1095e171c0638541227a045c8fe44af82be136c45b85690a8a193c88491c10f490ec626884d903da0ec47d78541181a1b542cd94f68763057c26d88b704a615a400b91068373022c0ed814101e253b40b7813f23464b3c144823b02be0c8c991815301be06e48bc8ddb08d24efc762850907720f8c73988b68373050414480f10476057c04581db038623f40b290d5278623f46c681db0386059409f911706fe0ddc0af83230116054c146844107c636140dc85fb1c86457445b41b9837213448ad84ae828308ec0a04181a4fa1b442d1414186464c8c04581db051a08b4078828902820ec422686e70d62060408681651eca238c0e180170a26063425d86eb24d61a9c8c9889f25b246941a283df1ca11ac626881ed0d6206021d8c141051208b419193230116076c14683b10dcf39b42e380c71bb61b9c8ee90be8763022c2208141051203c4116832326460c1c0ed83b1108e05940e185131c8602ac4e9923c8a2707b42894847860e2a6c288889f1bb6222a1d8c22d02820a24991808b03b613440f683b10d630594289c84709b50ec61fb844103b64b3c8e784da828303c411683232646022c0ed828d069a0ddc0a08e6d118e33440638ddb0762144c09081650386062c85e451387ca076c96791a3253237d21d8c28d018e110435885fb1c863ce41ea414186ee0d3414480f1045a0c8c04581db218a05040c08165038646dc0c5828d089a054c06f8a7b13a65024215846f1e1506069679408828343141168f2106ee0a24078808b03b6054c06f8441028205940e191b7031602ac4e983b082831104790837706fe1a9c991808b03b6054c14680df259e05bc8d1804f1d3a2a6c0a086d30a22144c6ed8117068634bc6c683d513a60602862c37706fe1a9c07883230116076c14681b909a2062c88b81c302ca502474ec1db08820fdc4968a9a80e70154039425b9d3a3a620dcc6d90e7902a605481b90b4a096a85ecc05180e29fca708c029beb037c6fa8b36911715a4375888aa173506c5fe5069a00a18e468690c4a03f0a341ea4177a6e605da629d0050ad2314a6e5d0b9217a372c80f4c53a3ba2c22067c0cf18a540ce819825f20d149be2a283bca4d3145462a434391fa0d0a92bc6d9233d49362a1913ca487134437551fda75a43a48bd40d98dae1b2c899827f01b147d65f8918f8b6e301a8adc11725f64c121d8c8870762055a44fc505113d43a635291109fcb14dc226915b181a10ea791c02b121e517a785cec1110e0d047f292fc9d8b076c14688fd1d0f031c269491f809e247a736c28d29990cee054833b259a38da722c36f14dd2ace1c592f30b462aca71cc3b90776482c283801704ae136a49ad4591269361636985a324e1314e9929436971f148c29290cc9707361415e82d71d892c5652e91c128452aae1848317171d2a467858b1480e7) (q (ReplayFast.packedGroup 6 0x17e69e985f88ff31fe45de81d1141d1fe60ec89ec8f672d7c18a8a2e8e370c3c18a8b0c8dcf14e461b466b8e025112303c71905de303a2d2c74b1c4d159e03f919c8ac3086409844778c224be206ec05d01b9064e0e4819281532efc2dc80a8889b174c4e543ed8486136a1f2c01b051a46421ecc22d09b50cfe03a911f1b81053e0a789cf03a22caa035c06b003604ba19ccdd727710bc62d2825685d71c64178860685533b7c7c18ef880d708ec03542a59f9640620f6cbad06d229fa0c3c1870bf506e675d815b1f4d061e2b0906682eb40cc86740cf854a392205cc417137d02a62db8bea80d708b403580a9017205d40dc81ed05d60bb417780f1051203ec07f8a9b0386013c14685c7018e38dc19f869b030e033c5b986d522f507b60dc806b051a03c407f8e86837302e4054822d003615a4154822d017215a4054806b0b560c1c00d828d05120c9458981b9096e28ec26392db28be2d6a0dcc28d037105d605c80a900d608b414685411f5e171c063913d0b32166c0f68bdb063e40d4144871b0daa03c407d80ff1c6e17ec0ba844119ce2ac48fe41758036362477a8a5f06c605d20f6c06b017202a4116801b0ad207b4154c31f0442284a0f6c28d19a2171c2a085ab060e006c14483251e4612dc0dccaa71f1505d653d8a831821053e0e981d9138102e607f80f104420a24035828d0152006c2e386d701720c7c0a784410552375c095414f80360ddc7ff80d19bae280a05cc06b051a171c05c8cd1018e03fc078822101f60a241a680a90b5608b4183801b01be0c9426980d108824fc48998661029e0f9431980512122067470d83ec829f110414680c70b56150489e84d3069a006c14689a306ee389c7219001225621940a740d1a416013c14685c700360c9422680c70d96231c183837701a210ac2fd8e4303d903460ba8d8d1c2603420bac37709a623f49a18c7b03662a920a7d41b27e6175457740a980d616ac116828d03be112422280a90b8e031c39a843905124fc4078817527de053a0bac28d0b8e10e406381df0b56134c0a7c56910b902a6035828d0b8e231c36b93ae80d708b4183822101e20a2407d80ff02ea0f0c03580a9029e0c7c19c844125b6415c80281b925da025c23b4339860e4b6c82b9005051a22fc0dcd0770acd053e26d801b13720c92054c06b02ea03fc07d8289045a1124222814f0e7222ec1ed80030152136a0a7c445089201ac0ba80ff01f603c4110822d0036136c19281b9029e19ac1ec41b9864a053c54d8cb5060901ae0ba80ff01f60a24078822d01be0ce422083e307ca06e496d837f0d661cc435e943f00d622c472d8ec1110e055c0e180510a022fd41d28dd28acf0a343d987f883730ce422081b9069a006c4d1801b051a4f6470485671c1911de00d828d23021b9c2dc888f248244da035c3e308820a349849141125a01ac45886330e3211dc2d08c32867306e400d833906fe46e435e47b3a64e2a9a19cc6fb037305d407f8449088a06e439c88bb07b632d45228901003e00841bf83390d4a06320dcc445089205d407f828901e2088400d83250f66375c1ec8cb5037229120bac0ff01f60a24078822d003605d449a831f1182136c96d9057200a28442b488b29423134c3d08a111b592306224844525b6415c80288c0926b05d407f80fb01e20884116801b064a24d426d89b9829e26e454dc2ed1535053e6eb814f15370cec0e1493580360c942248cd32771230614688bf12691d1600d812a8df7006c9e24175845a03ec86a80ff051203c4110801b02ea0b8418f88c10e8a1bec17681c31c0e4a2409546fb8036037c644819d18de1bec54d805700ea418c3a88de121fe37ac61886750b6e41523a2d0d5155a0bb48a08744955b006c509cdd71215230617080fb21aa03fc07880df088a1ecc5098c89033a31bc02b80750ea21d4c87f87831bd62302509c44508920d3449ac01b051a2c8459989c3167e2cd40e8812c8f670a34154873506fd0aa6176945929820aa49c44175869a08b407d90d501fe0a24078830700360a3406f83250ce21ecc49a817526122a6c50984b70ff22a9c2db908a954f006c1468b1310ca270455a81d327d5284ea1f837e926b0d047608a13110d1ece00d83250ce2435414680df0892111439c893515362c845998ab713862cfc58585b70f652a6e644819d18de284e2a9805700ea418c6da491f983a4dfc575474581be0d047608887123e016c9fa80751e1219d43a248b99172389a508d14b1f9d278600d828d23ca006c1468a109313006c9dc491f86823b0444393f51de122fe68692ec9167037c83b84d91b95222e33086bc908f313c9bf8b028ff32cb48418b5e8f4b2a34556470580360a345ee46e7a302420c5df46b184b6056c772468d9b5e37aa319c441116518b6709868d1c7e008472d4567825a313228bc4750aca18b43374513968e41dc9208b2286e7274c5f841db86da18fa0c0c7010e121b920bac32f1fb904d60638cd121f5022e11d817280fb152c9a7401b81fa006c03e81db037a520203ec0fd00fa006c1c5837701f60e2c52e8cf680fb11040ed801b037a05d4509935307161c5c382838f06463d9414c8377045a022c1fb807d113e0f8445f86510a0e14fc5a2408ba73a0e142838b4480fb0e2c1bb8a13053242fa00dc0fd01f6022c0b98513263a) (ReplayFast.packedGroup 6 0x44f20c7c18f1e951ab62c5860b0d5a1b5c39a86cf05020a2463d46ad98a6182c356858b18f70a3c638c01b1c11314e112860b0b1614dc606913d051224ac14381ad08a613d4627d4f522cd31362cb85ec87bb120423f856507b9304e60987270e522ec2609cc130e5e2ed2623c42b1b55022e11e808a986f19f40b091bc986b2b0c77747178a8236920e0c1c10e2e10ea2c6c53726d216348e38dde93fb2ccc18a89fc8e0b1c145ac4c3385b626fa618d1351d9e38c21afc04326b604ca058c7cb0faa1f3487f875701610d5e1ab8b5906be484c70b435787160d5c6724bc1847a26e497c4a6b94d6435a34ed0ed1bd505fe34e829d02fd257e5af828d12bd2c6610a8bc094a71e84234435f94a60d7c1b58b18982308f40b94bed931649044b64bdd80360a3a32ecff90cb92f1e13b8240977f0a448ef4ba784f650020dbc1b3036e4502501c62f14052e7678c82631e212e2e16293aa96e7166c7d74b5b83e24cb405694be968f2abc5ac4b35a29632fa37fc6ff05de38fa591c25b02c23f0a589c61b0c81045e08b8c84961b2e9c88446698cd211f2560c1ad037605c24bcc97f12f2121c4be4ab3804a005c1278d36956314fca0992b922fa3662556cffd0fc12a9e1f1923e954b2b0c79f4a7f8cc652aa006c00d0f0d29ae00d935a8ac308bc116856094a308b41178219148b057c0984233846601aa514d0d31bad28667da8bed20ea3f22509c42b07ed284675a8a11225a4b92508cb5906362c9a4cac4b9145231c44ca4a0f80561cc42bd85811e3d273e1648dbe8733039ca1881ce813302641cc493d8c8e15ba492c6ff2885220e36886c51212537233fc7290cfd1f3e807841920290a967ed82a48f37227c2a38f888f33143c28392831e551b2e7ec893d1fae106c7ea46ad88920a3a107c20f051d09f6147827d048119ee37181170311192e0f5828f04325322285c027122e0a3a23dc7cf076910e65078450858318246688e0a8313401c37141178d461a842b740d9837611ea011c189071e150401180d9040a02dc30885430a7e14dc28481170b8e115422886b303ba1cd42f580db1ae213d450188c7026a05ac16083d4838b414c7f782c52089045e0978611004603640c4838f0a8208142a1853f0a6e14242e3845508a21cd42f580db022e10e409a8a0312c206ac279850b0d7a12049dc41358ad20f5208bc6110046036411081890a82081422894d50486171c22a8735060e16ac1a688c709ea07145008b3714fe0494134879b0f321dd43af87c3113229a48b0896881b3008c308828f01b2008c3088451026a036401180b7022e14fc29b8693137a47b46044117822e18442e3873501b617ac09a838f01b2008c2a185370a0a08347e092bd048236e475493171cde273c2669305259504d61c7811701b214fc29b8693004618440ee85c708a21cd46b885eb01b613d432586ad0269192e0ee8d39024e352208bc61101b2008c22a40d9804618441478117242e14fc29b8693004618448b3843d016e150406c864b07ee02242d5853f0a8214dc349873523920a041a684f503560fdc03888830d96150429b83f700e2141c206853f0d260a041a685430a1216ac90e92f112c2440466989bd07aa41c47e28c291772260433d8c8a910711fc8808883054205f425f915f130d192e08b843d0a0e036420692170e6a14fc29b8693004618448b391c9016e15042a183eb048208344de907123da30a206cc117242e1cd429f85370d26008c308916709ea06bc0d48281087a150c283850528d240bc731801f0c960fac1f0824108ea0362325c117242e1cd429f85370d26008c308916709ea06a40d781ab0502150428483f7087a485c8178e63004a1d2ca3486cb243a334c325870f235d045e29f85370d26008c30885410a8614240c4838f273e459c22982810d961b5c49283f7139e023c041808903c2045a4e7cfe908ae088ca6a492588a60e3c4e783d1079e284412048139e963e441688f028f4b07248ac47059612430a23cce2b0cfa19e481c41898046184414741178d96143428481891a5e12cc217842d1432045c23c913285eb006c4328bc7283a1c12011c0fd0a6e14fc011801b068601aa011c0230c22171c36488c7003615042a1853f0a6e1434284850701fa03ec07880ff051204bc12081ff00c21a4c557804f16b2430c5848da709a6516417a821314a10d0e1c694c3064902ee3d28c348047006c07d8a1301fa14fc035801b025e03ec50980ff01e2150c29f85370a12141c349828900460ddc71b8255155e314ca6f40238a8614dc07e824101f603fc1448541003604bc0278a1301e2184428685090a0a29146c685c70d4e02ec66a834309a6204c3d08023143224921a1c3431c4e29aa05dc44123c22c5ca7f80bb1fea19b48994a458a8614dc07e8241051214fc349801b0a8214142fd8a4508920fdca7f812b291e01b2522c53f0a6e1a4c00d86110b8e0f7c9e24a3b8d264f12509c53f0a6e0e34a6189bd064a33c2508c20d29d5283ea15828e94074fbc26949b9847626e24f6d14d25964a9a35dc3a10d75273e1f58454938318249c7473b89ea1cec22846ad841a4af435691da937308940984935a9b6334a2d9c5d30b6524062cd931e91830aac1568025259922fe94e82ff0c56147a45dd2ab173922ce76c8eed04be3b5242ed44b276d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x282c0928b428d1b0184a4945af8dbe0dfa2b0c0610a6e1a1c340857b152a00749a64559a65244c406b41e58ab2016c01d81e50a5a0e6c69f8f291b4626fc3e585af04be1d0487f877f10a20f2c745907f26fe0c3414a813d0f3e1fd229ec0612891120e07d8ede88ef008c2fb40f381e602da1c7cac31dbd0e36030806a867b0cf49ed438b80964e0a1c0cf091f2e098c7b043578eca3e5a1a1c06119110ad616482b505963e7217ac315024a49e444c429f9dfe297c476829e84df246c2bb41c1897e1fca0dec60520b506be2aa869c80eb0abc8a6802104de3192030c06103fe0bd40d781bd048201d40e0928a837b07040268074835f0d5c0d781c1077601d20d7c0750096010417a81bd035e05bc1a143578382521c03a42f580ea07046ce400d85b60032130c471119507066d4807507de0fc403081ff0382080e0af82408383098403a911b045a33dc1ab83070c2201d42d582030e260f8c0de848307162dcc23b94f503823bcc22489a314c60bd48788ec284c301d40af826106af01d41f883ef00c207fc12082030685098603a838b071e15149eb87908407006c97c807507e253940d781bd02de4d4c116832307de0e2c30891ef06ee1c341c5926306ad071e0e389431261080603f8085005902e62aa90dc80eb36a405c826100ea0e3403080551ad608041c08203053234646928ceb1a0a1844986438d84c20e3429e8ca501fa11da29ec261163e01d411c8ca9192a0974650438d871a037c23b8260871b01d405c8307071a0804a5c8101937a006c4aa407584c208bc662810101720984116856125f2037c58f839b00c2079401a80550a7a37fc6e18db1048e01d46b58cf10ea2376414c8d3b0e7d14f608080b904c22c7c2b092f90036018429e8d6b1a320a64030838b071a38446e78d5b1bca0564171832913ad09864dc8a27045e08b42b092f901be04040308d6b04c2332c4d3803500aa1a32130c52700c20e2c1c78557191a32a498582611941289e1c08203053233dc1318d1e937302e47088e7f1372098c6c749b98172158497c80fb1a31269e0308e011bd108061008299040502e6118823b01720404030838d1aea08f464a89a729ca311c3a88b7b0e8243fc1f48d7f20fe13a41718e4a934f02e411d8d75071a162c4dc89da817302e44d3806107160e340f982011a4a33dc6b58ceb058a08ec5838cf09373006c5e040b9934e08c466d8bc101be08c411d823d134e02e403082011a4a33c468f8c8d05a24f9205cc9a7046226e411d81010a6e231c2fb82011a4a33c46898d0705a202e24d3c2990462080a465d33725d521c636286d10ac5216616d82c51dba1954797483191b21a5240ac81504c609747d848159f5209847cd47919586136a2a4c5491c39172e59285ca8ed701544978675223e33fa3b2c2611e591ad698d83a48ce733b43ea876d1ce9196e21591648c87128422b421b84363c4a2fbc59b225d0cfe02b833e8b631f4c2db8d348aaf015401a8f7b0b6e374a2a4c79104c6269a257c5b70bed06fe63081be848b527412244698a3e243c54a86e887ff18ac6a041b9837236921e4cc672212005c00c8d10873b14bc3fd885307fd06e60ba88311eea06e477591ef1f2a0e7429781f303c605d42d585b104c63b042348f5d0e9646cc78b8423065e156402d8f3b0c3a0f220dcc17510623dd495f8ea300ae2ab40dc44699a463b020dcc52f02ea20c47ba92bf1d46015c0ad85ab03720f1c23784711f0e11a479d82c302064bfa0dcc1f308461d2c76041758b56362420c81b903e605d45618f6b04c63b047ae85491dd64afc75180330a5e07cc2578f4d059e4f843c387550aae0eec1dc80170a0e2f1c12b455787c610047ba44af83de34642ab8f95220e1b7c8ca8017141a532c25745578a923bac95f8ea305b6056c0064549a57e3a8c68c9417009647bc1c283e31f2a141c7ba91e91be6015c71d8f4d025e05a4465400d806e13fc00692fe87ff16e49e741759b12106c20c90c70b5606e40f98f8d01f63fdc0ba41b98372362420c8ac31ed506e60dc815f257e3aea0dccda5053236240dc815f1f4d06e66d28da70a9206e4553902c84df41f489882ae837336946de8da70a9240e42848521102a40c40dc861d1b5a400a0dcc071037240e4513830700ae0f0c0188591073e36ac3398dad0cb6400c0f4810310e221a43b2876b0e821dfc39f88590ab2155c1ff8643078e1ad41374dada47e04742348ce7055d36ae529865b2006190408191e6944f05cc3498479144d2056018810500e206e423888150ea232da6d3d0d91b4b057c7824d8995863dfa6c2c60508a92446387891099ab4d4c8a241b7836a06da5d3c5a1174d311e01a8dc4971f162c66a491da60e2472178c2f12431215e39a88568dff1c3c37f4b6187d6311a4dcc23d1371036638780d890bb0eac42e42838a4e2e3a0e7c1cf09da2d82032c065050535661468c529933076427689a3003648c2357c6af193123b60f988ec8b77148c2dd48d38a72234a69cc5972125060e1c5818299cb151492549118e26244266ac32321bd32d60158f1e967700ac59d49598a72539a48ec91d2329170e1468c53224a47742e148578d4a25620c9c0c502fa0fec0c9876f0fe2204421386f710ad322665f825698f70c8c3494937809643e20e3c1c70392072c49b4c538046) (ReplayFast.packedGroup 6 0x138426e91ab02b64dea320cae919fa335c01c946b1a1d0e7620187e31f4908fe3ed8cdd15d2138426e823f191e46ac3e8880b00b2124211fcae90076191468d839d1a1e0574690852b047e33cc33c82d121c61f2c3e887d7106e100c3208af71a110e7601d815d1a422ba4a31845d073a1d1c16887d119e646ac3228c8f047e346a3edcae90fb2343c22e87470fa21f6c8d58c8e8fb72ba411b8d1b08ba1ff440489c08fb3044c67a43cd89c613841e6454189c213743ec43c782ba2ba43228e8109c2137469487cb0fa21d044058acd091e333433c823f1c0505765748ac302ba0f1c3088541040a33cc27084dd0046314c2e28ce90cf2166c2478d09100e1f5ca38454189c61374224844118910f1e2a0815d15862ba41f183ef078e17dc3f243c787de0f8c6818541261e138c27087db26320f1c02b8cc68fb71f743ed880b0fce51c44e08adb1ba1270627084dd15f51f9627084dd1cbe38f43ecc6751cfa4c62342c0fd191d0576342920b15862ba4011815d19fa345420b84f91a36182426591ab1a7e323c11b8cdc8997137c26e87cb0fa21f5c40e947115fa132a27cc4e109ba19d4247937904d505765748ac324161a140ae8cfd1a06008c29887d928e213e467447d989c613843f287d70fb21f2c239c473078d057657680230bfe1a140ae920b15862ba466b8c611382389422e87ff0fce51c427c8dc693832bb401185ff15d22b0c0ae868519ae31842e485651a1e11744e087ff0d661f9c65894711fce33a2576c60d0daa171a2ffc5ff181927065748ac30c3611743a387fb0fa2214c8d5906515e91a1623b8ac31a110576905847715860574574464589c2137432244f98c2244f20aec15d19fa342401c852526ae184440e88370b8e1acc5768d15118e33e416c867509f1057627084dd1a12346c29b8609138244f46068599052e33a4342867128e233cc3f4815d1016124a57ecce90d664b4257dc675091d2be689c93188c8b19146944af78c32255a57acd1b047a323a576c4df09ba105c2654ae99586349a56dc61118a52b3627184e11c09100e20c840295734c9c5a485b916c5183e8d6860e8b1b182c2c64a43802a007c69549b383aa48224a9c3230c9d226644c89b312a633fc5664953959a2b6c4a9843d088e2bb45218af892a72bdc25589531a0a1cbc55c836115d92ae656d84ab087e0a3a521c4ab0e36254a44ccadb15f62be4255895311322bdc0ee843d15d22bb406285d315722bf49198a429573174c2558953018a16dc6b88a4315ea1d8437781c091332ae468f8afd1a4a162c44c4d259a3e2bf455c858b1572197c3b2808f18f62e3c19186492226090268fcafb15f212ac4a98d7314852bee2238af70956254c21f8aed018a2b3439784ab12a64ecc5214ab9959a2b6c68f8ab9088e2bda55ccae914864f2457d8ab91599347e255828e95730c5c55c4d1987f217ea689ca23291a2a7a255c2890955344670685b71c11341e68389df06122722683c315061e2c3a255cd0715d22b6c1468af90956006c4d981d1025a11045764d07895634161b18ab89a031c643528a9499ff0c5455c4cf78b6a4622255c2891599052633085eb220a0f3c7f4814909565252678cb9d1de10bae197860684270854109890f05d533ae11c90d499cb009c1478917270109fe13f828e99b733143754ccf856e0b44552488d9ff6223461a8ccb85862a92446c2c51119331684686e290b33d4442c8ef68657454c195817b153932fe75980331a0120c64ae8b57164e50645a6406180c220c2234c06108d12cd60308b348b1b01842c64cab80c2395a586c061161932a60308cbe8f3701843cd423380c208ca441c06111052ac60308ab08cd3018433448bb80c222ea547c061151d181e0308606876301841d84a9b80c22a6a501c061140532960308ffe85d701841754ca180c253a219dc0610675325603094ec99230184a5b4c8d80c23f72644c061216d271e03089c698cf01846ea419980c20662630c06120f505160308144981f01849434bc180c2421252ac06114a92e460309126967f01846724b2580c25342469c06111a52c7e030930492b301844ac4b1b80c24f42583c061295d2ade03094588dfb018437e4aad80c251ca2cfc0610b3d2a9e03093e6952b018469645a380c2168a549c06128b9297e0308a9294970184899490d80c22432513c061243d2456030891493bb018494c40f980c203e24ebc061238927160309266937f01848be406980c201a22e4c0610b9103b603080ec9373018464849a780c2333a309c0610c25000e0308002925b0184496460f80c2183a4aac061181d250e0308b909263018454a44ab80c212aa093c061024d24a603089289213018448448e980c223a2471c06111c5237e03088de91b3018446c462f80c218ba066c0610199235603088d490bf018442f468580c21a12467c061119d0436030810c8e33018438c41c380c2070a470c17d11c101164988045178e296c6a1404581f60112498c06103de193c9e886870ade242413d8d428c6346fc03092fb0c61246e1d78f0e91db0adc1678fba91970b4461a478d92b62cfc5258b1b0f1a2ada44cc3232219214608c91dc8feb005c88747f3807e440a3cfc22519851d961048cc30036235a38dc1d5195501ae030808d00d51c4e4e2830913b91c3638d863c8d3b)) (q (ReplayFast.packedGroup 6 0xd0426791211f090dce3158651086e4b7431582af003207f4012832f0dbe27b48a68db30da61b74283854506e613e405b437386da4f2c19291c9281211fc8f98372886f1b7c3698437281247249dc44f9a75e1bea21bc66d079a334c89890d30dbe18ac08e846b0bf610dc36386d313ae007c9cd427f8e1e181413f920e89ef176c28544e381da02da270c0ff01e22ada26fd0a521363b2c3858fc689bb26944cd8317132d132e120828b21c912a600c91068927162c93e449184f2094a247c6050e3111f614680270bb511ee88380191d0911ce22e93ca88bf000c72d445d9a0e44aa105c26d0416245a20bc27b266500f601e893e880700f42f843f5807a2e521eec03d10650f6e01e874c879b1b4c3638718878f1b1438c43c58e6219ea058c0550aaa02c202fc05f25490e764568aa9176e25a4954924710460684942435f982a25f45428bb10e460a5e9d981a1075109ae602941f181508fe1ee83da846f280c2b4422b8a72242428f42298a72157c711421f8bfe334437e88cf288d00f6561803c843b185c38c415da39a04ba0aac47d1cd211fa082cc870a32158414b40478c221b74a45403d807a011c66b810523de33f2082c105008e04bc66b410589c6138426e8153020a340c239849109ee0f144034105820a34540a9804719ae138426e8491101e202c3ab87d121c633740aa8d1b04d6218c20e8417191e34846848cab243505560aa821f045a323c6718c4719e505560aa823700763372082c1051a06006c01384df09c2087468d852702ba201c40587d70ff61f441148d0f0766001422f4229808e335c01e92730c524b6423a89570946342420194711a4233a429f86db138e1834968421d82a6138426e821d101e124210ec1051a06054c3c4822b191e00d43c4875707d200f403b805100aa3164671891d043e08a467c8cdd043a33ca115c1051a06011c66b803d02d6497411b8cf3123a337467c821d85920922082c153020a323c0ae88070e820f3498c8ce30456346a0aec15309c213742484105806a20bc56640f58a4e0eca023c1051a2a138c27084dd01ea33f401c80471a36149c1d9835f0fa2340c405849102b6323c1f58bf117fa105c2158d08808f05741fa83e9008d057611e812109c21374647815b180a30048138a0082ab00f429c8155046e342466e8417073a34fc69086090995041601e80f519fa00e40828c8f043a340c11f8d210db605741af8d1a82bb14fc30483f5257205721afcaf91b2108fe296839d1a1208fc1fa83b315f2346a11fc4e309be13745fe8c03180a1284254844328d2343210eccfd24ba138c26e821d1a420e746848b610856159462482338b5a13c438c421d807a1b6c9cf415d8c12184c2e08599119d041607a8cfd09c213740ad849110161f44871886319ba08c468d40f5807a521c98883e3008f323c0828d02807b2ba401e804701ea335c0af835b257e337468d8c8f28da1e1c40689c081eb00f402380f5191e0fc4a0b40f5808e00f498e8d1b15d20574690852b282e0f8c33a8d031b8244745664047853200f4885804715d24afc1dd815f07c6087407a8cc70a8232ca10ecd5d0a82352a07ac10502b6391c6c080f528ee51b2082c4e109ba056c6af8acc81eb138426e8675092502561f19416807b00f404a821d006a03d4082421d99fa03d611980b6807b08cc04a815d15d203d467e8e351c5232b410e803d1c3d087620d92ac81eb0874119809501ea330411f835f1aad08fe0ae80951cf208cc01c839d007a396207ac15d15d208fc01c80f5199a117474083c71c9a055411b8e651b2a105c619445d95d200e4322423f843a08cc0ae823f06be358a11fcae90a62107422e881d0fa20eb210ecae9012a05746908d15191e1074a328105103200ec3a087d719ba100c684821d19c60f3468184f902aa346a119c23301f61a12119c095046608fa07ac53101e908ce01a823288bb1074a32423f81f633f2119c0fb020b2ba4298815d1a42345407ac41d08f6519204ac4dd047e02540828d470466006c07a8cad02b6288c00d84e3088a285a119c0b7047d04160828d8b047d041611f8095020a351c0218ae91c4a11743ff87e719be371ca388e1f014703ec051410595d20254712845d0ff6214c402876d0c36057471a852b020a08cc58992df10d219e47179467195908ce04a823f15d20b6c1698d7b1be208cc05b40958c8208fc574809500361f6c247804327c6474465c8e55006a51aa247c01b0fb62ba4321848f19721d1c6a74643806a00e4649448f95d2138426e8d290fa2202c24786790c861d1c1c68d3c812b190411f865b0fb6025465c80a30c87324c57480390c8a331c27084dd19da51ac3e587d1197a1d0440584a1091e45dc33c842b194e32cc1e6822919390256574803523561d1c3e5946b0e822b3432187dd1a9e02546a947dd814651f23edcae902ba1f6c01a8747073a51ac73847db95d205743ee8ccc8cb72ba4320815d02a61f6c666865b0fbb10641ce84f90076331c1188c968cb72ba4298815308e619043ed8cb3047e138c26e8cb9014610ac32d850f208240ac62447db89c213749bd91aa8c8738f40518d4a88e7138c27084dd0922201c40587410fa211ca320c0f3047f05745748d2119fa08fc66b8039073a34243228d1b0c82190c6748747191e08dc12f8cdc8e8f) (ReplayFast.packedGroup 6 0x17dc66880c70b8a1cd449881350dba1b848e684f5051e06a40d6902f0c96339495e86930cde083c1f18154841f1a4c4de8859050904d690b87350892008c30885c51262031c2fb94f118a6009c2b081350b823f7c27a820f035a13ea107d1cd0e6a13d40d491b5087a090446b820f0bae47bc1fb8e5b0bb641c41a88f408bb70a7c6e445d782da1cd427a81a9236a175a0aaca8f02a9175e523838f185a341c7a045c1889215842ad94f50d2504d62248023242e18442fb85ff18a608140138cd1121e1cd42e28d390c0e08b40638ce5036a06b481784f51b0e4e7409a4571811e46722b0c60b0a6e1584224913d271e15c427a81ad0b430a3c11288da8ae31124305858b0ab5158630587350b8d156606b84750ab1156e62785c68aa34d6c8948d368a9f241478c40578a9e0fbc1f883e321623b3402b815f202d015e2a6815b213a015c0f9892f197e1d4444687410496294c853454fa47e3d422a6cac31db90be63678718828f006c01385050a1e2c62098c2f909a503b6197877d277a14541588e070032051c0769128816702cc12540e186fe508c05b8f5d026201c41458239044608bc7a08f111df219f4461852910821e242eb838f0a9e15442a6872315ae03844b9455196823064184820916f9153e7ae8f410cfa2ed459082090d260adc7fc8f308a9b1c8c2a68945147e038606180e08a9b132493c8d54826302dc1bf94231d2e3d742f781311ec237747a9804d1df200dca0b838e826302dc1bf94231d2e3d742f781311eaa154c2a685750ae219c4291854f1ebd153602b8839107e1d043aa824b25fa3d64237854c8a9f32c49574131816e0dfca11828b0c9e3a5c2f78671041215d4994883f1e221d5402a892f071e49bca4b81308a9b24bc1c79273126e3d846ee8f528a831a0c1e686470c92245a285c03500763a3a0c7c18f151513fe39794ce89fb0c645e544fb8a864934325449587e2526a230c6c50da21c62214d3d9132a4902201cac5135226b21ffc23907190fb68ba88f284c31854285421ba6a2469a0d1d48914a648ba029c3ed26fd01460d48460801b1494006400185b60b4c3b580011dee0884778400b8aa60982000c15b02be1dac03882d905a619d4292856b07ee0f0c10d91ab0f961f543e887cd0fae1d5c405883b092e12542378501116a3774497800123621acc39081cd098e4aa42f788670016014402984fb0a9a15442a784291042068c0be8b170812100c2e38f808437086c7a140378cea00dc16d84ff24b21e1427e883725bd0cde1e68337137d07be380870f12624e3a082c105088a0ffa082c1ef051a2e9c08280fb0ab608c41448c4d09b507be07d828d0462178c2168431271e08ec0f741058476041407d8231065a10b421881ee820b1c04387823d051a04149b4838d0d2107be6ce823d088a178c00d81ef0ac215bc9b285410c52274ca4a925e8ac34ed49be8b7b1f8515069b2892109b107be0f788812796058444a43ff851203ec14682310ab617b42d08c4d09b60cb407f828d0476156c2f685a1274a4e8c1bb942f26ca1b7c26b83ff1c4d14aea4a862922ad142e522824089f31ca44d944f7a4722272271d3030d2513867528e8f04c63a5a02ec05d087512a657088af12f9124e3e7900a81bb10bc06e4481859e232a17dc2fb038511fe0ee8d16886f0cb46bc84d086e718fc2c480a1256106f6498938f1559061e2f380dc823304941b2838e815f03ec05740d38dda40fa057c0af0c5634c400d80af0512034c19282ed250603fc1a140d3845a01d426d40af80ea18ac3418731063e0abc08c802518cd01d623f81bd0c56381c0c384a900ea49f444f8373086e2b0c36f86d306ee4e1c1538481051e235c0448fc10f4e535469b80d328721c3c54a80ae8903061c03a837308fe06f422382231c62023c095447f847206f636e862b1c0e061c254807524fa227c1b98437158619442a383f7037a0c1c1779387079a1814218831d025e221c459815b1ec630b4239ca250e36285a0dec62b00ea49f4254818707ee0dcc328854703e21b7c36986dd0f32090410682f7037a0f3221bc08d07ee03fc07884410006383c0e1437383e21b7c36986dd00ea1e6425481870c56381c3638db309c618ac157802525ba0cbc4f686510a8e49f41b983f723e6274c1b68bb91516308c9e588e1064a472461243738c560abc01289ed229a36cc7fc837319420fac23f43738e1e279424089d304720dca03ac1870c56124c32484a9030e1b4c31581f109c213dc31586d3030e12a42708437055e00640fe86c70dba192496e832f00ea00948a68db31bde1b7c05b81f1079a26fc49184f908e60a3a27cc43f0d5d11ce0478223050e06b427a847280eb0abc010914d1b6637bc0f883f7125a147c03a8b170b5110de3248437030d1386703808d07ee0ddc27080ff01e21104157845f194a1a52254c1870c56151421b84a9055d10de31583b18ca2198c18f849309750dce0b682a0830f1b7c363837307621b4c472862b0c9207c42ed8917030e44c43b284f9051d061e08e90d314a6061c23543b187620dcc36f862b0da645346d98def086e13e69d78c44886f1b7431592dd07620abc00c8ff903fa0cbc05b8ea9110e28040ad88b287630dcc36f86c70dba18ac157801925ba07f43698021229a36cc6f783b1065e27b400d91c9016e))) (q (q (ReplayFast.packedGroup 6 0x91e28285110cbe12ea0fec57b11a507c642e81f121aa0fcc0fe8ceb10ba07c427190d483fb21740f883f121a907e666d837e83e3512c77d41af8d3a0e3a083cac31d29040e38c91a712b21a4204dc5e10bbe46ea01ec61108a204d4229400f801a2b6c31f400d807a1844006826f0b8d003601e8f1d001a3d0c0838f510a6218447a580230bee3d1c838809b0b2a003c08187cb0fa220dc3eb8407080a06bc24d8499084607c492d81111e923bdc31a936f04ba3d0432a82b10f4219b47188333138e515436b92171bf21cf20d7cf2f035e4d9c45441af9e863d4429892e323da08c41424103875a3d0a007c59501363d2c7a88f4319de153428d87cb0faa1f443eb8837080e126c24c8f4912c23cbc08182c7001e139a083c00d1e861844a7a853f0bee41c40838ef7045e3a546db91f90432246a083c53f0bee3d1c2ca809b0c2253d400690711e963d0c12e853500763d041da87cb0fae101c24d84991e924b642a681070b1a3cba083c03b0a6a0ed43ea8789058607e2006c6110b8e041c77b825d1e821b740838ef70e2e206c7a68e951ea203c400693c10a99041e078804c807b4f2c01e815f1e8500f69e5803d045e3a5201ec6091e9e14b41cd8f1d0b26079c9e58035035e3b746db8f5104323c3c2aa80550aae16c430686071ac23cbc123861d05ca1dfc3a48751020e00f403b41af8c1200d47a7852d07363c740f393cb20a218047a881fd043200647878055035e3cbc081860d1ac2091c39f87cb0c15183601a852d0f1e43fc3e9860b90720ed42db8e828b6314b46f58e150b621e3a0d7c07523364efc33882e1035d18063048f1d1e9e4f2c67687cb0c163cbc30082191e1d182e16386728c134f2c1188f4c8c0f4f2c64082e1043237ac7874601a1fe15546f586bb05c245347a445f182f64a822edc74b0b4e29522dfc38f1df20b3c7a045bda1861a4c5a345618ac246aa031cf5d1f26098c782405d80c601722c6c62b00ea194a006c15b001915863ea8757188d146643891ea8a1b146428685c485f31b0c17c40f5912e454487140879b9a4a3407a40818102021c710443998f21c0a153c2a7010a1b6c34989bd04dd0a9e2cb82250ac10216370802b0d9202142df85bd0c1d021604285970dc21b6c153828112ca09ba153c6d50d921b6c9b288e4810b1b8401586db028e176c042879f14fd021604285f10b2e44f414788d729aa1142042c5f10b1a1b842cb802b0a1216fc2a188d7051e483c8ed82410e1e465c042807f0bf200b415384388bf3009455982b08be3051c2cb86e100561b6c2eb82810bb718044db45d78b1629fa2cbc6c90bae1b5436d859704de4d94472801b13b5165e2eb826f0daa176c28785070b2e006c9dc8c3116f5176e01188ee8baf0a340aa4335825e52a42a6426f84de1b8436d86930bae0cd405b91ed1e822a1c1b48bb4866b006c2eb86db04de184451d844503da0cd22ebc61102a917265a788dd16bd09be305826e8b5704bc616854c84df05541374587993222b4539426f8daa1b2446c853726961b8401585ab0a6e09bc05b8f4114ba161c9c7913d24aa06d42d045ab8db61a4a137c6db0d921b84015828d018e09bc39888e5003616ac2558b79140251bc60342b5871e153415a8b088b87171c3318a5f14fd1706a6283f685970b341658c34830f009c48b81868ac32b6c308815518be11422adc61101e2482a119c43d0465134e62e817d075112b60ea80c5193e488a241c82b0156103ca039049038510ce28787688853394c201c12f071d0e2e39487231905015e16d848100ad08fe219823e86271c641998928846f08dc557429f85aa0b5c61a427d815a12b422b40ff811a11042e380ff07d20a7c144827c853f44342ad92271cb509f607885c701f6008c2e2859b0bfe334400d8155026a09f4095801b20e2067c6ac8c3107161b5c14f419f88060c4c0cf8fb905450e2e10c8e3084fb04d463840ff82aa03c404683f701fe0d342c5856b004617142cd85c7026a1ab400d80fb051241c409593d91c1a268c66985f90805063e838818e81ff03fc04680f107ee008c2e2859b0b8e356407881550d5a03ec14f40ff811a03c411883f681e3057c629813501e203fc63c845281ff03c47d78599018e4fa440d8023071a26fc32840f187de206c9f48b73026a03c413e8fd081e30fbc40d949b018e171c62993e902aa04d400d80ff01e20e2c36e8a4b1bf2134c9ce834d06ee23f40c58429111a2d6476190ac885328c44de82270cda10a21c5c3ef103603c407f801b2236526c7d7859918a60f8c9f48023026a3a441c585c30ac247bc52384831eba3d0459c8ef88ac3006c09a8df91fa50e2e06385c717b61e84269838b190a242c52f8aae89a70bdc26941bd91b224b41fb415582aa0234a7a838d02aa006c0978155118e53d40de8df9026a031c668801b0ac208c47d0456195da356409a84d10d36008c2ff85c9011a11041fb855b1bf2006c09a927f002a006431982b10cda26f450c8f9e8ab709041448558837b37e46ac813509a21a6c1f7939d02be2abc3824155826a53d42ad802315da06f43308df90b8a166c2ff8aed040a3f4458681b5216904d622381350892158414782230b8205522b0c2390269083e9178475229d05562238023242e536439a8afe826b11242b080230c22314c90b94f10bfe) (ReplayFast.packedGroup 6 0x112460342e7825e4b042a6413982f60c540e5836502720a4c17383950dde1bc41c1814c873b28945ea831516ad00a630a856b17aa00a44b68bad095617542248bd3015a119c53740298c2a00a4056861517aa2f4c2b58a6f098a16dc4d54029975a02b45ea843d178a174c062839d14de072407387590fe2109c01483f917a252d46b8439d818a2f542e98bd901521c7c3b08a6e81a3184406842f999123352109c91305f108162fd837681a30e74102845507fe14fc04682050512006c28685c714be303436780af0d060c9410980d08a3715546d142058046081428d85c70e6a1b6c9d7451b87fe081628d8205227a31e4228451ba4160e760788204861f478c2084207948e1a9c80241cd8e62283ca2d4149825e3d8c2a6413b8e620c8c4818dfd10fe514c314864903fa179ca018ca31eca05ca091c15f202902b65f888f7015a0c3c6138a8b073a309428d8c2b0246006c0468a0b247a187425b8e430b161cc492f86a50cc2514c3748719063e0ddc4f694ad0b4a17ea091c30f184e2a2c1ce8c25130205245dc8c29184a073439588f511f235a41b493b3191612343e281a1017e030487b813b0eea06440918b4282932a2c28d8c2b039a1cac5f8873117724fe46b493b32832366c3e281a1183622643ba8191029204845638206873b2fc4224830f27f22ee46138bf11302506421e8c1a861f0a344c080ad151607245dc93f907221f143af8d7d0c7902b65dc80ad1302006c1ce40ad860e2fc40568c2715164fe42c08a0b061e0c6c5bf8c290cc616143da925e8b0307545f88447184a1cbc8fd93b30f8a05b40d0877502420642056c0ad15150e765058315168502b639681d5060e2fc46458d6927660da43e281a10eea0644090815902da282a052c0a5015a10ea1afd42304d60d7c1ce886514d108fe7b288e30266044c11f435786ae3d8210fd317233a277210ec4551b0a08720f7c6150a72087c0f786150b163664367853c8137026c4aa44c7898e160214dc1cb097a0a6a24fc17d25a634cc3b786ef1022127a31ec28b11310aae39681d51ad20da43e287750ebe039c64581a100e20644090817281370aac04d8c8c8a5f05a40f04205811a081223acd6f1e11061695f822f207643347cb8299186a432411c90b281ff14bc86840f99d5e4302046c0ff011a0e346ac8641015e1b7436183450db618f4046828d088203c46688a5f12020fdc458818526be03e41f0847523090616046828d01e218f41fb86410dba1b6c4808a5f018e33440158643124e46140c284751d09190e32086dd0db611246ac822d22f503e699880f88c830a34558463d847603fa319c55f1c1518b660b831b1765067e00d828d033e372230ecded185106e60dc8f928c37262c3b189488c1f1a4c5ac4595899248322c9c88d0b260b442ca460b9daa0b4c784447fa33a452423f4609a0c63eca2eec5dd1d41181e55f83248bfb009474445f18036009c52143c792220f1a166cf031f1e097c79342bb859a0aec79842c7858e0c0a2b3c54529ad085e4748567042d175e1918df886b32454373414d86b217c207fc28d01fd03be18f85d681bb03bc06e406f829a01ba030c65f00c1028600b80a087171cb41c54491814a12420f7c5fd03dd180e2a2923a836f06a40db46018c062e9a19dc1b50675026e146809a828f0c740a345e18b46147a2efd4bb0c5907ae0f5879a8b830d3458a4193897e064a2d6c539110506263988188867706a419d43139c7e0bdc189459585760b4c7ce4593986a2a9415c888c8b1b22a466788771e11160692392a9034221ec4114081810246722abc27b04b21a8c38c4535820a114228dc375039a131c2da8cf70dee448a0d7c1af1515139e545812f09cd0f9e1b7922c835f04bc0d7409582b61532020c25d008202547044041812a010412e83e702da308449b93a087cf4afca794095888e2fc2020c041012a09741f1945508864df204ac223012a05ca020c26100820f9a25dc2431c4d09761ad84bb0a361e8c1f8869323de05cc12e8a8a8a370d6c25d869323de0fc40b983e30b82497a285c88727960564459425d84ba139e34e854c89773674a438692814300940508d368937030c6be9223086b1d643799204880f10ac1968bf50b5a13cc278800313ad101697a8a39062e27521e4c54d05aa423a1d6c2cf05920e3a043c527010d0e6e5bc8bad06122cda186c1ff11f50b9673092f513a20c5c51a42c7a3b6199c62a42b185622dc4596830d17d10ac65558a90850b0e5c900898e84bb18f4386871281ab269418a8a7680774e1460740098e72160446788c4800b00bc01d8091220e00ec0028f0900663a9a002c1f100760244004803301aa3c0430d90f50066001400580951df9035600490f5006607c4211803b050a0974048802f0ce2044c709941707c610fc07880d51dfa3c1c1e48d931e061d0435b880081ab10fc22080d4801300ec0f882850ce2024404a8e8f0a663a8c21180091d350a1698e809084df05940b481c284bb00ec04881f1087a505a048c50b19363bea01dc03b087a110c07e81f1005e3d9404880db051d00ee01d812f03e100ee11c81f104ba044c087802101fa009c01788df086a10bca20931104de469c25a90b51c8600ea137c02703f900ee7b4803b1e0509760f8802f0265017e0b1805e8123024446f810f0265)) (q (ReplayFast.packedGroup 6 0x7f405a80fb05d2521c27880d1060e077c00d831f0d06033414a83e503a2006c14689eb13fe281c1b1941a852b006c14682950b6e281a14ac01b03a304bc35840cd80362a542cf84112296033205ac30700360a345058bf311ce23ac56b8bef17522fe40e880b509161754065884f0f821f145fd88890a461eac3dd831f084e48d45bb8b330b22154c94b829524890ba60ef942f07be193c1c641fd83fa112407e838d088a006c19293cd015e193a0fec0fd071a0a240ef8449088a0a3439c8683285e11dc38c93a30b460ba40fe868c88ef0e34146873903be50bc341823b28fe11dc251943b0d1911de1c68a0d1ccd10ce0ef801b051a301c21984aa88cf05d47c9443394022ff45d681d1016a16cc3e28c0b0f7635c46c18c028853153c77843fb8892521a1acc3fb093d0d0e3548d2e85eb012c88142a3862e2872115c63f0cfa018a114cb2b12be224455d421b89fa1c52109ca73024a2caa0f7d09f08ee41c20c3c1872549066647f901483230b3c15b8fbc830f059c01f816b0036009c655842f1219058e32780f78eca3fe400d8167007e05ac09988e3004a043c0b194bd285e03dc26686470c92470436d86c519b2061c0308a89092216a20b1c19101ef00fc09980251eca1d947fc8db70036059c0b1829902d6009c07b4191807e04cc089810f004a059c47187651ff2006c14c80270c8e19248e08187148e064436d821328f2390ca4c419182ce0a646db87651ff200fc4718133021e136c8e0849081ef296c07b84db0686096410d8b3a81ef296c07b948a82ab055422a40d584f60662022ca4909ba0c6406a40298a72011430a8029045600ac11481038ca24a0c3148668805300a40f982a303de08ac0158539008a08940c8823b025610f4a5e86510a7a4a0c315860105ea1622039c2a303220114224812b047601141128e310546112407d8289005207cc0f7822b033e18fa014c10306b20a8c1f781ef047a011430a8229044a08ec2b581070a9a056c018823120163fb480a900d0a5a0ecc039813b00521f2c9aa8cc886b3064411d822b008a14e4151802b044a10ca151c2a3008a18540f785392696157431d822b0452064430993b91142455a151c04503224f12115c0450c2a0d6411d8045044a119c7188191137a0a8c2a084410456185402281910ad610a45059359187e1234466442984760644151854101f60fbc0f7822b008a0d3484f84b724824f62151c54101f608ec29c80450c2a08942338e3107de07bc1158191047a08a431b856b054610a484f81030dbe36848c084de88530a8c3fc9359187610a45c04541832201141158e090456064402293d90c2a08ac02281911c1a08ac0c881cf069a15ac90087c3109216dc2fa446788ce08ae022864f008a14e495a8615122a1b7c36984490afa13d41bb822b004e1aaa233c045032204aa219c9bd07624a0c31582f4808b185402285410b1610ca081c191025d01162a08027163608ec49e823d008a15ec34386810206119c0c894cb271a47e22a0c191025e15022c0c88702c24f2a2a0c4670af608c411e858b03de08ec07d810512b2142a29ac4c31415119e0c8858b140110ce147892b08a1105e07d84da868f03ec7e141db81b654020c8c23104763044535823b1822076c00d83470c2a105c0c8928e882f076c1a3841708661a8c4674417868e18540ed801b004e16b48e68454868f08f411d919d03b6185411286e71986119c38481ef1ff20dfc1a3841709b5119e30a86e70d0e242468e43019c860b320edc5350b16119c00d8027047614e40f792b525060c0453581da8a6b119c11d8535233a043c2b64535803614d436986c711b21504115c02719c20ddc13d8251045515062c58539256a23f2214c659085114d62c5864e8a1b19341aa8627068d119e11d816c885319fc430936087ff02dc2704383902a0e3a17ad40d13790b9e0ea81cb1299091e2e9916b231907f66b891568323009c49e81fd0bc614d204cc19102762f4c396815316aa0c5404c87c50eea2a7c0928365153e262c0ea8246832304ec4c58a9f17a61cb46458a23131604ec17381a117a6075454f8b5506ca48043e2877500e20642173cbd302762a7c39693b2832306440908cba827704ec2338aa1070626340e48b5706de0b9c9cc84b7241a1f145ea858107210b9e5ab813b08ce289417a82e706162e2433187b5180d0bd65508b5706de2894214846702761ce41c1898d0392246418380d117aa0dfc17a8391096e1f140fc875f0a820ffa09dc46715420e0c4c681c918c62f541b4872f0f3a1f143ba813b06464b04123c1910342488a09dc5a5070626346318aa117aa1cbc1b4879d0f8a1d7c41a8c4b0a1a31ac4708c5d0d4a119c398891905ce04ec2c289210c8e19240fe87191246301c2b8824708163f3456345a597aa16045ab458588ce175c603458188ce0c541848a250eca2e22233cbd508ce2a842c084c9015916062338383131a23cc3e28aa106ea4832286caa1070626342638c6288cf119c63544d3898a02b2233cb5708ce318c5508c6917aa0c5c4b880ac88cf2a845ab836f18d21cd45ea8729062e119c8e68a2505ce122c21480d104420c9462b8cdb00ea375a233caa1096e1334269413b8646514c2c5813a87ff35f444c439d8e42130c915438380360e745ea8aa1015a0e0c9e48c628707) (q (ReplayFast.packedGroup 6 0x2ec2077c0cd01be0a344bc40cd96d60a341838443051603c4066896912fe0c5c4ad40cd8c22185422180f9019a294406194db051a17bc17080e70eb245cc07e8273048602dc1a0878b01dd03e606186f30bb203e207ec0c304ea458c37980f997564ecc53e40f192a22b245718a3f15b21ca41b4836081df02dc7ab92931d81037e06f80ef08864f12077cb6b060e24d206fd47b01be0c1c5b5861121b6334c8988935086210aca0b861718c2274c46440df860e1de45b540cd8392075453440af8186031456c406d80da035a054c61101e1015e02b854c811b14cc07f4073864602342c58072811b01cc2b3869280e701cc349926f0a8a0efc0b940738a760ef40b983f309c501ae17694b0809b084c4fa402b805601ac056402b805603e4054808d009a006c18381d30e62336c25b80af248213ac077890714fe01cc08b40af869a081c82b406b80d600ac02680fd00360e3407d406b81f245543e1884901f20a3409d84ab0baa4eea015c0f9009a006c14689a3015a037c0158865098a04ec2558a4d0b6e17548bf402b81be02b400d80a900d604bc07c808d00560134689819f01f60e3c05786830dbe0ddc1e686cb019a4ada06fc0ad00360134054806b134604bc07c812d09d6344c0cf80df0cc60e3c2db83cd0b9a4fca096c0ad01f2006c0968363062a1bd44cf412d815a03e4526812386d21bd2066d40f1c4d01ae091806b051a04ea035c1d300d6110407c804d025a03342db941b1aee0a2457740cd825a074c035844101f2013400d828d0b6e0d8c0a780cc833f0d8c527412d83a601ac22080f90152023400d8865033e1314096834d1fea291a096c1d9025a26742468a9883a703e4026801b14621ae402286f5020b0da402240fb825e344c2a640f9809a2f4c146813b095629bc2ea89cb1771037e026801b051a1eca054c0a9015903362e48b2a81530a340548ab9009a006c0a780cd16622d8c1448abd11362242066c0a9051a2ae4144804d0036053c14680df019a2cac5968ab50986175467b40cd86d6221411440a98152023406680fb0b720dc407c40fb819a02a4046802b020a03ec1a3800d0e9611045db4105851a31ac1b180cd015202342db80f986fe423a066c04d00360a3407c8bd9062a0d8c4f08a33146e490414480cc81f3041418a804d17a604142dc84c301f1041600d89f106e2013400d88851445033e12788ba8153033c14680a9011a0dfc80280fb1ebd033e067889b060e0a342558d770275033e14680ce811b0234068804d003604140e989b91475074e08280fb01a2074c6ac808d009a006c14685c328a6091a082c1d325021cc406885370052023408280fb1ab2013400d857b294e2a9c3308247915600320e9c08d00d5068e9e985f4833f00ac07d90ba8247013463840f983a60a3409d93eb0955033600d81d9112214d44dd40b5a0f236fa039c1050aed01ae02686fa805703f406f835b00e602341f1802b00d60e347be80b5215e3b2c84d90b30a4a0cfc0198122816b01cc046835b005601ac07e838d1efa1a4c0268289016a339c0cf40b5809a006c1468a2b27b226d4617889106c6242a035c06b009a006c1468d1080d700ac039835b00d61a4a015c02b00e60f8c220808d009a02d41a680cd0e62081c52386e91fea068c26840cd816a033400d804d134601cc220828d27b204ac706836919ce16dc4cc884f05122902066c0b5069a00ac1a886a7009a006c7049107002e00ac0af854500e602341ad825d137e01ec1059377082d02d601580fd00e602348f780fb02be03340fe86d300ea1b7c02680f9016a0ddc3419107002e22ec713830083fb0e3c0ad84e0819b006c02689a300e611041468a0b019a07f425b924113ee266c22689ee83fb47bc0fe838f00e60134220801b1346282c066801b051a4b04616812d0dea26720fec04d00e6110400d89a31416033401583e306b603e405a868300f6441c00b8a93040a455c7219241225502d61f1801b064a334c05a40f980561b1c369815f0a8a01cc220835b01fa0a34144949b0b46158c1d8911280570dfc01540cd80360a344fa8a2f025a286a015d1ef00e60f8c046835b01fa00ac80288a301f2278205ac04d0e8900ae015854500e61104146864f14b6283434482890bc101ce03980fd290e0e32039c35b009a006ca438a3a809b112407d80b50512013456b844517de0a345fc8ba900362a2c6b487bd22e64dfc12189fd0019013605a804d2502165c1ef404d816a03ec222804d07ca07f4144801b08920fec4d7844513fe032c066828d13d64c84503804d016a03f403983f928520c3412340738892006c06683fb141227ac18b83e5009a0a2407d844501fa36ec12d807316ba0ba21fdc3e5016a03ec07e8b2301fa111407d804d016a1d2c2c043e5819a013405a828901f6112422280fd051a0d6c12081ff05d20f9431685b7282e3ac21f2c28d231e3d3a174c01b051a27ac4ff8a07135e4c84257407382ee01cc79040cd819a02d4224801b13b60a563d1866300524b22066c04d016a03ec22280cd03fb3f0c0efc74b2795033605a835b07f61a4a026c04d019a112405a801b04621e8c4ed40cd88921114219404d8892013405a80fb088a006c0668b7b03a33f0c3a5800c819b112405a844529b6334c4c440b5889207f400d93b9088a112414480fd071a) (ReplayFast.packedGroup 6 0x43bc1c7416782ce0cea015c02b05cd009e013834287ff00ac1ff415580560552081c02702051106015852e813300ac04c4081804e02020a4c02b029110e6015861a886f009c2f0403b805600ea01ec02b00790026013800880fb009c03e44338056161a213c02b2375107601388c4882f00ac21c440b805615421fdc02b0b410fce0158ce086e700ac1b9427f805609fa1f2c02b09f50f7e0158830878b009c1e240678056019a1e9c02b0f19071e01581c68783009c23443bf804e4e5a1dec0270b950ec601588d6874700ac5f6439980561cea1c6c02b0c950d86015938086bf00ac63c4351804e3caa1a3c027096901960158064850300ac140433f80563f420a2c02702890cee0158986861b009c92940938056024a185c02723590c060158f6285e300ac45642ed804e15ba174c0270af10a8601383d2851f009c491428d805624ca144c0270bcd09d601592d484d7009c489425d804e243a0a5c0270295095e015828e83c300ac0f04247805624e211fc02b12b908a6015895a805b009c016421d804e147a10dc02b1281085e015894e842700ac4b5420f80562612104c02b12910806015896283f300ac4b641f18056259a0f5c02b1305077e015898a83a700ac4a541d1805625ba0e7c02b128d069e0158450833f00ac22940278056009a0ccd005040e1ba20c8c715062a086a0c3c0290d2903362db80ac816f04ac9dc8135005610f415080cd016e07420b3d40502761c6c3dc8a16819b4ee4095802b130e10f406683f10a8a43648f791f908e650120a7d07303220662043c039010d04b65618e96822f001409d40f788c234044e940eb88ea3e5a066c12b088e4ee2057c43f000b294414580eb069a00145d680cd0c220a341bf83770e6602bc60984a910ca12dc0fc807511722a0c53d40af975a0dfc1468005019a0d3407b87c50f76110c057897f12a225144b989750e521214930897b07f2133410240eba8f603aa07bd43d072207544bf40eb8c22136c6c681ed022e03dc30a80610a5200142f7823904423a5c788803301d5045e0f68005019a3d0207bc6150c2201842f7809d1b7608e41108091203238cc7f740eb9f6638540a99340815f075405789b301ce1ca43ae8a870f864f1a002cbad01fa00140f680f724823012002c28d01fa18541968a5128f6001407585ef060e0c8c11c822103da04bca5481cf07223a3476b8ed51dd61f14768875f01860e6207fd207040903f6145828d01fa02dc07f948703da294408b81a7064607743b2865f01f2085c13041178d66185430885ef025e52a40f8838f1dd63bb477086df0b76107477440ff8bde0a3405b86150c2222945288221064607b409794a903e23b5461a838f1dd63b5c23682c511664e1c76d40fd88860a3445340f7a86a12dc2f788f10c2a1844146826b03121a94324821d28a223444918377040a169ca1c40eb8c220a2c14680eb15ca28fc4a88ac903aa185456b80f715b20cb493b875d0f860da46578391095a2b7c18383f910ae1334636864721d103de1458a3f1592110c0918ae081d70a34145895115920754479836b0f8a1d7c56b888524ee2b842218ad881c300ac22a40b380520902052c2631ed9027e68389f116da0c2c593409d813a156c811409d813a521c04e941706b6029204ecef907de018429183e3203636f48108061257e3ae404e838f0062113a04ec3c11b7a4084812802b00c24afc75c922526ba027c04e826f20121f7c059846f23864072052d02500c24afc75c838f0b7a1dac1108fee80ff17ec17893db252901865618f5c80bb056c1c7401d8c2a017400e80cc80bf01d4327405d851a02dc02e807f00c2017c56080f9281202943d7870f0516363421d832c814b45a403f80f90c220a340f692bf06be1ccc528828b0c7e36341bb820f1f8629ea02fc061051a00fc02f8167047e0a640308167051a017c01f80f9004e01fc65482010bfa502203fc61114a24f2a030c0f9278a185407c91fe80bb185400ed2bf003a03f407c828d1b0a0cb49959183025a1a4c468927301fd007602e80fd01f20a3401388d10d26469c00e803f24e601fc69780f7069a29ea00ed32b230603e414687371b0a0cb407e8ac108760144a3d91a700c21a4c46880270039017607e80f9051a361419680272656460c02e80a501c2045c7f4843b04ae03ac21b40e1a8f6184482c89d280bb4cac8c191a70e6e018434988d101fa03e4a3d828d1b0a0cb4308802700ba0144560843b029e00760c3819f08160074070419fa6561a4c31288d108c9061e2588e431f0a133c7b9414fa656460c07c828d1b0a0cb407e812d958210ec08bc4d1094203fe8d3873700c21a4c146802709a235e400e84d880bb009c01f927301fe01744e985a9096a528207fc07f030d03f607c947b04122344123861101f251ec145820911a22fdc6c688ab1f8503e695f844701f20334104839a81f3111c221828d00e208bc14580b70c220a3407c8fc312e62fbc5d48ad727961fdc12184f681f318440ef40f18c1a3582077d28303d5037e0e583a2803728540f6830716d625940ee820d23b6006c0668b3701be2eb418b8bff062e25fca0c8c1681bf036ca6a833b1a2d033606f80ef019a0a2c56e8ae2819b03bc066828b15c103be07780cd1826030c06f80f127662a1c5408487150903c65da8baf090e))))) (q (q (q (ReplayFast.packedGroup 6 0x191c144802301be1cc409484b70dd20d34105847d0276226404c814d01fe08240bcc0c325ad03fe1a6872b096e480c3e287bb02f210e407f820e82f3030c9d9414d8c8e192423e813b013204a425b820b11320a2401181f927fa2f143b991f710860fe41e190e900f22eb2094c6470c9211f409d8129029a05e404c922d074505e60a681290c8e1924105847d02762264144817903f22f140e480c301ce3eac3ac817b02fa1fc45cb8bd123ee133468c4179829a04a43238649041611f409d889905121cb490187c50f7a1dd48b981ad041e4dfc12181cb01ee066c0cb83fd048e05e40f893990dbe46d20d6c14d0252191c324847d0276480c90687c4829b04a4323864908fa04ec144820914de506454b412981ee04a41b18a6e82530dbc07bca4d164e0da407b811996aa2c9c52686f5015903de07b8b53099a4e6408c83df087a2cda08cc9c9025e037c323864928f611f44df80f923f103de593823f149a126407b8443015a43ac1ac8b4c81ef29340be8499164e04ec39690eb0751037e35386a50232293411f8b1d164e04a45aa80f702761cb406f87c50eea43ac1a9817b25a504a608c8b27149a1a9c58e83530d4a2d4c11f84bd1ad9046635390f1029a04d408c87b10f7a1edc3ba86a50d4e1b1c094838f025e4e548ef819523f60e441848b86832b2f4c5e8819514dd04a60a6813502321ec43de87b710521a94094813b013248040fc93fd23e104a608c814d0f6e1dd4352812917a62f4420a8a6e825351ec36386a702321ec43de814d035a04840948a510b7d06b668991fb0535053608c87b10f7a1a9c36386c5273203dc0e3829b02760a4c90041198c92097435186a50d4e1b1c36286990e6204640d69399025e0a6c149838f05fe05341958291030e13d40d58215077d061e99789de81ef192439880f682331a9c363818702320a6e09782e68233061c0978c9909da192412e86a50d4e1b1c34c87070e5e0a4c1c782f905fe0c1c0a6832b072a0a443e2882905420a6c08c8a208543192412e8c4314ae4e4415093cc85f304bc1c782ff0656053417c922913bd0bfe4f4812514c10be6148821505fd061e35286a70d320be4094818685f343bc5cb8bd1029a454c5df8b6c81ef51ec36187090e0e111c22180ad077203da0d6cbd318b62e8c5318a9f2546454c5c3829123be04bc08c8a2282531b149cc81350d4a1a9c34c8307064204a409d80990e564f743e287bd10521ec40d68a4d1bc62d4a0d6c135035a0a4e1a7836514c106b639584ef0e5606b40a68b85097a295a0d6ca611bc62e820a6c14d25462a72094c6a706424b7436293990d8e51ec0948b8716aa2e8c53182931e6104a618386a5025221920c3c7070e62061a06fca4d01be2c7201dc1ad00750bde1b18a7485e3072493b42c18a624f3a15ac2f91721076e2f581da81bb029c06e42af8c2244ea0c2c1851da50a9e0118458852b166c24142818d060cda114c1110cb9083630a83fa8137026c5e041d3861622fa0c7c899246a2f120aec617091d05268d08850826b0bc464c81d3086504561468148818f0bdc4e2408581a20a9a01ecadb0019008e0aa80098046011c3088135044a095c11e82c101a24c549b280090b3a236c0d69149285e0a9c98940238046184412b402395b60e4c308802329aa069a011c2230726034401e8241178e0834068824103fe011c0118611027602148708593025e02a68ce88fc810b1a4c5b58b59164208a458581d527ba1f043d592c3138646742e088fd218500f601e80db0a86184489e80c70719011e02381350151011e02389b90d9e1b6c29f861102aa44f406384f5035a0e32023c9b90db6011c0ae8154808f008c06889b90dba482c36186db0a7e184489e890115860d140c78a47056a3be48648f52804705549cf80d1004604d4117804708fe0a543d180850c6a44c49dc40858e6a0344011822f008e11fc30882a709ea06b41f240478046150c38880230a86184428a85c48047021401182af0c22031a011c453044a008c042861101a244f408a8693234e18ac0238bda822b184489e811101a204540aa8135089e05cc00c9433229a26f41de85150b322f6c56188c705010ef608880d1022a113c0b9802500320ef49dc4453822204540688393089e114c29b824088a704540888393089e18440688453048244f449583f288a718440d3444f81a205548e992e6810b02141c9c13502a902161c9939f02aa034439a844f010a13d2227c15501a238c414a87a303ba4ee21c9c61107610a5606882951c16051c31987a127710a060f780ac82ab18442e383930c2203440708df9089e2b0c0aa820588a22d620aac44f0c220384011839301a237e414085f702aa114410280bb1f22204c7a582d326ce3ba2228cec723d9113e06883930c22055407080230bfe37e40cf85f72a0206d48cf8ac3089e08c47218812889f2d647618f910cf23d2a1c9c61101c202a6308853f227a00a406885c7120253d406386fd15861b741c985c328a602a4888917b171e36dc22e818e889b21bc0d0942c86e708bc1b94449813a4062129c55704a501fe6c6807e80f3198403c82a1036650fc259852a823f047c01644459f663c6a1a1c6110bde221c760860908510cee7468ed71f663baa000c675006e2d640008e8e800753ec00183f683a707540e942e7985a) (ReplayFast.packedGroup 6 0xa6400883f71b7610f47b689d303ba03ec19191950c9e227c6df8d7107c24b6489892f71ff20af479e4011808e0a641c98011047601cc1d281291b760c8c4e9919504c636fa094c16b03ba01242a387d919220c8c32881b5113e1994001411b814a36fa039c3930476119c27681530cea125c4058809107a21542dc887480234c7402383e302ea01cc8f78299070a057c28380111ef23bf433a82f516b20b1479a401182be0774008847523d23252008c15f0cea004449b82f516b23cdc1628f0081f3011c14c816b0726096c8f78ea71d4a0f8c1f78e9b1d46004449b8e9e808f03e40b281dd008e04a48e68d710bb6046c2878507052a110c1af412986fe04a2023d417025203e414c80ad01a2274c2d78047027300140d34047827203e43599417015a0a6406883a513a613c40948047088605342f58256829b03441168dbb0122096c11d82b508ce08842808f3317163c4a09cd417015a03e414c80d1074a03e419186388253505c07c80ad053205940ee81ed01a236fc72085db07b1046e40f8a552922070a07cc00501f202b207fc00b0d2503e60ee80472292069c6a480f90e7203fc08d8d7100161a4c9b2843b08ae24ac1f98692823707740238d4901f21ce407f80732292043401190d711c63244017811b1e4204ec09c8d0d1eee3a9461b8f92823703e439c811b0a2a1424014841c8237077402380f92732135c6a4873901fe069c8e18d7905d903e6a0b81dd008e4524086802308fe46746a481290e6a35c48e690d711c6324400b814d054e046c8ca80f8829b2c1c8c384128253011c23f8128827316dc7a7412996d6508c561837f1e8103e6120851911d209dc26d4047808e237c14c81dd004603e41cc842f282e04264e980ac81f3008c0ee803f008e237c46a816b01f208f41178299282e15b408981a7015a04242178fc31b76119c33e8127234e002c1a384d6824f46544e78b5882131a4c21782a6808f05ac02340ff843e157c2b2869481fb0e4c040943f05d2521207dc1dd1eca17c207bc0c5038103d67828f091daa3a3c3b58ef080fb0014070407b810201ec1bb800b0e6203d4002807c81eb10fc03ec69301a208b412b835f04a201f203dc00b0d2608e403d832d01fa069a03dc08106ee002c35e869301a2476403d8e1311161cc41fb8e5b0bbe00848df80f50516111c85084d081eb197c0cf84f3082e450c22f40df80160f1204cc00b0e621b8c17481888103002c04080d1124a283c35e40818016008c0e6407980ea23f2028c72b0899011e0d481b3036a05c4093919c801703dc005802786c63912005c00b0dbe12dc07f80df0e6201e438c80470cc2197c46789bf11ca191c0138051010216ac84180fa81030dcc0b940518cbe1984013908f00c212dc3388121025e08a48e18f6502a641ac84483a7210e2da472d843f027602642f99083074611345374027813e01cc01391c31eca0e6c2b8808f162e42d2013c051013d002e07f864901be1cc403c8719008e198432f89bf11ca03dc32386e9069a002c04f802700a32b1c1cd4027813e04848e18f65004e01449fe830909c901460288309170e2e143bb8a5680a304d40fc8a6f16da2f3c5e98bd1032a0e1c09e817d0ede1dc45d683db104603148f88bc5087e04ea005c0df00f2011c39886e900ea0d3407f81350c921c64147858f0cc2197c46789bf11ca03dc32386370252014409091c31eca009c0058bd1032a07e453793fd16da2f3c5e9817d05ba1dbc3b890a920de42ac8518dfb027a2e5c1ed88230a462eb4040944d018647c407a925b09960944568400b8c92037c03c89bf0e621c6432f80f711ca198407f80470dd201d409480510c8e470c7b28027069a0a3c2c788cf027242a483790ab2146148c084862101ea3b24005909916d2396c21f9083013103d6117901101ea01cc84a40f58c420e840f490e301ea1f2c84c877f1b2e38b2013c4b1004e00fc8ce413981fe390a028c0f701be1cc403c88e5137e1c6433080ff008e1ba403a812902e61534028822f02720b0c721906e82734044563912080a303dc06f873100f223944df87190cc203fc02386e900ea04a402881730c8e43a425880ad1cba11ec0f74129869a04bc2d580fb188615343e48125030e1f043e287bf143e1eac3ba8797252e4dc416182ff082a288425d826481ff037c03c80470e621c6433089bf11ca192407f81290dd24e6427a8d07035202b456181ef0772441c23d843d002e0dec2079236825303fc06f80790e6226fc47280f70dbe0d8c0948d0715863d02094c73101be03dc03c80ff0dbe0d8c05684cd096e011c4df88e500e62b0c6df83f908ae060c7a0830916ca08045c28a5716ce3f8490a40ff81be1cc403c87190cc226fc47281f914de2db45e781c9070e04f407f9399099a02b45e8817d175a10f42238bc5027603142e98c7481ff027c2d5407981fe2eb4323864908fa04ec07f81f905122f141058a6f025212dc09c87590fe247dc1fc818f0786008c06f8079015a444425f8bd082730bc40fc40ff825212dc07f9399038e192432382890046037c39886e900ea0d34105847d0276226438780f70e5a0e5c3de9173029a0824107824722c64dfc0ff824309ea06a40d5944d060a07c409c8200829b04a425b86490c8e008c06f87310dd20d3423e813b041605e444c40ff8c92)) (q (ReplayFast.packedGroup 6 0x33c470c80c31afa10d44d9401d815e0cb2002c005003a016401b80af051629440a6844728f60f8c04880691b1a01b4130807f00ce029203fc307048605e443284b700fe06fa052c6110bde36ec6df8cf106c611b2049c11b1b7501b62ac806d067a0572034ca5128f600741f180af0516053430885ef09b6221c0ab8ddd01d601a418382610ab24ca406b806d02ba39ec199939280d3294430884db069a1854790803700a607540a685ef27960e4411087c508521d7c6be8e18803b0fac00e405980b20f8c0024059800a0a2c057805900d21564130830714a251ec04883c300a600dc3088447014a090c0498865096e019c93540938f5a2bac0498c1c814b29440a686110bde055c719842880d351ec359828b14a218140a6861110be1a5c12a84db02ae0f3428e80ea80b351ec057828b14a2181430885ef022e0f8c02c815d10be1a5c7928b4480b317bc30a86170c0a294414580af00a6045c1f1844728f600dc308855904c20c1c02c8069063a00045238955016a136a034c07b00ca26cc27c872f174a09145814065818a030c57887ad091a26c202cca5128f602442f781170c2a18447ab80af029a00042708cf11fea3ecc02c86b080a701cc0ef8037015e0a2c5288065104220b48b987c723f60d341b48611039e086ca3d805280cb082401b81d90e5e134c277405b801603f201bc0af006e016c05680af006e084c1458acb01862f241968065179a29b4262942d0e4e2f2c000808080cb02bc14580371596084c06180ad00ca2f2413a839c80cb02bc01b805b888e2eaa01bc28b00b600dc0398ace806f0a2c02d8217015a01943ae88270eb61dc43ac87f1015e1844276832d28f600dc0648425096e0fe420d80fb13a500de52886150c220a2c10b81d7018a0e7456a947b1eae05342f79293107220fc87f87551d1602946c6806919e23c6478a8419006e3c4a034d47b051629440a6822100d2003c040867d15a501a61118068814b136c214834d0446088444393cb0802475c51e405b80ca1d643f89173015a176406593df04e6458c6c1923524c2090c1fc80af00e60cb405680a51586053452886150c2217bc7ab9293107e1f4c02d8dbb21c6055a02dc05b029a15542f78a510c2a18447ab929310721d041e5883f0eaa0fc444384e909123ecc40b90d5126e3c02052c05b029a155452886050c2e185430885ef17322f7c9178e27158604747ab929310721d041e5846f163d01962f78065014a0bc408b844714e5024e2ec80932469029603981d0812750441394065906a07e2026c0a51df500065618447087e18441bf83770d4e0a2c00082af001601d445c8a5101260134166843f000202b456186110e9601941f889d2809b02ec056804d098a12e424689a0809b28c40ef87ad09f201345e48bdf032629c2049c0ad011e00041bb837f05161a9c157807511722b0c21f861100ca513405589d323de468a032c06906fd00061bf873306ee1a9c032808f000201a4130919d02da0d2c08886050625019603280ac80030dfc1bb8447011e01a40008e2709a100061bf808f063a1b7c2eb81530e660a2c1bb86a7087e0cc40498001007609ba049c37f011e01a436f8153158608b417a90d50c2a08841a1400185162b0c0a686150c2217bc14181bd29fe294400040698c2a019c01b83f680cb111c0f080650c0a0dfc1bb86970d4e111c21f86170516185407f823900d200dc830834b0dfe109c5014069888e10fc30a85ef025213440c5845e80cb111c0f0837f0dbe18141bb86970d4e2b0c21f86170516294430a806500d2081404982a717ea0d2c063862f04c2037409881c2812704bc24a85930662031a034c0650c2229440a6837f0dbe418c561822104720c94170817080cb0dfc36f8ac3087e1d2c1bf8a51006e019411c82a6806f1ccc145930902ba18140db843f0e96111c30a8611006e2394330800b23b231ec0f08b35267e141c58690b4806f0fc4145930902ba06dc528843f0e96111c308806502a601a40b68221006e18949384037829a185430885ef20c62b0c000d0d506760004222803680d324dc8f790b523b10196399828b261205740db8243088e10fc1a681e100ca0984192866d0516111c9ec89b50936024a032c06500d20bec872406787c60fac21f874b1586111c308828b261206dc033815d0ab222c413081c303c20c8c18e8517216a04220bdcf0d05863b5a0bccc3d03d60fb448f40379d1e00dc753417586fe4014096401d847200720b8c6110bde10a470a888682d7064438a82a313dd05960409004829b02b430a86111586001421f84670e962944760412987ee045a07cc00d1e9e3d0c0838f471bee1f543ab8fc3006a3d3407c8f0f0482146c02a845100ee36dc59740f9843203ce1208bc70046095c002843f01e60fdc30286170c7e1564984871881e709040838bc704ae00146918ef70066078c01183e30bde3d3c7a38591073e041c7a685231e8a154c9498839107e1d043bf875525fa092c30c8cb708de3d248e18b2e80e7111c002403d80e603e4083812901e600f2094cf4308c621f207cc22f020d01ce95f8106802303e40088073263a011c1c9829923de3e5c0a981b9045a3c1c019933501f70f8c7bb4073845a08ec14c8011008e0e4c7b680f909da054c2338073074a19d48d59379092d01ce023839302d6) (q (ReplayFast.packedGroup 6 0x5082001c08100ce023c00140678002008c04c808b087a133439a813f0dca1a640c0813b015a019c99889290ad2030a04cc0010106024c4928232811710f404080010046133439a8ac3045e000c4928181015a08cc033c0671dc9000e00091a309e64b3c44f808b0005019e6df813b0dca0e9434c80d68083000401184cd0e6a01040af8ac300ce249437281810d32026421e8233033e04ec05683a51dca035e16c80c3949a08fc5a980f716990266000802300ce04fc02084cd09e608bc967816f028604ec44c85d5010230246008b37173e300c5bc87250cae297434f406780020104561815f0102008c39a80832506227c033854701ae087421e862b045e468c8e080ad14ba36fa020c0810e6a010404c94872506227c2a2843d030d026600084f300824afc0b78143259e133404080230e6a1b9409f86990131026e00084f302720ee41dd8505002e277425340418116000401187350082026c0a08083011e2b0c01180ad1dca36fc6dd82d5166d026e0408023113e249404d91d50f5e0f5c09c409b8002008c39a8081113e1b9434c813f099a13cc0a38099827622642ea8389013615a45ac8b0f1622293411f8b5116a61c940e480c3027a05f41ee40418102000426684f3242205bc8d18d17026e0104288889f1bb615a4526823f16a622640e4817d07e9010600084f302de4b3c8d1817300461cd40a08003010601ac8e08a5d015a2b0c6df40018046000437587350dd21a849358081113e0f042a28199004a47340d7402595863902000c02300020884012800b03190096000809915861cd48e4843d060e0c9427a81ab004a1b8c353800502cd009663980751bae0c141df870f0a8a0424206874b082201044368025031102de387827b2575026600091cd064a1cd466d80750671000639a91c901be284400084e7158607bc1ad92bf0405000600080990e6a472421e8129031a02dc4de81a6816f1cd48e4854507c6040c4de80b6831b1cd46624001831a0894000418d808e04ba000c129036e215c39a86e30d461a9c350818d035a084415682190b2600020c6c3bb002e006428182b3031a23f20dbc1b7239a0cd20dcca0516b106de094800b16d506b639a83510432152a0d3d28309ce29948b281ee80d706ec0354185844e139a076c595109a21ac360403d845e00f401c80ed1586182a076c22f007a11e4307403d807200f41f884810cf219f497b90ca807b00e4240860e807301c401e803921c61f3441d81a70a9a08bc1c980ed047a42bc0d683c9029e0b6c0c2822300ea413446186710c9d06b601c807125ee00f2076c1ad01da08f47a640ed835a01c401e8039034e098c11781b7047a4bdc03080ed1f8906de0d68039047a417a0d6c13b0b6e069c2a6803900e200f497b82c304be098c1c983eb044606b40db81e520ba41b40769086836f06b481e904701da410a01cc071007a069c2a68039045e0e4c80a852d07661f2c3e687411076023c111823d1fda404c2aa91b10ce211e41f5900d228e11bc05b41ad9e1e07947a240a387563bdc0518492834f023c097419f9b7e02b20cdd3cb059e22ca0cbd4d500fd065633a85750b6a14720c8c0cd0275063e13680ca800300041e941678002059a015c0010055062600086308277000409d4187800210da0c1c001050905e600082e482e30004158416580020e2a0aec001258105460008416829b00045ee413180022ae2094c0010761047600083608237000417b411780020f5207ec001067d03ee0008eb681e7000438e40ef80023432074c00113c50386000888e81bb00048c040d7800217b2065c00104ad03260008c50818f00045f440bb80022f8a05ac00118f902be0008bea8157000462040a7800231fa041c0010126029c04184cd19b2115c14382568107000405780ab033e10bc21580e10052029c04984610dbe002c12b942b050e470405a8241011e022404181e116b502d617787a1122102be000819f01c200a4117815f142502ae04986d11212207c283800b0ca1029e56186d10dbe002c04980ef0db6348c26d4093800210b404992b6814b254c0974093899a067a03fc001033d01ce0a582fc80db07844a14069857a2a92033c90901de0204a274065a28609ba02ccf151e3210647894053869a0592020d19525060c3a01bcb830259007e00f8025014e05440e1401d898a43ca002ca29226100060398a510c22001456184db00020072002c01d00a600dc057828b029a0014038808f008219c433e80650afd01060028463003a08e41f88071051636341218053006e02bc528814d0c2a18442f7857510821e24020834d06d20d8c5458dbb0492024a020c0410e5e490464590bb151501060ea87ad008203a4479849b0eb245cc0334005a8f60012020c7ad244100161458d8d048600dc02981d5015e29440a686150c2217bc7ab8059069a126c00280f3072208843e287bf0ebe1e5c07380e504d203143d68e1915ce219420d8f14800b0a2c02c8243006e014c1a6849b0bde001430a8129015e0534183867d04c201040ff8069018a1eb4578888501fe2bca02cca510c2a18447ab85ef0486014c01b828b029a138402c8307094a0584130883f03fe1d5403480c121ee01da034c24303aa039c3ac917304e22262033c84701fe2c1202cca510c2a18447ab8053006e05342f7800f0442) (ReplayFast.packedGroup 6 0x8bc011800901be1a3c3b380e706fe0d5c076834906aa00945b740ed845a00240d9830306d9039e13d822d1586003206fc27b0bca17a41168ac3045e008c004800f0a8e074c105862b01be191c33588fd239626f400640df845a08bc118802306fe46841aa8e4120a200245b7403185960184096838f0062056416980d9803e414a06bc083000609b40118009212e413485785270e9e0eca066c0030a9a056c02340c3804608aa020c0230012138486a8040818302fc6b090ff0f023acc77c40bf804600245ce8fee813f033c128828e81370024059409980460132007c009001d022e1b489f8810b032c9c38606810701f40418001158603bc01194231ebd020e03d807c80ef008c0048ec1085201ae065826d0aaa3532009cdb70ea21d5c87f88411bd631dc17082e319022a92004c2191586021400484db00f6004a004c009002501360268f528027021410c807700fa0f8c03f83cf00260fa40418155158601ac76083070cfa022c049c0ff06fd022e1838155184236ec153812713a5020e0aa8ac30106021613b80ca8107086426d4077802601fc7f480ca802701dc009807f00f700041bf40138432004c01182231a462b0c035842300f610ac1a0407b8052008c4438ec10aa6364c3f087410eae20e420088b323de3c8404880110ae60c6465b40778432008c6918790802708640094025804a307c33b835c80272b0c69180230446221c112806b060e04a40758ec1002600442c682d10caa453428a85091e0201dc1a08693137a0514685407788e21f7a009c2250446008c6918ec100d60c1c443850b0d2605cc00990e680d708849e54067955e0042023ca0b002704ec12380130b6e011c4cd89f500aa00044fd40558e3e13241ba80ec808f16dc561824703aa1cb4927805500024e7c4c9879d27e6068c7af85cf06fa0c9c02340558026288a023c1d50f8a1efc3af879701ca039c87b80bf018201dc3a887530f261e0c126826904ce0d8c42540138b6e091c4cf84c51ae648b41b7801280230044000939f00220004802837f02622b0c7af4019879e4e82008c13b019a006483b801101023e7c0088019096e2cdc5aa808102aa49ac11f88b7252222f200cc0470032004402a8b5901022d2a02acb55047e47c441687c7135619f48aa8b26808f2d5400c823f00271cac0eb91f1210226ac88a88251042208c416926d0df21bdc2e985d10b9e50b43d888110f2e1fbc0d081a5017e030487b841f08420e7c293806b00aa12742048a670fda1fac023877b053a05fc009862280ab019c20487d700a901ae0f181e704cd019e22d80558f960eca009c527073e01543c480471d66099c0f383290026019c20487e90fae20dc3e582c119da042a033c49d08b6214c16040558fda216c20482c10939011e3ca8789049a3acc133401996aa1acc593836b110a144a008c34d0231003e6db80b2800700e40834001800600040078393008e0212007c00100062b0c2798191001e1b7c02a806700223d3c7cb8f0727da3db2008c00f00ce000436f819100062b0c26686b3025e011c3fa843d081e08ec0088f931f2e14747b6400f8322000c561801900d601ec8f780291e42003c097937502a600441ff82211e0e3d7c78c8a8b06de2d72007c06b00062b0c03d802900c647bc0c8800f1e0e3d7c7b682c91acd01ee0018ac300d6136c39a813f124a1fd4129406b8006006404081911586057c6db822d0462067c09f8f7d1735019e0008003070a141c17a84f3192a06d48f488fc80ab04bc116822f29a50106678801f9ac201546a840198002000c56184cd09e6115c66c809909b6043402391a88007007c00c80030a9a284404f800b294900660018041003e006421e8301185a019c03592c90cc6027a033c301185a2844035401980520062020c0032951007e11d80198006007ca5480030002008c00f8067158602b402093b900323b942038cd30649006600084cd07720edc1dd8509003211ac77340678006007ca54854d01fe259200fc0030002133425b843d003e03fc033811500f606bc1c781b9185a01ac041804506b205aa03dc003022a10f400084cd00f62d640dc854d044e01140b5836503262f8203dc003022a10f400084cd00f61534113804502d6064c0418b27063227ca041c3170636273203dc115087a30b4082806b82ba00e4083871b02b6285a033c001003e03fc21e8003099a1b7c01e8067022a0d3456191f908a228b44fc8caf1439019e07f80030309007e05680670006007c01180991586008c6df8ee508ce05742db822d1e0e3db416a8d66803f019c020843d0006000426684f30dbe2b0c035809304662fd4207801f0cda0c92035c023074a3b9423386750371019e1f18041087a000c1928cd3060e059a020c001158601ec0af84cd00160102001c003045e08b40b94003800213340018ac30dbe010601181170322224a001c001004613cc040804100064afc0af817324224b3c0b791a300ce10f404192831b7a441c03580172382096426d4083800213cc266815f00461cd43728181046e1a6409d80c30159019e39a8139290e17ac04d86e480070104040800109e61cd400181390bd6036c0338173259e05bc0a183c70e6a00042798b37045a08da033c041000213cc39a80030272036c2f5822f00ce08dc59b4067827217ac041846101b2)))) (q (q (ReplayFast.packedGroup 6 0x18fa006c0210222003437f803f0476088400b8655253e4534288832f019653548818015025e46941f083f70105005e010800d063a04ba006c0212206005c006832f24d20962006c06d158600a401f81f3001901b60f9803f008f00241204021808e01d4327806d008e08ec315803f063e4efc9628de7004226fc632808280db00fc0f9809b008f2b0c02340518ece0472023c0470476011c0f980d102ee00fc9c380ce808f014497b803f02e601b4345804680db00fc74c405f8c06002c7b8405b85b6332a01fc2390106023c008808300e2000c01f83ad26ba020c0388003002200fc1d682c9056e1fcc798403f81060fc4041808f00be00fc02d808300e2000c111801113b2440c9c6807280bf020c0478083044601c40018011090200a402d82cf056e0e4c0f9817903ea017c0a7803d1f6e3eb42db80b880b7020c047812f1586020c2c580ff002201c400182cf056e0e4c0f9819b27163b6a02ac1f30b190146240854d05b63d42024c1f3054900f60f988ed1f8900ae1c8929b005500b622880ee803b01fc561801d000e01f40048155019609b4016934506fa50ac7af812d01ce0fa41f180f71ea500b600384d9009208ec06585eb01b609b403e8ac3005a00740038155007a048402880fd02110146116823b0012032ca6a827d14260044802837f1ee20aa201ec07d0846007401e85fb259610ac509893700123a347758ed71b3e3b8a024c007012e001c03e801d158601bc0078df901e604840168051052e03745f38055177900f600381550362135402880dd1f1d00b65618007005a131c0558123015d00b60038155014e03741bf9250803b01c4003802d01c2131c00e8c8b178500b603e823900e2023c0128df90c6e001c1b380e50eb61d743af88450f8621340168d6911e6029a016cbe70d7e02ea012c00701e6322c9ec400780fa00240aa81c9000e032c045834d004a01c411c808f011208f46fc803d02421e9407281a10eba038c3e184b70ece102c22880470182060c5f24025800e01f402d822d04622b0c6fc84510022009401680c9018e02d406284fe805b009403e805b0462022c003834d045a2b0c037815f07ee0f0c02484511bf207248b88bcb25ae0aac05e806c804b01f402d82310116001c1a6822d01962b0c037815f07ee002401283771566496c02484511bf20554a6a83d114262eec01680f900e6044c1888171245e2a34916406f82e601ba02dc08b000e01f4561809100b6028411d80df00224e1c2c640df84760d6c00640a1801205541208f57019e00449c394830142037c551806b1de1037e00880cb04da00240fa80df1e36007c0a986070255037e0048675058a01ac78640a19f2a3c141628f3a81232b0c04580070122028403f40cf910e03ac760867500ed028636c86cd0012090406585eb29aa0bac0aa8011032239da048cac30116032c003807d001208ec03f94d503b649ec2c680108117001c03e815501020244050808b15860132045c231158608b4073845123f205cc04540a182aa01f400381810dd6024425b808101960484050804d046208b4073845106d2031c0288be481430024050949e809b00241c084e119e2013411d8f5700c6030e33a806a809b002467884e1048218fc1ad8561009902461178239011e04bc033400780fa001c1168db702da08bc561806fa3f2011a003c00b005201f40048155000e1b4c03a86c71586030c065823904da0ddc07d8153063a045c1fb81bd0122037c027d143019e093c13c86252232145c337826f00de013c08f411780ea1b4c2a28115289a033c128826a822b06a40da8c95234503ee1bb823901961b1c03a86d3001600a400481e1064a181c49d80b7079a242417980fb24e20fda07dc0cb249205448a181c28187001c1a6800b005201f4004824100e200e404780e50eba1f0c0238a31018312348fd8bd6800f2b0c00340338982056c1c14007805201f40aa800700660dbc008403382a6002467880631df2032c136808f09c200cc00f400782aa00a47ab800919e2018c06581e104da03ec77c800703ea03042708403024a007a060c4db019609e411c89a7075a18fa003c0cb04da018c060800709c208e406140fb80160da49ec400d8046002400680eb0852221c2b08156812b058404a40f381e6059407d8be4821b0004327410b8c3e1432082c29f1679015e2408056803b075c00e410380463d7a07bc06101e202fa077c0091e9a3c3c7a8852500d503b6225801081cf08b4561803180623d0206fcec1110e007c214403184622b0c1178061025a008c0048f5f1e22148c33e806a805f08c4561822f04da008c004815f02ea0dfc80280611ebe3c440788f52804b08c4561822f010609b401180090e1209ec07380df004a0dfc01785090a8e07ec1ab8011057600c49c18cfb17b5009606f84d9004900be10580df01ce08c4117826d0012004487e817506fe401492d802f00c20e3c0188159057218ac00f904481bf039c01284b70bca17a4387822d0462008c0048001061a03b42a38181069a03bc92080df1aca0a34022922d02f103be0088a311aca2e32076c5e9046208b42f2830d0002039c01284b704f6082c00880ed0622040406f83631ad903b6380802300124b840e983771969037e0088311020205c41f3936c804b057c13d87090e021c3c11682311586) (ReplayFast.packedGroup 6 0x3efc041800d004e00cc074804b003b16d41b8801c806729e401b40278252528c3a180b30c560124044814a804b00f4013803323561f2c87f8e8b07d200fa010c035004a00ec2b08020809b45240ee88e28097012c18a8b74809727ec18489e68057012c01b401f81a2002e11d800a800b000c01e8033000a25da00ac12d003e00542b0802a80970e3c0308015010e00aa017c02f0195001600280a28037006c06540498bf2032a020c251019500fe002900c807b0014805403b800a40a201bc005201100d60028ff0806700147f6402b800a3fba013c005202d00960028ebc8043001481d401f800a409200ec005204500560028448801f001477c400d8016024c006808f001600e4146807100f60094022400d801a0dfc000800b01fe0054007828d003a0112007c011043205cc92d8509001e4e1c8ed80198202007452c936c802f3ab445a40158016003400a812f01990056083815f019608640a9817324b60a646db85211e8600d409d83b301ae16dc3e683af1076413c0ca904a801f45240b980cb01520a1c13f8654801b011c005c0830472002c14c800b025e003c11682210022054c065826d004e0032007c00b06fe000400781110dfe0bd41fb8015144e10c403f401580ea4e1c00084410ece04bc08886ff063a376c8a68511234a0542007c00b025e003c1168f210016005c02680152286033a00ac26f27f6005401d4017800a0dfc000834d001604841168011060e005c8a180190c6e0b7c3d487c10056007c9fe82cc803f062c1bb4019802e450c0da805106fd005e007837f0002002c00f826e802b09e447e400f86fe002c0258001088204cc471800f04f2032a007c00b021e23f2005cac30016003c1168221002200540008081002e078419280cb04da006401084da8033001461c82bf1bae138407680bf01e2040a00bc015000204d40058081002e003c1fb83c3045a0884008815321b6468c065826d001a0d8c103811b148e2c040a491c104f618ac8a68033096e1b448c58b25104200643f881f910862f12019c9ed1c8600ca00ac00b045a0884802801501964014136800c80172b0c00783f70442005c1bf800b00ea00dc1928dd70016012201bc6c70da606f403a800b045a436c01b80cb009e0dda01bd1a300f100ce0028f02803f4fec03f400f800a004400f805f001e08b4019809d00a6401419280012262112a019c01f001e0884065837f06ee002c36386d300ea0c9405b8b3e803f2b0c00bc221045a001407a400f800a08b465d91a3001e1514019809d0216291c95a91c0801f0534002822d206e054c110801104da2b0c007809d00820412007c00515864354136815306fe0ddc3598327002e4e1c007401786fe00040cb400f98de067400f8f991fd621cc7f9400d800a11240968035000a0184096801f1fdd0016008800d006e001414c803f001e005a002c00503e6164c014803c806f003401f81f30ad6011a00bc00500a900365618017044208ec068803f03e600342708011000a00dc03082bd1e7500de01f8c9b01a207cc790809900b22e72006c017001a088411d8037009a015c01f80d10bba02b202bc0d1047608840068017006e013402b8c1f0159015e11d8221002e003401b804d01a200fc64d81f31e42032c041805700b210a413d82790502019404292730212284c72740598162438a02bc0cb007e326c068800503e63ccc0ab827b04f20a04032808524e63d9c78980cb04da3584035801f0f1e122c40192ee809b1b7c05240378022001401f804d01a207cc7908011000a015c01b8f3b05863baa02bc00502f500de065826d007e326c00f80b102b6438c77040179586003411d803723de03440088005007e07cc7d18017019609b402081fd02b60af476d4037801a47bc0088005007e00dc026ce8d05863a4a01bc00d0a8a08ec008800503e600dc06581f7009a19c4005868900ee027c1bc404d8196181c086812a806f003401f803386fe032c08b8376802f001401f812d05aa0af4755400d9586034411d800d011a088401f81f301060fdc06780170d6a4c6c23380590186096a00bc03f193603440468011002e3e547538f6f076a02c478d4017807e326c00282c51e663cec33a851b1e1900365618011002e034411d808d0442001401f81f3001a018c01b81c501860e0200bc00505ae01a2006c00d025e032c0258005007e05a41bf837713220454a26400d8022001402d8c35058a3b6a002cac3000a18ac0068d45001649c2002c005001a0bd400881f3053e0aa2002c017044200cc18e831f001a0d6c068808d007e07cc067832f27160014024c001025500ce01f81f3001a0d6c068808d019e0cbc46040178022003417a8056802b0174096400d8022008c00b8029001a07cc11d8015227e019a00bc0cb04da003403680d10442005c0248ff9277e013419286890d060354019404d807e07cc0a993310082018a019c03f03e61524069803310f21302024c01103ea034401f804905320a7c096838f00c20b6c0ad80d8809300fc0f9804c802f01b411080d1019600340f982e1063e0c7400b864f000207843c8802184f22a6a00bc01103ea07cc0688f21007e008414c801700c613840588b9c804300fc0f9829f009204b41c7806125da16c416d9052802b07cc00a4017807e07cc1c084e12356026200ac38105a2)) (q (ReplayFast.packedGroup 3 0x260aa800b0006020c047800d0ae205b400482191b6e0a6400989251aca32048e08a470061004e14c801102be29e40ba80611e823c447a98013188d00260058003011e011a003c22f00061a4c07f837f02c6014c0154003803e063c008800306b608c4014823d044a020c2c58007004a041a003c023051a05e401085b500660004003804480070044011800902be0074041800d1586009c001802d1b6e153404a864f048e3d0c000808b002d009e1468179006a16d41b88102803b002407f802e80130044011802701060034004824100720a340bc801d006b00cc000808b008900ce2028b92804f0044011869301fe) (q (ReplayFast.packedGroup 2 0x41bf80230016001c0b980090432004a004c011000600140008a7906fe008c005800702e6003c021804c800f00440018005000229e41bf8023001613b4117808f044600dc003801a800b0554008800302a6002c004835b046a00a411e822502ee05cc8a4807d0b06162c002801902862ca416380410419) (ReplayFast.packedGroup 0 0x44002800114f20dfc001823b046200a411e8225002a00da001c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32163 : (runProg 6 (evenMask 217) (s32163,get4 s32163 0) p32163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h22 h36 h42 h44 h78 h84 h86 h88 h90 h96 h102 h104 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,Z7218,(R u1 Z3 1)⟩,⟨Z934,(R (R (R Z5014 u36 36) u42 42) u106 106),Z934,Z934⟩,⟨Z1885,(R (R (R Z5768 u36 36) u42 42) u106 106),Z1885,Z1885⟩,⟨(R u88 Z2889 88),Z6486,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z176,(R Z4014 u102 102),Z7629,Z176⟩,⟨(R u88 Z1165 88),(R (R Z5151 u36 36) u78 78),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2238 u108 108),Z5871,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3099,Z6703,Z3099,Z3099⟩⟩,⟨⟨Z406,(R (R Z4622 u42 42) u106 106),Z406,Z406⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨(R u49 Z2517 49),(R Z6066 u6 6),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3250 127),(R Z6911 u6 6),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4869 u42 42) u102 102) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1553,(R Z5621 u102 102),Z1553,Z1553⟩,⟨(R u84 Z2688 84),Z6199,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3488,(R Z7014 u6 6),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3758,Z7245,(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5037 u42 42) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R Z1950 u6 6) u40 40),(R (R (R Z5796 u42 42) u102 102) u106 106),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R u49 Z2932 49),Z6540,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4134 u78 78) u90 90),Z7665,(R u65 Z226 65)⟩,⟨Z1257,(R (R (R Z5175 u42 42) u78 78) u106 106),Z1257,Z1257⟩,⟨Z2326,Z5970,Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R Z6727 u6 6),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R (R Z4672 u42 42) u106 106),Z459,Z459⟩,⟨Z1430,(R (R (R Z5532 u36 36) u90 90) u96 96),Z1430,Z1430⟩,⟨Z2541,(R Z6095 u6 6),Z2541,Z2541⟩,⟨(R u63 Z3267 63),(R Z6936 u6 6),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4916 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5688 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),Z6246,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,Z7042,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,Z7305,(R u65 Z65 65)⟩,⟨(R u84 Z1020 84),(R Z5094 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2063 104),(R Z5815 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2989 u42 42),Z6580,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4426 u96 96),Z7730,(R u15 Z305 15)⟩,⟨Z1295,(R Z5432 u96 96),Z1295,Z1295⟩,⟨Z2358,Z6015,Z2358,Z2358⟩,⟨Z3201,Z6782,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z543 79),(R Z4753 u78 78),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1493,(R (R Z5550 u36 36) u90 90),Z1493,Z1493⟩,⟨(R u113 Z2573 113),Z6126,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3318,(R Z6971 u6 6),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4968 u90 90) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5723 u96 96) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2800 u102 102),Z6298,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3616,Z7107,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,Z7432,(R u65 Z117 65)⟩,⟨(R u22 Z1085 22),(R (R (R Z5131 u42 42) u78 78) u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2107 u42 42),(R (R Z5846 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3050 127),Z6620,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4542 u96 96),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1341,(R Z5469 u36 36),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6038 u6 6),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,(R Z6891 u6 6),Z3223,Z3223⟩⟩,⟨⟨(R u44 Z585 44),(R Z4827 u96 96),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1510,(R Z5583 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6162,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,(R Z6991 u6 6),Z3399,Z3399⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4987,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1817,(R Z5745 u96 96),Z1817,Z1817⟩,⟨(R u127 Z2841 127),Z6416,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3651,Z7150,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3726,Z7227,(R u1 Z7 1)⟩,⟨(R Z940 u20 20),(R Z5019 u36 36),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R (R (R Z5772 u36 36) u42 42) u106 106),Z1897,Z1897⟩,⟨(R u104 Z2897 104),Z6494,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u84 Z183 84),Z4028,Z7637,(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5156 u36 36) u78 78),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2249 44),Z5918,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3110,Z6710,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z426 1),Z4634,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,(R (R Z5510 u90 90) u96 96),Z1395,Z1395⟩,⟨(R u113 Z2527 113),(R Z6071 u6 6),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),(R Z6916 u6 6),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4884 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5635 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2692 84),Z6212,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3496,(R Z7025 u6 6),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7255,(R u65 Z30 65)⟩,⟨(R u84 Z1005 84),Z5042,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2002 u40 40),(R (R (R Z5800 u42 42) u102 102) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),Z6555,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4162 u42 42) u78 78) u106 106),Z7682,(R u65 Z237 65)⟩,⟨Z1274,(R Z5179 u78 78),Z1274,Z1274⟩,⟨Z2330,Z5986,Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z6731,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4694,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1452,(R (R Z5537 u90 90) u96 96),Z1452,Z1452⟩,⟨(R u49 Z2545 49),(R Z6100 u6 6),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),(R Z6943 u6 6),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4953,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5708 u36 36) u96 96) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,Z6254,Z2750,Z2750⟩,⟨Z3566,Z7051,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,Z7339,(R u65 Z69 65)⟩,⟨Z1037,(R (R (R Z5104 u78 78) u90 90) u96 96),Z1037,Z1037⟩,⟨(R u104 Z2074 104),(R (R Z5819 u42 42) u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3002,Z6592,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z318 15),Z4466,Z7766,(R u15 Z318 15)⟩,⟨Z1299,(R (R Z5454 u36 36) u96 96),Z1299,Z1299⟩,⟨Z2368,Z6020,Z2368,Z2368⟩,⟨Z3211,Z6825,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4761 u42 42) u78 78) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R (R Z5556 u90 90) u102 102),Z1497,Z1497⟩,⟨(R u113 Z2577 113),Z6132,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3325,(R Z6976 u6 6),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4972 u42 42) u90 90) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),(R Z5728 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6314,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3620,Z7117,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,Z7483,(R u65 Z128 65)⟩,⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R (R Z5138 u36 36) u78 78) u96 96),(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z5850 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),Z6628,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4554 u36 36) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,(R (R (R Z5474 u42 42) u102 102) u106 106),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6043 u6 6),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3227,(R Z6897 u6 6),Z3227,Z3227⟩⟩,⟨⟨Z603,(R (R Z4849 u36 36) u96 96),Z603,Z603⟩,⟨(R u22 Z1514 22),(R (R Z5598 u36 36) u96 96),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2636 113),Z6168,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,(R Z6997 u6 6),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4995 u42 42) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1850 104),(R Z5750 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2850 127),Z6442,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3666,Z7173,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,Z7234,(R u1 Z15 1)⟩,⟨(R u84 Z950 84),(R Z5026 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1920 u102 102),(R Z5779 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6522,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z189,Z4046,Z7642,Z189⟩,⟨Z1235,(R (R Z5161 u78 78) u102 102),Z1235,Z1235⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),(R Z5956 u6 6),(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨(R Z3120 u108 108),(R Z6716 u6 6),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4654 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z5515 u90 90),Z1401,Z1401⟩,⟨(R u113 Z2531 113),(R Z6080 u6 6),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),(R Z6921 u6 6),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4890,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1627 u24 24),Z5652,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),Z6224,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,(R Z7033 u6 6),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z7280,(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5052,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2009 104),(R Z5805 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),Z6560,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4186 u78 78),Z7686,(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1286 u90 90),(R Z5192 u78 78),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,Z5994,Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6746,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4733 u78 78),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1479,(R (R Z5541 u90 90) u96 96),Z1479,Z1479⟩,⟨(R u49 Z2549 49),Z6108,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),(R Z6960 u6 6),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4958,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1735 u36 36),(R (R Z5713 u36 36) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u22 Z2763 22),Z6264,(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3589,Z7080,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z7351,Z88⟩,⟨Z1064,(R (R Z5112 u78 78) u90 90),Z1064,Z1064⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5835,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6598,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4510,Z7852,(R u79 Z335 79)⟩,⟨Z1303,(R Z5461 u96 96),Z1303,Z1303⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6026,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3215,Z6837,Z3215,Z3215⟩⟩,⟨⟨Z562,(R Z4803 u36 36),Z562,Z562⟩,⟨(R u22 Z1502 22),(R (R (R Z5566 u42 42) u90 90) u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2596 49),Z6140,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3351,(R Z6981 u6 6),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z764 15),(R Z4976 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1798,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1798,Z1798⟩,⟨(R u63 Z2811 63),Z6339,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3637,Z7126,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z7575,Z141⟩,⟨(R Z1150 u24 24),(R (R Z5143 u78 78) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2191 44),Z5855,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3071,Z6667,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4578 u36 36),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1376,Z5486,Z1376,Z1376⟩,⟨(R u104 Z2494 104),(R Z6054 u6 6),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3233 63),(R Z6901 u6 6),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4857 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u22 Z1518 22),(R Z5605 u96 96),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6182,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3452,(R Z7001 u6 6),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1857 104),(R (R (R (R Z5754 u36 36) u42 42) u102 102) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2860,Z6455,Z2860,Z2860⟩,⟨Z3680,Z7186,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,Z7238,(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5030,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1930,(R Z5788 u36 36),Z1930,Z1930⟩,⟨Z2912,Z6532,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4096 u42 42) u106 106),Z7656,(R u1 Z212 1)⟩,⟨Z1247,(R Z5170 u78 78),Z1247,Z1247⟩,⟨Z2295,Z5964,Z2295,Z2295⟩,⟨Z3124,(R Z6721 u6 6),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4662 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,(R (R Z5521 u90 90) u96 96),Z1410,Z1410⟩,⟨(R u113 Z2536 113),(R Z6090 u6 6),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R Z6930 u6 6),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4908 u78 78),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1631 u24 24),(R Z5659 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2731 113),Z6230,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3531,Z7037,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,Z7291,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5056,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2019,(R Z5811 u102 102),Z2019,Z2019⟩,⟨Z2978,Z6566,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z4378 u90 90) u96 96),Z7701,(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1291,(R (R (R Z5424 u42 42) u90 90) u106 106),Z1291,Z1291⟩,⟨Z2350,Z5999,Z2350,Z2350⟩,⟨Z3195,Z6753,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4744 u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1483,(R (R Z5545 u36 36) u90 90),Z1483,Z1483⟩,⟨(R u113 Z2569 113),Z6120,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),(R Z6967 u6 6),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4964,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u22 Z2773 22),Z6286,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3596,Z7098,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,Z7423,(R u1 Z100 1)⟩,⟨(R Z1074 u86 86),(R Z5125 u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2095,(R (R Z5841 u42 42) u106 106),Z2095,Z2095⟩,⟨(R u63 Z3025 63),Z6615,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1307,(R Z5465 u36 36),Z1307,Z1307⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R Z6032 u6 6),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3219,(R Z6886 u6 6),Z3219,Z3219⟩⟩,⟨⟨Z579,(R (R Z4815 u90 90) u96 96),Z579,Z579⟩,⟨Z1506,(R (R (R Z5570 u42 42) u90 90) u106 106),Z1506,Z1506⟩,⟨(R u49 Z2610 49),Z6156,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R Z6986 u6 6),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z768 15),(R Z4980 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1812,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1812,Z1812⟩,⟨(R u63 Z2826 63),Z6402,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3644,Z7135,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z3994 u90 90),Z7585,(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 Z1158 88),(R (R Z5147 u78 78) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2231,Z5865,Z2231,Z2231⟩,⟨(R u44 Z3087 44),Z6695,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u104 Z394 104),(R (R (R Z4595 u42 42) u102 102) u106 106),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1383,(R (R Z5491 u42 42) u106 106),Z1383,Z1383⟩,⟨(R u49 Z2511 49),(R Z6059 u6 6),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),(R Z6906 u6 6),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z618,(R Z4862 u36 36),Z618,Z618⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z5610 u36 36) u42 42) u106 106),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2681,Z6194,Z2681,Z2681⟩,⟨Z3460,(R Z7008 u6 6),Z3460,Z3460⟩⟩,⟨⟨(R Z888 u20 20),(R Z5010 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,(R (R Z5758 u36 36) u102 102),Z1871,Z1871⟩,⟨(R (R Z2884 u24 24) u40 40),Z6472,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3688,Z7192,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3704,Z7224,(R u1 Z4 1)⟩,⟨Z935,(R Z5015 u36 36),Z935,Z935⟩,⟨Z1892,(R (R (R Z5769 u36 36) u42 42) u106 106),Z1892,Z1892⟩,⟨(R u88 Z2892 88),Z6487,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u84 Z177 84),Z4018,Z7631,(R u84 Z177 84)⟩,⟨Z1167,(R (R Z5152 u36 36) u78 78),Z1167,Z1167⟩,⟨(R Z2240 u108 108),Z5872,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3101,Z6704,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4624 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,Z5504,Z1392,Z1392⟩,⟨(R u49 Z2524 49),(R Z6067 u6 6),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3251 127),(R Z6913 u6 6),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4872 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5623 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2689 84),Z6200,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3489,(R Z7015 u6 6),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,Z7246,(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5038 u42 42) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1977,(R (R (R Z5797 u42 42) u102 102) u106 106),Z1977,Z1977⟩,⟨Z2935,Z6546,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z227 65),(R Z4142 u78 78),Z7674,(R u65 Z227 65)⟩,⟨Z1259,(R (R (R Z5176 u42 42) u78 78) u106 106),Z1259,Z1259⟩,⟨Z2327,Z5980,Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R Z6728 u6 6),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z465,Z4676,Z465,Z465⟩,⟨(R u84 Z1440 84),(R (R (R Z5533 u90 90) u96 96) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2542 49),(R Z6096 u6 6),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),(R Z6937 u6 6),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4917 u78 78),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5689 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z6248,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,Z7043,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,Z7320,(R u65 Z66 65)⟩,⟨Z1023,(R (R (R Z5095 u42 42) u78 78) u106 106),Z1023,Z1023⟩,⟨(R u104 Z2064 104),(R Z5816 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2990 u42 42),Z6588,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4444 u42 42) u106 106),Z7731,(R u15 Z308 15)⟩,⟨Z1296,(R (R Z5436 u42 42) u106 106),Z1296,Z1296⟩,⟨Z2362,Z6016,Z2362,Z2362⟩,⟨Z3208,Z6791,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4757 u78 78) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1494,(R (R (R (R Z5552 u42 42) u90 90) u102 102) u106 106),Z1494,Z1494⟩,⟨(R u113 Z2574 113),Z6128,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3319,(R Z6972 u6 6),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4969 u36 36) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5724 u96 96) u102 102),Z1765,Z1765⟩,⟨(R Z2801 u86 86),Z6302,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3617,Z7108,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,Z7434,(R u65 Z118 65)⟩,⟨(R u22 Z1094 22),(R Z5134 u78 78),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2108 u42 42),(R (R Z5847 u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3051 127),Z6622,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R Z4546 u96 96),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1343,(R Z5471 u36 36),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6039 u6 6),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,(R Z6892 u6 6),Z3224,Z3224⟩⟩,⟨⟨Z593,(R (R Z4831 u42 42) u106 106),Z593,Z593⟩,⟨(R u22 Z1511 22),(R Z5585 u90 90),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2633 113),Z6163,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3410,(R Z6992 u6 6),Z3410,Z3410⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4988,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1845 104),(R Z5747 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,Z7168,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3729,Z7228,(R u1 Z8 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5022 u42 42) u102 102) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1911,(R (R (R Z5773 u36 36) u42 42) u106 106),Z1911,Z1911⟩,⟨(R u88 Z2898 88),Z6498,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u84 Z184 84),Z4030,Z7639,(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R (R Z5158 u42 42) u78 78) u102 102) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2252 44),Z5938,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3115,Z6712,Z3115,Z3115⟩⟩,⟨⟨Z429,Z4638,Z429,Z429⟩,⟨Z1397,(R (R Z5511 u36 36) u90 90),Z1397,Z1397⟩,⟨(R u113 Z2528 113),(R Z6072 u6 6),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),(R Z6917 u6 6),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4885 u42 42) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5636 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2693 84),Z6218,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3498,(R Z7026 u6 6),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7256,(R u65 Z31 65)⟩,⟨(R u84 Z1006 84),Z5044,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2004 104),(R (R (R Z5801 u42 42) u102 102) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),Z6556,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4164 u42 42) u78 78) u106 106),Z7683,(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),(R Z5185 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2338,Z5990,Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z6735,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4706,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1470,(R (R Z5538 u90 90) u96 96),Z1470,Z1470⟩,⟨(R u49 Z2546 49),Z6102,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),(R Z6944 u6 6),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4954,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R (R Z5709 u36 36) u96 96),Z1712,Z1712⟩,⟨Z2753,Z6256,Z2753,Z2753⟩,⟨Z3575,Z7052,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,Z7340,(R u65 Z70 65)⟩,⟨Z1038,(R (R (R Z5105 u36 36) u78 78) u90 90),Z1038,Z1038⟩,⟨(R u104 Z2075 104),(R (R Z5820 u42 42) u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z3012 u106 106),Z6594,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4470 u96 96),Z7767,(R u15 Z320 15)⟩,⟨Z1300,(R Z5456 u96 96),Z1300,Z1300⟩,⟨(R Z2369 u42 42),Z6022,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3212,Z6827,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z555 79),(R Z4764 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5558 u90 90) u102 102),Z1499,Z1499⟩,⟨Z2593,Z6135,Z2593,Z2593⟩,⟨Z3326,(R Z6978 u6 6),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),(R Z4973 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),(R Z5730 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6316,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3632,Z7118,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,Z7567,(R u65 Z129 65)⟩,⟨(R (R u22 (R Z1102 u6 6) 22) u24 24),(R (R (R Z5139 u78 78) u96 96) u102 102),(R (R u22 (R Z1102 u6 6) 22) u24 24),(R (R u22 (R Z1102 u6 6) 22) u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z5851 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),Z6660,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R (R Z4555 u36 36) u102 102),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1369,(R Z5477 u102 102),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6050 u6 6),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3228,(R Z6898 u6 6),Z3228,Z3228⟩⟩,⟨⟨Z605,(R Z4851 u96 96),Z605,Z605⟩,⟨(R u22 Z1515 22),(R (R Z5599 u96 96) u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2647,Z6170,Z2647,Z2647⟩,⟨Z3418,(R Z6998 u6 6),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5002 u36 36) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1851 104),(R Z5751 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2852 127),Z6446,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3668,Z7175,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7235,(R u1 Z18 1)⟩,⟨(R u84 Z951 84),(R Z5027 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1922 u102 102),(R Z5784 u36 36),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2903 88),Z6524,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z194,(R Z4078 u96 96),Z7644,Z194⟩,⟨Z1236,(R (R Z5163 u78 78) u102 102),Z1236,Z1236⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5959,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R Z3121 u108 108),(R Z6718 u6 6),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4656 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R Z5517 u90 90),Z1404,Z1404⟩,⟨(R u113 Z2533 113),(R Z6086 u6 6),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3259 127),(R Z6922 u6 6),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4892,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1628 u24 24),(R (R Z5653 u36 36) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),Z6226,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R Z7034 u6 6),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,Z7287,(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z5053,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2010 104),(R Z5807 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),Z6562,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4342 u42 42) u106 106),Z7687,(R (R Z295 u78 78) u102 102)⟩,⟨Z1287,(R Z5419 u90 90),Z1287,Z1287⟩,⟨Z2345,Z5995,Z2345,Z2345⟩,⟨Z3177,Z6747,Z3177,Z3177⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R Z4737 u90 90),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1480,(R (R (R Z5542 u36 36) u90 90) u102 102),Z1480,Z1480⟩,⟨(R u49 Z2550 49),Z6110,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),(R Z6961 u6 6),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4959 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5714 u36 36) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2767,Z6272,Z2767,Z2767⟩,⟨Z3591,Z7095,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,Z7352,(R u1 Z89 1)⟩,⟨(R Z1070 u86 86),(R (R Z5114 u78 78) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5838 u42 42) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6600,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4514 u36 36) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1304,(R Z5462 u96 96),Z1304,Z1304⟩,⟨(R (R Z2397 u78 78) u106 106),Z6028,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3216,Z6883,Z3216,Z3216⟩⟩,⟨⟨Z565,(R (R Z4806 u42 42) u106 106),Z565,Z565⟩,⟨Z1503,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z6147,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,(R Z6982 u6 6),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z765 15),(R Z4977 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1799,Z1799⟩,⟨(R u63 Z2814 63),Z6340,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,Z7127,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3885,Z7576,(R Z163 u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z5144 u78 78) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2193 44),Z5857,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u44 Z3083 44),Z6668,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4590 u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1377,Z5487,Z1377,Z1377⟩,⟨(R u104 Z2495 104),(R Z6055 u6 6),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3234 63),(R Z6902 u6 6),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4859 u36 36) u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1519,(R Z5606 u96 96),Z1519,Z1519⟩,⟨(R (R Z2671 u20 20) u36 36),Z6184,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3455,(R Z7005 u6 6),Z3455,Z3455⟩⟩,⟨⟨Z864,(R Z5007 u96 96),Z864,Z864⟩,⟨Z1860,(R (R Z5755 u36 36) u102 102),Z1860,Z1860⟩,⟨Z2870,Z6456,Z2870,Z2870⟩,⟨Z3682,Z7187,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3745,Z7239,(R u65 Z22 65)⟩,⟨(R u84 Z998 84),Z5032,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1932,(R (R (R Z5789 u42 42) u102 102) u106 106),Z1932,Z1932⟩,⟨(R u49 Z2920 49),Z6534,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4108,Z7658,(R u1 Z213 1)⟩,⟨Z1248,(R (R (R Z5172 u42 42) u78 78) u106 106),Z1248,Z1248⟩,⟨Z2300,Z5966,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6722 u6 6),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4664 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R (R Z5522 u36 36) u90 90),Z1413,Z1413⟩,⟨(R u113 Z2537 113),(R Z6091 u6 6),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R Z6931 u6 6),Z3264,Z3264⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4910 u78 78) u96 96),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5661 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),Z6236,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3533,Z7038,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,Z7292,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5088 u78 78) u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2029,(R Z5812 u102 102),Z2029,Z2029⟩,⟨(R Z2986 u42 42),Z6570,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z4406 u90 90),Z7703,(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1292,(R Z5427 u90 90),Z1292,Z1292⟩,⟨Z2351,Z6000,Z2351,Z2351⟩,⟨Z3196,Z6761,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z519 15),Z4745,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R (R Z5546 u36 36) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2570 113),Z6122,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3298 127),(R Z6968 u6 6),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4965,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5719 u96 96) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2774,Z6288,Z2774,Z2774⟩,⟨Z3613,Z7104,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,Z7424,(R u1 Z104 1)⟩,⟨Z1075,(R (R Z5127 u78 78) u96 96),Z1075,Z1075⟩,⟨Z2102,(R (R Z5843 u42 42) u106 106),Z2102,Z2102⟩,⟨(R u63 Z3037 63),Z6616,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1308,(R (R (R Z5466 u36 36) u42 42) u106 106),Z1308,Z1308⟩,⟨Z2401,(R Z6034 u6 6),Z2401,Z2401⟩,⟨Z3220,(R Z6888 u6 6),Z3220,Z3220⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4816 u36 36) u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1507,(R (R (R Z5571 u42 42) u90 90) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2621 113),Z6158,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3393,(R Z6988 u6 6),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z789 79),(R Z4981 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1813,(R Z5739 u96 96),Z1813,Z1813⟩,⟨(R u127 Z2834 127),Z6406,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3645,Z7136,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4002,Z7587,(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 Z1159 88),(R (R (R Z5148 u36 36) u78 78) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2235,Z5868,Z2235,Z2235⟩,⟨(R u44 Z3088 44),Z6696,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R (R Z4596 u42 42) u102 102) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1387,(R (R Z5492 u42 42) u106 106),Z1387,Z1387⟩,⟨(R u49 Z2514 49),(R Z6062 u6 6),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R Z6907 u6 6),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4863 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5615 u36 36),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u84 Z2682 84),Z6195,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3464,(R Z7010 u6 6),Z3464,Z3464⟩⟩,⟨⟨(R u84 Z906 84),(R Z5011 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1873,(R (R Z5759 u36 36) u102 102),Z1873,Z1873⟩,⟨(R (R Z2885 u24 24) u40 40),Z6477,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3697,Z7215,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,Z7225,(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R Z5017 u36 36),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,(R (R (R Z5770 u36 36) u42 42) u106 106),Z1894,Z1894⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6490,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4022 u42 42) u106 106),Z7633,(R u84 Z181 84)⟩,⟨Z1171,(R (R Z5153 u36 36) u78 78),Z1171,Z1171⟩,⟨Z2241,Z5887,Z2241,Z2241⟩,⟨Z3106,Z6706,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z415 1),Z4628,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,Z5505,Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z6068 u6 6),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),(R Z6914 u6 6),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4876 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5633 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2690,Z6202,Z2690,Z2690⟩,⟨Z3493,(R Z7023 u6 6),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,Z7247,(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5039 u42 42) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1999 u40 40),(R (R (R Z5798 u42 42) u102 102) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2940 113),Z6547,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4146 u78 78) u96 96),Z7676,(R u65 Z232 65)⟩,⟨Z1260,(R (R (R Z5177 u42 42) u78 78) u106 106),Z1260,Z1260⟩,⟨Z2328,Z5982,Z2328,Z2328⟩,⟨(R u127 Z3153 127),(R Z6729 u6 6),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z471,Z4684,Z471,Z471⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5534 u90 90) u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),(R Z6098 u6 6),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),(R Z6938 u6 6),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4919 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5703,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),Z6250,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,Z7044,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,Z7321,(R u65 Z67 65)⟩,⟨(R u22 Z1025 22),(R (R Z5102 u78 78) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2065 104),(R (R Z5817 u42 42) u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2991 u42 42),Z6590,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z4454,Z7732,(R u15 Z309 15)⟩,⟨Z1297,Z5441,Z1297,Z1297⟩,⟨Z2363,Z6018,Z2363,Z2363⟩,⟨Z3209,Z6817,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4758 u36 36) u78 78),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1495,(R (R Z5553 u90 90) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2575 113),Z6130,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,(R Z6973 u6 6),Z3320,Z3320⟩⟩,⟨⟨Z758,(R (R Z4970 u90 90) u102 102),Z758,Z758⟩,⟨(R Z1786 u36 36),(R (R (R Z5725 u42 42) u96 96) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6310,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3618,Z7115,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,Z7443,(R u65 Z126 65)⟩,⟨(R (R u22 (R Z1097 u6 6) 22) u24 24),(R Z5136 u78 78),(R (R u22 (R Z1097 u6 6) 22) u24 24),(R (R u22 (R Z1097 u6 6) 22) u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z5848 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),Z6623,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R Z4550 u96 96),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1355,(R Z5472 u36 36),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6040 u6 6),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3225,(R Z6893 u6 6),Z3225,Z3225⟩⟩,⟨⟨Z594,Z4836,Z594,Z594⟩,⟨Z1512,(R (R Z5591 u42 42) u106 106),Z1512,Z1512⟩,⟨(R u113 Z2634 113),Z6164,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R Z6993 u6 6),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4989,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1847,(R Z5748 u96 96),Z1847,Z1847⟩,⟨(R u127 Z2847 127),Z6438,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3663,Z7169,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3730,Z7229,(R u1 Z9 1)⟩,⟨(R u84 Z948 84),(R Z5023 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1918 u102 102),(R Z5775 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 Z2899 104),Z6500,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u84 Z186 84),Z4034,Z7640,(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5159 u78 78) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u44 Z2261 44),(R Z5954 u6 6),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3118 u108 108),(R Z6713 u6 6),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4646,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R (R Z5512 u90 90) u102 102),Z1398,Z1398⟩,⟨(R u113 Z2529 113),(R Z6078 u6 6),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),(R Z6919 u6 6),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4886 u42 42) u106 106),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5648,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2694,Z6220,Z2694,Z2694⟩,⟨Z3503,(R Z7031 u6 6),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z7262,(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5049,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2006 104),(R Z5802 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),Z6558,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4168 u78 78),Z7684,(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),(R Z5188 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2342,Z5991,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6736,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4726,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1471,(R (R Z5539 u90 90) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2547 49),Z6104,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R Z6945 u6 6),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4955 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R (R (R Z5710 u36 36) u42 42) u96 96) u106 106),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2755,Z6258,Z2755,Z2755⟩,⟨Z3577,Z7055,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,Z7341,(R u65 Z71 65)⟩,⟨Z1049,(R (R (R (R Z5108 u42 42) u78 78) u90 90) u106 106),Z1049,Z1049⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5821 u42 42) u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z3013 u90 90),Z6595,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4488 u42 42) u106 106),Z7768,(R u79 Z328 79)⟩,⟨Z1301,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1301,Z1301⟩,⟨Z2377,Z6023,Z2377,Z2377⟩,⟨Z3213,Z6828,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z556 79),(R Z4765 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R (R (R Z5559 u42 42) u90 90) u106 106),Z1500,Z1500⟩,⟨Z2594,Z6136,Z2594,Z2594⟩,⟨Z3327,(R Z6979 u6 6),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z762 15),(R Z4974 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1791,(R Z5731 u96 96),Z1791,Z1791⟩,⟨Z2806,Z6336,Z2806,Z2806⟩,⟨Z3633,Z7124,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,Z7569,(R u65 Z130 65)⟩,⟨Z1129,(R (R Z5140 u78 78) u96 96),Z1129,Z1129⟩,⟨Z2135,(R (R Z5852 u42 42) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z6662,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4564 u36 36) u42 42) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1370,(R (R Z5481 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2454,(R Z6052 u6 6),Z2454,Z2454⟩,⟨Z3229,(R Z6899 u6 6),Z3229,Z3229⟩⟩,⟨⟨Z612,(R (R (R Z4852 u42 42) u96 96) u106 106),Z612,Z612⟩,⟨Z1516,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1516,Z1516⟩,⟨(R Z2668 u36 36),Z6172,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3420,(R Z6999 u6 6),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5003 u96 96) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1854,(R Z5752 u96 96),Z1854,Z1854⟩,⟨Z2855,Z6450,Z2855,Z2855⟩,⟨Z3670,Z7176,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z7236,(R u65 Z19 65)⟩,⟨(R u84 Z952 84),(R Z5028 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,(R Z5785 u36 36),Z1923,Z1923⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6528,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4082 u36 36),Z7648,(R u1 Z206 1)⟩,⟨Z1239,(R (R Z5164 u78 78) u102 102),Z1239,Z1239⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),Z5962,(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨(R Z3122 u108 108),(R Z6719 u6 6),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4658 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5518 u90 90),Z1406,Z1406⟩,⟨(R u113 Z2534 113),(R Z6087 u6 6),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),(R Z6924 u6 6),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,Z4899,Z694,Z694⟩,⟨Z1629,(R (R Z5654 u96 96) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2719 49),Z6227,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,(R Z7035 u6 6),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,Z7289,(R u1 Z39 1)⟩,⟨(R u84 Z1011 84),Z5054,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u104 Z2013 104),(R Z5809 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4344 u42 42) u106 106),Z7695,(R (R Z296 u86 86) u102 102)⟩,⟨Z1289,(R (R Z5420 u90 90) u96 96),Z1289,Z1289⟩,⟨Z2347,Z5996,Z2347,Z2347⟩,⟨Z3182,Z6749,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),Z4738,(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z1481,(R (R Z5543 u36 36) u90 90),Z1481,Z1481⟩,⟨(R u49 Z2551 49),Z6112,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3293 127),(R Z6962 u6 6),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4960,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1737 u42 42),(R (R Z5715 u36 36) u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u22 Z2768 22),Z6280,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3593,Z7096,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,Z7397,(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),(R (R Z5116 u78 78) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5839 u42 42) u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6607,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4518 u96 96) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1305,(R Z5463 u96 96),Z1305,Z1305⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6030 u6 6),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3217,(R Z6884 u6 6),Z3217,Z3217⟩⟩,⟨⟨Z567,(R Z4813 u90 90),Z567,Z567⟩,⟨Z1504,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2598 49),Z6148,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R Z6983 u6 6),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z766 15),(R Z4978 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,(R (R (R Z5735 u42 42) u96 96) u106 106),Z1800,Z1800⟩,⟨(R u63 Z2815 63),Z6346,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,Z7129,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3886,Z7577,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z5145 u78 78) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2229,Z5860,Z2229,Z2229⟩,⟨(R u44 Z3085 44),Z6672,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4593 u42 42) u102 102) u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1381,(R (R Z5489 u42 42) u106 106),Z1381,Z1381⟩,⟨(R Z2503 u108 108),(R Z6056 u6 6),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3237 63),(R Z6904 u6 6),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4860 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u22 Z1520 22),(R Z5607 u96 96),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6186,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3456,(R Z7006 u6 6),Z3456,Z3456⟩⟩,⟨⟨(R u22 Z881 22),(R Z5008 u96 96),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u104 Z1863 104),(R (R Z5756 u36 36) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6460,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3684,Z7190,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,Z7242,(R u65 Z23 65)⟩,⟨(R u84 Z999 84),Z5034,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1941,(R Z5792 u102 102),Z1941,Z1941⟩,⟨(R u49 Z2921 49),Z6536,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4114,Z7659,(R u65 Z221 65)⟩,⟨Z1254,(R (R (R Z5173 u42 42) u78 78) u106 106),Z1254,Z1254⟩,⟨Z2318,Z5967,Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R Z6723 u6 6),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4665 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1428 84),(R (R (R Z5525 u42 42) u90 90) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2538 113),(R Z6092 u6 6),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),(R Z6934 u6 6),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4913 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5662 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),Z6242,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,Z7040,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3797,Z7295,(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5091 u78 78) u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2061 104),(R Z5813 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2987,Z6571,Z2987,Z2987⟩⟩,⟨⟨Z300,(R Z4410 u90 90),Z7727,Z300⟩,⟨Z1293,(R Z5430 u90 90),Z1293,Z1293⟩,⟨Z2352,Z6007,Z2352,Z2352⟩,⟨Z3197,Z6762,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),Z4747,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R (R Z5547 u36 36) u90 90),Z1491,Z1491⟩,⟨(R u113 Z2571 113),Z6123,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R Z3316 u96 96),(R Z6969 u6 6),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4966 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1761 u102 102),(R (R Z5721 u96 96) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2781,Z6290,Z2781,Z2781⟩,⟨Z3614,Z7105,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,Z7425,(R u65 Z115 65)⟩,⟨(R u22 Z1081 22),(R (R Z5128 u36 36) u78 78),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2104 u42 42),(R (R Z5844 u42 42) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3045 127),Z6618,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,(R Z4534 u96 96),Z349,Z349⟩,⟨Z1311,(R Z5467 u36 36),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6035 u6 6),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,(R Z6889 u6 6),Z3221,Z3221⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4819 u42 42) u90 90) u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u22 Z1508 22),(R Z5573 u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2622 113),Z6159,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R Z6989 u6 6),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z791 79),(R Z4982 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1814,(R Z5740 u96 96),Z1814,Z1814⟩,⟨(R u127 Z2837 127),Z6410,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3647,Z7144,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z172,(R Z4006 u96 96),Z7596,Z172⟩,⟨(R u88 Z1161 88),(R (R Z5149 u36 36) u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2236 u108 108),Z5869,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3091 44),Z6700,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4600 u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1388,(R (R Z5493 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u49 Z2515 49),(R Z6063 u6 6),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R Z6908 u6 6),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4864 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5616 u36 36),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u84 Z2683 84),Z6196,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3465,(R Z7012 u6 6),Z3465,Z3465⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5012 u36 36) u102 102),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1874,(R (R (R Z5761 u36 36) u42 42) u106 106),Z1874,Z1874⟩,⟨Z2886,Z6480,Z2886,Z2886⟩,⟨Z3699,Z7216,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,Z7226,(R u1 Z6 1)⟩,⟨(R Z939 u20 20),(R Z5018 u36 36),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1896,(R (R (R Z5771 u36 36) u42 42) u106 106),Z1896,Z1896⟩,⟨Z2896,Z6492,Z2896,Z2896⟩⟩,⟨⟨Z182,(R (R Z4024 u42 42) u106 106),Z7634,Z182⟩,⟨Z1181,(R (R Z5155 u36 36) u78 78),Z1181,Z1181⟩,⟨(R u44 Z2248 44),Z5890,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3108,Z6708,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z423 1),Z4630,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1394,(R Z5509 u90 90),Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6070 u6 6),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),(R Z6915 u6 6),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4883 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5634 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2691 84),Z6210,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3495,(R Z7024 u6 6),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,Z7254,(R u65 Z29 65)⟩,⟨(R u84 Z1004 84),(R (R Z5040 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2001 u40 40),(R (R (R Z5799 u42 42) u102 102) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),Z6548,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4154 u78 78) u102 102),Z7677,(R u65 Z233 65)⟩,⟨Z1273,(R Z5178 u78 78),Z1273,Z1273⟩,⟨Z2329,Z5983,Z2329,Z2329⟩,⟨(R u127 Z3154 127),(R Z6730 u6 6),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4692,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1447,(R (R (R (R Z5535 u42 42) u90 90) u96 96) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2544 49),(R Z6099 u6 6),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R Z6942 u6 6),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4920 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5707,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),Z6252,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3561,Z7050,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7332,(R u65 Z68 65)⟩,⟨(R u22 Z1026 22),(R (R Z5103 u78 78) u90 90),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u104 Z2073 104),(R (R Z5818 u42 42) u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2992,Z6591,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z315 15),Z4462,Z7763,(R u15 Z315 15)⟩,⟨Z1298,(R Z5443 u96 96),Z1298,Z1298⟩,⟨Z2364,Z6019,Z2364,Z2364⟩,⟨Z3210,Z6818,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z550 79),(R Z4760 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R Z5555 u90 90) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2576 113),Z6131,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,(R Z6974 u6 6),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),(R Z4971 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1787 u36 36),(R Z5726 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6311,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3619,Z7116,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,Z7451,(R u65 Z127 65)⟩,⟨(R (R u22 (R Z1099 u6 6) 22) u24 24),(R Z5137 u78 78),(R (R u22 (R Z1099 u6 6) 22) u24 24),(R (R u22 (R Z1099 u6 6) 22) u24 24)⟩,⟨(R Z2131 u106 106),(R (R Z5849 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),Z6624,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R (R Z4553 u36 36) u102 102),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1364,(R Z5473 u102 102),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6042 u6 6),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,(R Z6895 u6 6),Z3226,Z3226⟩⟩,⟨⟨Z602,(R (R Z4842 u42 42) u106 106),Z602,Z602⟩,⟨Z1513,Z5593,Z1513,Z1513⟩,⟨(R u113 Z2635 113),Z6166,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3413,(R Z6995 u6 6),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4990,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1848,(R Z5749 u96 96),Z1848,Z1848⟩,⟨(R u127 Z2849 127),Z6440,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3665,Z7171,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,Z7230,(R u1 Z12 1)⟩,⟨(R u84 Z949 84),(R Z5025 u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1919 u102 102),(R Z5777 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2900 88),Z6520,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u84 Z187 84),Z4038,Z7641,(R u84 Z187 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5160 u78 78) u102 102),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),(R Z5955 u6 6),(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨Z3119,(R Z6714 u6 6),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4652 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,(R (R (R Z5514 u42 42) u90 90) u106 106),Z1400,Z1400⟩,⟨(R u113 Z2530 113),(R Z6079 u6 6),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),(R Z6920 u6 6),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,(R (R Z4887 u42 42) u106 106),Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5650,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,Z6222,Z2700,Z2700⟩,⟨Z3505,(R Z7032 u6 6),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z7264,Z35⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5051,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2007 104),(R Z5803 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),Z6559,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,(R Z4174 u78 78),Z7685,Z244⟩,⟨(R Z1285 u90 90),(R Z5189 u78 78),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,Z5992,Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z6737,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),Z4730,(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨Z1478,(R (R Z5540 u90 90) u96 96),Z1478,Z1478⟩,⟨(R u49 Z2548 49),Z6106,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3274 63),(R Z6959 u6 6),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4956 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5711 u36 36) u96 96),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u22 Z2757 22),Z6260,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3579,Z7057,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z87,Z3832,Z7342,Z87⟩,⟨Z1063,(R (R Z5111 u78 78) u90 90),Z1063,Z1063⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5833,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6596,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4498,Z7849,(R u79 Z331 79)⟩,⟨Z1302,(R Z5460 u96 96),Z1302,Z1302⟩,⟨(R (R Z2395 u102 102) u106 106),Z6024,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3214,Z6835,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z557 79),(R Z4802 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R Z5562 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2595 49),Z6139,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3328,(R Z6980 u6 6),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z763 15),(R Z4975 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1796,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1796,Z1796⟩,⟨(R u63 Z2808 63),Z6338,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3635,Z7125,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z139,Z3881,Z7574,Z139⟩,⟨Z1141,(R (R (R (R Z5141 u42 42) u78 78) u96 96) u106 106),Z1141,Z1141⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨Z3068,Z6664,Z3068,Z3068⟩⟩,⟨⟨(R u104 Z386 104),(R Z4568 u36 36),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1371,Z5484,Z1371,Z1371⟩,⟨(R Z2478 u40 40),(R Z6053 u6 6),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3232 63),(R Z6900 u6 6),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4855 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u22 Z1517 22),(R Z5604 u96 96),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2669 u20 20),Z6174,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3451,(R Z7000 u6 6),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5004 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1856 104),(R (R Z5753 u36 36) u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2859,Z6454,Z2859,Z2859⟩,⟨Z3672,Z7177,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7237,(R u65 Z20 65)⟩,⟨Z969,(R (R Z5029 u42 42) u106 106),Z969,Z969⟩,⟨Z1929,(R Z5786 u36 36),Z1929,Z1929⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6530,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4093 u42 42) u106 106),Z7650,(R u1 Z207 1)⟩,⟨Z1241,(R (R (R Z5165 u42 42) u78 78) u106 106),Z1241,Z1241⟩,⟨(R u44 (R (R Z2268 u36 36) u42 42) 44),Z5963,(R u44 (R (R Z2268 u36 36) u42 42) 44),(R u44 (R (R Z2268 u36 36) u42 42) 44)⟩,⟨(R Z3123 u108 108),(R Z6720 u6 6),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4660 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z5519 u90 90),Z1407,Z1407⟩,⟨(R u113 Z2535 113),(R Z6088 u6 6),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),(R Z6929 u6 6),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4907 u78 78) u90 90),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1630 u24 24),(R (R (R Z5656 u42 42) u96 96) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),Z6228,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3528,(R Z7036 u6 6),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,Z7290,(R u1 Z43 1)⟩,⟨(R u84 Z1012 84),Z5055,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2015,(R Z5810 u102 102),Z2015,Z2015⟩,⟨Z2965,Z6564,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z4374 u90 90),Z7696,(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1290,(R (R Z5421 u36 36) u90 90),Z1290,Z1290⟩,⟨Z2348,Z5998,Z2348,Z2348⟩,⟨Z3194,Z6751,Z3194,Z3194⟩⟩,⟨⟨Z512,(R Z4740 u96 96),Z512,Z512⟩,⟨Z1482,(R (R (R (R Z5544 u36 36) u42 42) u90 90) u106 106),Z1482,Z1482⟩,⟨(R u113 Z2568 113),Z6118,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3295 127),(R Z6965 u6 6),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4962,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1754,(R (R Z5716 u36 36) u96 96),Z1754,Z1754⟩,⟨(R u22 Z2769 22),Z6282,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3595,Z7097,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,Z7412,(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5120 u42 42) u78 78) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,(R (R Z5840 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z6608,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4522 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1306,(R (R Z5464 u36 36) u102 102),Z1306,Z1306⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z6031 u6 6),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨Z3218,(R Z6885 u6 6),Z3218,Z3218⟩⟩,⟨⟨Z576,(R Z4814 u90 90),Z576,Z576⟩,⟨(R u22 Z1505 22),(R (R (R Z5569 u42 42) u90 90) u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2606 49),Z6155,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3359,(R Z6984 u6 6),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),Z4979,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1808,Z1808⟩,⟨(R u63 Z2820 63),Z6348,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3642,Z7133,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z3978 u78 78),Z7584,(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 Z1156 88),(R (R Z5146 u78 78) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2230,Z5864,Z2230,Z2230⟩,⟨Z3086,Z6692,Z3086,Z3086⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4594 u42 42) u102 102) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1382,(R (R Z5490 u42 42) u106 106),Z1382,Z1382⟩,⟨(R u49 Z2509 49),(R Z6058 u6 6),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),(R Z6905 u6 6),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4861 u36 36) u42 42) u106 106),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R Z5608 u36 36) u102 102),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6190,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3458,(R Z7007 u6 6),Z3458,Z3458⟩⟩,⟨⟨(R u22 Z882 22),(R Z5009 u96 96),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z1868 u108 108),(R (R Z5757 u36 36) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6464,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3686,Z7191,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7244,(R u65 Z24 65)⟩,⟨(R u84 Z1000 84),(R (R Z5036 u42 42) u106 106),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z5794 u102 102),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R u49 Z2930 49),Z6539,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4118,Z7663,(R u65 Z225 65)⟩,⟨Z1256,(R (R (R Z5174 u42 42) u78 78) u106 106),Z1256,Z1256⟩,⟨Z2319,Z5968,Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z6725 u6 6),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R (R Z4668 u42 42) u106 106),Z455,Z455⟩,⟨(R u84 Z1429 84),(R Z5531 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2540 113),(R Z6094 u6 6),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),(R Z6935 u6 6),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4914 u42 42) u78 78) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5665 u36 36) u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),Z6244,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,Z7041,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,Z7296,(R u65 Z63 65)⟩,⟨(R u84 Z1016 84),(R (R Z5092 u36 36) u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z2062 104),(R Z5814 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2988 u42 42),Z6572,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4418 u90 90),Z7729,(R u15 Z302 15)⟩,⟨Z1294,Z5431,Z1294,Z1294⟩,⟨Z2357,Z6008,Z2357,Z2357⟩,⟨Z3199,Z6763,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z539 79),Z4749,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1492,(R (R Z5548 u36 36) u90 90),Z1492,Z1492⟩,⟨(R u113 Z2572 113),Z6124,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,(R Z6970 u6 6),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),(R Z4967 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1762 u106 106),(R (R Z5722 u96 96) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2790,Z6292,Z2790,Z2790⟩,⟨Z3615,Z7106,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,Z7431,(R u65 Z116 65)⟩,⟨(R u22 Z1083 22),(R (R Z5129 u78 78) u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2105 u42 42),(R (R Z5845 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3049 127),Z6619,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,(R Z4538 u96 96),Z353,Z353⟩,⟨Z1314,(R Z5468 u36 36),Z1314,Z1314⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6036 u6 6),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,(R Z6890 u6 6),Z3222,Z3222⟩⟩,⟨⟨(R u44 Z583 44),(R Z4822 u90 90),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u22 Z1509 22),(R Z5581 u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2623 113),Z6160,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R Z6990 u6 6),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4984 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1815,(R Z5743 u96 96),Z1815,Z1815⟩,⟨(R u127 Z2840 127),Z6414,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3649,Z7148,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4010 u36 36),Z7604,(R u84 Z175 84)⟩,⟨(R u88 Z1162 88),(R (R (R (R Z5150 u36 36) u42 42) u78 78) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2237 u108 108),Z5870,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3093,Z6702,Z3093,Z3093⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4610 u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1389,Z5495,Z1389,Z1389⟩,⟨(R u49 Z2516 49),(R Z6064 u6 6),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3249 127),(R Z6909 u6 6),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4866 u36 36),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R Z5618 u42 42) u102 102) u106 106),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96)⟩,⟨Z2687,Z6198,Z2687,Z2687⟩,⟨Z3467,(R Z7013 u6 6),Z3467,Z3467⟩⟩,⟨⟨Z917,(R Z5013 u36 36),Z917,Z917⟩,⟨Z1875,(R Z5766 u36 36),Z1875,Z1875⟩,⟨(R u104 Z2888 104),Z6482,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3701,Z7217,Z3701,Z3701⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32163 ok32163)
