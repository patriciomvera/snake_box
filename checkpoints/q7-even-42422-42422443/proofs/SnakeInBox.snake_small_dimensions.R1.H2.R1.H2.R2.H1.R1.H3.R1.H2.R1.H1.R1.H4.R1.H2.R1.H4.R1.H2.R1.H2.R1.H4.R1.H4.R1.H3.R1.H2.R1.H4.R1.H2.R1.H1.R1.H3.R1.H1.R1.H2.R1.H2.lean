import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 134152767570012) (lf 57349)) (node (lf 1826967) (lf 1117012567442522202) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 1135026961187029068) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 134153237332060) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740205152083657228292) (lf 3375457) (lf 9740205152083657228292) (lf 9740205152083657228292)) (node (lf 10994736881380117200906) (lf 8265006119719660945432) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893198023) (lf 122607895740436) (lf 13893198023) (lf 13893198023)) (node (lf 16577880275) (lf 6125057704176870785044) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 810737552788455440) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 1135002771930857512) (lf 99517816152213) (lf 99517816152213)) (node (lf 67626072694811) (lf 122607895887910) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084845) (lf 1098959680724238356) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416393365) (lf 12080930868) (lf 12416393365) (lf 12416393365)) (node (lf 138001394393267) (lf 16912449608) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925315) (lf 134153237889140) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 8707745999584586399782) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204363) (lf 3506497) (lf 9002956967253887303740) (lf 1204363)) (node (lf 15100813469) (lf 864770297587630096) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768226848834) (lf 14966030399) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314358860) (lf 9002677717688710758412) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624369291) (lf 3178861) (lf 13624369291) (lf 13624369291)) (node (lf 11745452175) (lf 1116978477548240924) (lf 11745452175) (lf 11745452175)) (node (lf 16107962512) (lf 105013293318164) (lf 16107962512) (lf 16107962512)) (node (lf 16980582645) (lf 9002758786880050085908) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 10939990040) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1135012667535654952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718605853) (lf 122607895920682) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 6936777502612443775012) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373275) (lf 14631067738) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 138554572243056) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 1099000917242314812) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 8707746001783609655338) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 9003074066341757288518) (lf 4630814725)) (node (lf 10773132748219717271556) (lf 9297996761853464100880) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 58829979623499) (lf 1004406080392364044) (lf 58829979623499) (lf 58829979623499)) (node (lf 110620845065368920025317422) (lf 7231925394598193938444) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85771571798154) (lf 3342709) (lf 85771571798154) (lf 85771571798154)) (node (lf 1466419) (lf 8043591149838238384156) (lf 1466419) (lf 1466419)) (node (lf 1613973) (lf 105015709827108) (lf 1613973) (lf 1613973)) (node (lf 16712130775) (lf 9002812830075578630164) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876933) (lf 107212853018652) (lf 10268876933) (lf 10268876933)) (node (lf 135801968320663) (lf 102266661453876) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827035) (lf 860290894866645042) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 8707709969688055742500) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280084) (lf 878304193998700596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 8265069185507607035956) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 1098986074036666436) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 9002857882564526833714) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 1080947480969150488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 1098983321835044876) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952557) (lf 9002857861673805905932) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834773) (lf 8855419025868775440412) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 90166128009252) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 7305793440084505690132) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429659287) (lf 1335336) (lf 14429659287) (lf 14429659287)) (node (lf 864792845495992472) (lf 123157785346106) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 843843) (lf 105015978426428) (lf 843843) (lf 843843)) (node (lf 8658067577) (lf 9002956954059747770404) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 13086851144) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 117653516157000) (lf 1564847) (lf 1564847)) (node (lf 7583899689) (lf 122609103241290) (lf 7583899689) (lf 7583899689)) (node (lf 3326245) (lf 9003074055346641010738) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 7748515319844572790844) (lf 155655)) (node (lf 2214830105) (lf 1117024662070427760) (lf 2214830105) (lf 2214830105)) (node (lf 1663171) (lf 8265123242996786741326) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 1099008059235991647) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3490145) (lf 2885804043) (lf 2885804043)) (node (lf 1053937981793255562) (lf 981868287690899480) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893165199) (lf 1004406080929234964) (lf 13893165199) (lf 13893165199)) (node (lf 16309182643) (lf 7231862348601457147924) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422773267) (lf 89619861930000) (lf 3422773267) (lf 3422773267)) (node (lf 103916265447573) (lf 98960878764072) (lf 103916265447573) (lf 103916265447573)) (node (lf 120410684874907) (lf 1004410480183771174) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732019261) (lf 828753601907441700) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959660571) (lf 12483584058) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 15033172044) (lf 138001260109979) (lf 138001260109979)) (node (lf 1597603) (lf 1004411581171810364) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 1098969576328888358) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3195205) (lf 7748524331441874059332) (lf 1597587)) (node (lf 15100813457) (lf 963849490866176016) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151111) (lf 860277698176778252) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399416036) (lf 6936714439023520940044) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42333143965709) (lf 3342701) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452239) (lf 105563585773596) (lf 16040452239) (lf 16040452239)) (node (lf 12470512453668972421186) (lf 1062954525352886292) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549861) (lf 7453250299084138692628) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182728842672787832836) (lf 878301993096364056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 123151745351720) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718491165) (lf 1004411579963850794) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224719085) (lf 801730899799851044) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237069845) (lf 16107044899) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570810909) (lf 6863008549512073887796) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547845) (lf 909834889686761540) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 909820589391822890) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 1062960569982353482) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 8265123208911926280208) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829174300683) (lf 891789698409218060) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194287) (lf 9002812825677532119052) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 3424633) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319406406334308386) (lf 9297996768450533867548) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1761367) (lf 882810541331480612) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 909828289731313684) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147990677) (lf 878300893853155356) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 113261777895476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 70925010313249) (lf 891817741525762098) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105591) (lf 882795693092667428) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186381) (lf 1008913530995081268) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 100060658991158) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16577781927) (lf 945864779774967878) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 8707746006181656166450) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652258) (lf 102264782405656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710733) (lf 738671709124853780) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255348851) (lf 8707745985290935238668) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140973581) (lf 3506559) (lf 1140973581) (lf 1140973581)) (node (lf 64324987412501) (lf 12080021544) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761433) (lf 1062939679261188132) (lf 1761433) (lf 1761433)) (node (lf 8255135803) (lf 9002893894868871446548) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 107214866432040) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120780440) (lf 12885524544) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 942147) (lf 122608701341764) (lf 942147) (lf 942147)) (node (lf 8658034801) (lf 6936741474914936373286) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 123158389325896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601568) (lf 138546787221576) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282160192310947151912) (lf 1098989367538212938) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3162411) (lf 1098981675520393276) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 891816086486958140) (lf 1106053)) (node (lf 2214797329) (lf 83572547584016) (lf 2214797329) (lf 2214797329)) (node (lf 11953832472922519257092) (lf 122606552866852) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941613) (lf 6567707499954620760076) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3228003) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 10469310492) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101190289) (lf 891794096455729172) (lf 15101190289) (lf 15101190289)) (node (lf 68727597867061) (lf 738671708923527188) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403094675) (lf 963877532305375248) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 1080962874132037672) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126021967331868826) (lf 1004418176765280294) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926889492573) (lf 8707610890496253411364) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6107389979) (lf 1335368) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 131955757547606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 958565) (lf 103360267542588) (lf 958565) (lf 958565)) (node (lf 3293443) (lf 1098979475557613610) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3342661) (lf 8707773037675025088580) (lf 172037)) (node (lf 352291) (lf 105562780467216) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 1004393985764278284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554573168868) (lf 738667310877016076) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9887797112474236461066) (lf 3482023) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16174669969) (lf 119857237147676) (lf 16174669969) (lf 16174669969)) (node (lf 14698602707) (lf 1098959680724262932) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 828760197903564820) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 107212584878104) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107957927) (lf 138546787221544) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492372788972978204) (lf 105014769713194) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1153060609606975724) (lf 882806693040783396) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51129505521685) (lf 16644333688) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557187765) (lf 98961147363380) (lf 106115557187765) (lf 106115557187765)) (node (lf 1892455) (lf 945863680263340100) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 1062942977796309034) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3457359) (lf 1098993765584699474) (lf 1105927)) (node (lf 1026919682161262724) (lf 7084252369413516525592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233316286277107722) (lf 945832893937762316) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8855513644349823500462) (lf 945857086213472268) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 85767007830044) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672326) (lf 891802892548751396) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147509) (lf 1098979474081218580) (lf 8121147509) (lf 8121147509))) (node (node (lf 3691192343) (lf 107212853313564) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297269) (lf 131953475846196) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585337444088922144) (lf 105015306584114) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 8707755005684329529380) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 981891933365026870) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564735) (lf 9298140900131284402234) (lf 1564735) (lf 1564735)) (node (lf 7584145449) (lf 1062958370959122502) (lf 7584145449) (lf 7584145449)) (node (lf 3473695) (lf 909824987438334002) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899151879) (lf 3391835) (lf 4899151879) (lf 4899151879)) (node (lf 2751782949) (lf 123155503644696) (lf 2751782949) (lf 2751782949)) (node (lf 59929625468941) (lf 1004393986301149204) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896947) (lf 8707773006888699510796) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956877) (lf 878285499884830736) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 589864) (lf 64324987297813) (lf 64324987297813)) (node (lf 2039961) (lf 1098983323445657636) (lf 2039961) (lf 2039961)) (node (lf 16980598971) (lf 7748542319452104507412) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910037) (lf 117653516083240) (lf 1677910037) (lf 1677910037)) (node (lf 67624059232299) (lf 136352327729216) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990885) (lf 111063023214666) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 6936777503711955402790) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 136352529055820) (lf 1564833) (lf 1564833)) (node (lf 12953559201) (lf 1135026961187029064) (lf 12953559201) (lf 12953559201)) (node (lf 7315742795) (lf 122609640112210) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 1062957276547874884) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8707773033276978577468) (lf 1597573)) (node (lf 6510092321) (lf 6862891436130552741904) (lf 6510092321) (lf 6510092321)) (node (lf 125357547602052) (lf 107764958093380) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314408036) (lf 7453151215494289850380) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 963856087935942684) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15034073232) (lf 1004413777510744084) (lf 15034073232) (lf 15034073232)) (node (lf 13724936101522781798452) (lf 828753600833699860) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161207443) (lf 1116999919636250640) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 105557948629032) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057755) (lf 1062972118746890278) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 7748398213060121411620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 13825761358) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026781) (lf 131956428636256) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 1062952873400721468) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 8707709972986590625834) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 945864779573641286) (lf 2483134469)) (node (lf 1400995) (lf 131951059927056) (lf 1400995) (lf 1400995)) (node (lf 598087) (lf 105015709630476) (lf 598087) (lf 598087)) (node (lf 7584211023) (lf 6936723446222775697420) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 3195253) (lf 86321394720901) (lf 86321394720901)) (node (lf 16107552912) (lf 6715425576528734748700) (lf 16107552912) (lf 16107552912)) (node (lf 2007251) (lf 860280998322323492) (lf 2007251) (lf 2007251)) (node (lf 7986896983) (lf 7453286327881157722132) (lf 7986896983) (lf 7986896983))) (node (node (lf 12147925139) (lf 981891931351760920) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 1117024657037197352) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 1098983323848310826) (lf 778331) (lf 778331)) (node (lf 1139548161054703804) (lf 1098979475154960420) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 51129237020685) (lf 878300895061114926) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 981883680853688372) (lf 139100906021045) (lf 139100906021045)) (node (lf 843815) (lf 122608700588100) (lf 843815) (lf 843815)) (node (lf 3326229) (lf 7231970451485188653106) (lf 3326229) (lf 3326229)))) (node (node (node (lf 581639) (lf 3195219) (lf 581639) (lf 581639)) (node (lf 30239724199943) (lf 864774695634141208) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053955576127045770) (lf 76972190040076) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723052) (lf 7231970430594467725324) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 1116978477548503068) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430134471) (lf 1004413778584485924) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 7748479269057321205780) (lf 16712114361) (lf 16712114361))) (node (node (lf 5838921751) (lf 1008913529384468508) (lf 5838921751) (lf 5838921751)) (node (lf 106115288703129) (lf 117659958689846) (lf 106115288703129) (lf 106115288703129)) (node (lf 876645) (lf 1098976173398417458) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 8707773020082839044132) (lf 2023663) (lf 2023663))) (node (node (lf 846763051944411276) (lf 864793393975787578) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516143) (lf 1080969471201968192) (lf 516143) (lf 516143)) (node (lf 8121098341) (lf 945866977925742655) (lf 8121098341) (lf 8121098341)) (node (lf 3195173) (lf 8707809056576439468082) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899282969) (lf 3178845) (lf 4899282969) (lf 4899282969)) (node (lf 1400875) (lf 819738699897421848) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 801722103908155412) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 9002956940865608237068) (lf 16577896691) (lf 16577896691))) (node (node (lf 1319057) (lf 107212047712272) (lf 1319057) (lf 1319057)) (node (lf 134702591025331) (lf 15033172008) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278171) (lf 1004396186532397094) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250171) (lf 945837291782946836) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893333) (lf 136352529055784) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 14630469704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 12819300444) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 101166210580518) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 1008923977362178134) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 981902372551442508) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8255266891) (lf 1099000918718709842) (lf 8255266891) (lf 8255266891)) (node (lf 3227955) (lf 1062960575082758218) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 1099008063799459948) (lf 90117)) (node (lf 1564815) (lf 1135026965952036954) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 1135030259721961548) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 134148203995228) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 9298023787849274884120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 846758098034458644) (lf 16040714443) (lf 16040714443)) (node (lf 16577880243) (lf 6567779561946705330196) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 878300893047848976) (lf 5570207763) (lf 5570207763)) (node (lf 134702322573477) (lf 819754091852234792) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608357357961242) (lf 860290894061338662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084829) (lf 9003074038853966594068) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416458905) (lf 13087703092) (lf 12416458905) (lf 12416458905)) (node (lf 103916399583387) (lf 13825065036) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925283) (lf 882810542942093372) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 909818390368567334) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1062952873400959036) (lf 1335435)) (node (lf 10805780625) (lf 79169669365776) (lf 10805780625) (lf 10805780625)) (node (lf 98530627489893313900199942) (lf 860268902083624972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091627) (lf 6125057699778824273932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 16040452267) (lf 1134992876326158364) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 81370236551188) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 828755799856988180) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 5100863528) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 68725987057741) (lf 882810541734133802) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067245805) (lf 7231925407792333471780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 14631329882) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 138555109113976) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443613413) (lf 891820491177246788) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 7453376411968333201450) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 945866978596896842) (lf 10000375941)) (node (lf 10773348927599102173218) (lf 864770298124697616) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 50032947060747) (lf 882810539720867852) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194347) (lf 7748434228663000907788) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771370446980) (lf 3252619) (lf 85771370446980) (lf 85771370446980)) (node (lf 32439284441139) (lf 8264952078723155656732) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007189) (lf 122607895871524) (lf 2007189) (lf 2007189)) (node (lf 16712130743) (lf 846777894948012052) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147957909) (lf 10940022812) (lf 12147957909) (lf 12147957909)) (node (lf 7010591510958326464662) (lf 105565196386356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 1004406082942500914) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 9002857874867945439268) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 107214463893556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100905971869) (lf 9298086853637220974644) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040911047) (lf 1098986069003329604) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 7305793456577180106802) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 1116976278524985368) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 1098955282677751820) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974509) (lf 7305793435686459179020) (lf 1974509) (lf 1974509))) (node (node (lf 13892968591) (lf 3408255) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299827) (lf 8855446047466539712540) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798001593970114710) (lf 105014367060004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 7453367392674450538516) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 1597480) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780468) (lf 131953878499386) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 843811) (lf 122608164470844) (lf 843811) (lf 843811)) (node (lf 8658067569) (lf 1062939679261425700) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 113262784528456) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 119852807848008) (lf 1581121) (lf 1581121)) (node (lf 8120770601) (lf 1062960569982378058) (lf 8120770601) (lf 8120770601)) (node (lf 3162407) (lf 882808893406216252) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 882808887232200764) (lf 155659)) (node (lf 2214830097) (lf 1135039060579942512) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 8265123247394833252438) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 1099008066416705644) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033287691) (lf 3514795) (lf 5033287691) (lf 5033287691)) (node (lf 1053944578863022218) (lf 1134990677303197720) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714383) (lf 882810540257738772) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 7305649324896429572116) (lf 2007157) (lf 2007157))) (node (node (lf 5570256915) (lf 107212047974416) (lf 5570256915) (lf 5570256915)) (node (lf 134702859493557) (lf 98961147199528) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003407790235) (lf 1004411579695415334) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558125) (lf 6936723459416915230756) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 13087752250) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 16107044940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 1004413780195098684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 7453286339975785627690) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 8707755023276515573828) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 981863889644093456) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575865442498) (lf 738667311078342668) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957302051044) (lf 7231862344203410636812) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9887580933094851559428) (lf 3211631) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 10469572636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 1062930883168428052) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104664461493) (lf 765693306687799316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182836931263069331474) (lf 878304192119652376) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11437512784544503578662) (lf 138546787188776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12839492374438441861196) (lf 909820588183773226) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 141304224719037) (lf 8707664933691781955620) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537051025421) (lf 16107462768) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658630518499585720348) (lf 7084369478396991160372) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16443547813) (lf 909834883244310596) (lf 16443547813) (lf 16443547813)) (node (lf 3440913) (lf 8707773023381373927466) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 1098989367538188362) (lf 13221666949)) (node (lf 98967120789636) (lf 702645107438092312) (lf 98967120789636) (lf 98967120789636)) (node (lf 99740291233317385855918146) (lf 1004411577950584844) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943791) (lf 846777894411141132) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 864776895194464284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003847) (lf 882795693293994020) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 945857086750343188) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925125) (lf 878301993364799516) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 117659824472116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348640) (lf 1004411580500721714) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105583) (lf 8707745998485074772004) (lf 2105583) (lf 2105583))) (node (node (lf 88521223348365) (lf 1080971125033140276) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 963870381587365942) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15503777959) (lf 1004418178912763974) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 9002893911361545863218) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583015338118) (lf 105563317338136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59929625468997) (lf 1004392886789505044) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 891789698207891468) (lf 7852679251) (lf 7852679251))) (node (node (lf 2214731789) (lf 3539327) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 12214255656) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950551) (lf 1062954526426628132) (lf 16711950551) (lf 16711950551)) (node (lf 16980599027) (lf 891794096254402580) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 10939334696) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120764056) (lf 113262583201856) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 106994141370981130044981282) (lf 108864470450246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 7453250308979743342630) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 136352529055816) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 981897974504865864) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196221107966115880) (lf 1099000918181838922) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3244331) (lf 891820490707484740) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 9002902924058358759484) (lf 1138821)) (node (lf 4362346521) (lf 684626313297985552) (lf 4362346521) (lf 4362346521)) (node (lf 97926681079912863791333380) (lf 105014367084580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478797) (lf 828743704692031500) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722763) (lf 3260771) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 837755296490520604) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174932113) (lf 1004411578487455764) (lf 16174932113) (lf 16174932113)) (node (lf 13724936103172250681444) (lf 8707601874500905631764) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013707411) (lf 981891930814890000) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 100060390408232) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126021967331803290) (lf 105014501277734) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366109) (lf 9002758795676143108132) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 1597512) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 123159932829786) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827461) (lf 105015977672764) (lf 827461) (lf 827461)) (node (lf 3318163) (lf 7231970447087142141994) (lf 3318163) (lf 3318163)))) (node (node (node (lf 303109) (lf 3162439) (lf 1062957271447470148) (lf 303109)) (node (lf 417827) (lf 9664266256) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 765688908842614796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 8707601870102859120652) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474035109892) (lf 3506545) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16174817425) (lf 123155772080156) (lf 16174817425) (lf 16174817425)) (node (lf 16309248211) (lf 1099000914557960212) (lf 16309248211) (lf 16309248211)) (node (lf 8121147507) (lf 6936777493816350752788) (lf 8121147507) (lf 8121147507))) (node (node (lf 86321931657363) (lf 927848735823216664) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957911) (lf 1080981565829988392) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441746460) (lf 122606955757610) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 9445872513900345131196) (lf 909828290805055524) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33537319477261) (lf 16644595832) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187741) (lf 981883680853655604) (lf 106115557187741) (lf 106115557187741)) (node (lf 909415) (lf 1004418178778546244) (lf 909415) (lf 909415)) (node (lf 3195157) (lf 846777896961278002) (lf 3195157) (lf 3195157)))) (node (node (node (lf 122887) (lf 3490127) (lf 9003074072938827055186) (lf 122887)) (node (lf 1026919682161262724) (lf 8264843990133075312664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233317385788735498) (lf 1004418175020449804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 101164465750028) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 981870486714122268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12617996332616565440534) (lf 1004411579561197604) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8658034805) (lf 7231970434992514236436) (lf 8658034805) (lf 8658034805))) (node (node (lf 5838675991) (lf 927848736091652124) (lf 5838675991) (lf 5838675991)) (node (lf 106115288719513) (lf 136351522422836) (lf 106115288719513) (lf 106115288719513)) (node (lf 2105569) (lf 122607492628530) (lf 2105569) (lf 2105569)) (node (lf 2056431) (lf 9002902910864219226148) (lf 2056431) (lf 2056431))) (node (node (lf 720662262378037388) (lf 1008913531129298998) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 532543) (lf 9298167921729048674362) (lf 532543) (lf 532543)) (node (lf 8121016393) (lf 1062972120894373958) (lf 8121016393) (lf 8121016393)) (node (lf 3490079) (lf 8707773027779420438578) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2751668241) (lf 3440987) (lf 2751668241) (lf 2751668241)) (node (lf 2751782949) (lf 131951596797976) (lf 2751782949) (lf 2751782949)) (node (lf 12249052438445024641036) (lf 860280997248581652) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8255332435) (lf 9002920912068589207564) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187983) (lf 734172510832263184) (lf 1187983) (lf 1187983)) (node (lf 103916265447603) (lf 622632) (lf 103916265447603) (lf 103916265447603)) (node (lf 136354475983000) (lf 1098968476817285156) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846315739) (lf 909808494763917332) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214797333) (lf 119859854393384) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 138551351017536) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 122609103994954) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 7231925408891845099558) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 138546787221539) (lf 1826977) (lf 1826977)) (node (lf 17248559293) (lf 1117015860944044104) (lf 17248559293) (lf 17248559293)) (node (lf 7315742763) (lf 1062964968028889170) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 1098986073566904388) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 9002920938456868274236) (lf 1138823)) (node (lf 10805813401) (lf 7084252365015470014480) (lf 10805813401) (lf 10805813401)) (node (lf 1630279) (lf 122608834625599) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144652) (lf 7748299120674179547148) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 981870486713860124) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16107815056) (lf 945837291984273428) (lf 16107815056) (lf 16107815056)) (node (lf 13724936103172250566708) (lf 6936723450620822208532) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12013756563) (lf 1135014318145765392) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 105558217064488) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555816989) (lf 1098983323579875366) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 765702102780821540) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 13826023502) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 136354475212896) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 1062952873400983612) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 9002857878166480322602) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 8707809067571555745862) (lf 4630618117)) (node (lf 1466531) (lf 136349106503696) (lf 1466531) (lf 1466531)) (node (lf 598085) (lf 122607895674892) (lf 598085) (lf 598085)) (node (lf 7584210991) (lf 747674510131773452) (lf 7584210991) (lf 7584210991))) (node (node (lf 702640716170477700) (lf 3228021) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131954281660560) (lf 7084360458003596869660) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728661) (lf 1004396186398179364) (lf 1728661) (lf 1728661)) (node (lf 7986667575) (lf 7748434233061047418900) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 1080971123154092056) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669463) (lf 1135039055815114792) (lf 135802102669463) (lf 135802102669463)) (node (lf 778327) (lf 1098971775352168490) (lf 778327) (lf 778327)) (node (lf 1153060609204256956) (lf 7231970443788607258660) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51131384569877) (lf 878301994572759086) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 1008905279020564532) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449927751) (lf 1062957277017636932) (lf 7449927751) (lf 7449927751)) (node (lf 3375385) (lf 7453331380370105925682) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 2617368583) (lf 2617368583)) (node (lf 56628540203047) (lf 83567715876888) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173196812426) (lf 122604942491660) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194349) (lf 7748479264659274694668) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222795) (lf 3506557) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 1134992876326420508) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650887) (lf 945860936114782244) (lf 16577650887) (lf 16577650887)) (node (lf 17249018041) (lf 846758099980615700) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893331) (lf 1080971123422527516) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184565) (lf 105565599039546) (lf 136902151184565) (lf 136902151184565)) (node (lf 942181) (lf 1098983324385181746) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 9002920925262728740900) (lf 1958111) (lf 1958111))) (node (node (lf 846764701413179532) (lf 963877535123947578) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581247) (lf 1116998268757803072) (lf 1581247) (lf 1581247)) (node (lf 8121000009) (lf 945866978798223434) (lf 8121000009) (lf 8121000009)) (node (lf 3227941) (lf 9002956961756329164850) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205143287027253252) (lf 3244381) (lf 9740205143287027253252) (lf 9740205143287027253252)) (node (lf 10994520702000933650442) (lf 7084387477402337886232) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12322848423038629232654) (lf 1004400583371014164) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846332147) (lf 1062926485121892364) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 10939924496) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 16107044904) (lf 103915996995749) (lf 103915996995749)) (node (lf 67626206978123) (lf 860285396503117862) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 8707809040083765051412) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393367) (lf 138551552344104) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 15033172040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 14966784092) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 7231970444888118886438) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826971) (lf 1080981571400237142) (lf 1826971) (lf 1826971)) (node (lf 1597507) (lf 1008923970718318668) (lf 1597507) (lf 1597507)) (node (lf 8255266859) (lf 129749620613212) (lf 8255266859) (lf 8255266859)) (node (lf 3277107) (lf 115461069701202) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 7305793462074738245692) (lf 155653)) (node (lf 1826959) (lf 1117015865977405536) (lf 1826959) (lf 1826959)) (node (lf 1614019) (lf 1135043453861691468) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 134155384815708) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3440993) (lf 2885787659) (lf 2885787659)) (node (lf 837765199679471754) (lf 83567984574488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893197967) (lf 860290892853379092) (lf 13893197967) (lf 13893197967)) (node (lf 16846315731) (lf 828752501322055700) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422740499) (lf 878301992559493136) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573461) (lf 837768490630152232) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 1004406082137194534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 6272640672762163413028) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 828750302635278484) (lf 12215148598) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138001394393259) (lf 14362001484) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990851) (lf 882808887433527356) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 8707809049979369701414) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1098981670956793916) (lf 1597579)) (node (lf 12953329817) (lf 79169937801232) (lf 12953329817) (lf 12953329817)) (node (lf 98531217785703672605851654) (lf 666609717040283660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091621) (lf 6567779557548658819084) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3260781) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 98966515908636) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 122605479362580) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205941) (lf 6936741465019331723284) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15944596496389) (lf 878297595049787416) (lf 15944596496389) (lf 15944596496389)) (node (lf 1499191) (lf 113254932742184) (lf 1499191) (lf 1499191)) (node (lf 53332555702301) (lf 882798991828877354) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245757) (lf 7305712384087305895972) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 15033720928) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 6862999539014284247086) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 891820484734795844) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 8707755008982864412714) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 8707809069770579001418) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 9298023783451228373008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829040082955) (lf 882782499154460684) (lf 58829040082955) (lf 58829040082955)) (node (lf 16175194343) (lf 801717705660317708) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771571798148) (lf 3375481) (lf 85771571798148) (lf 85771571798148)) (node (lf 63225610002451) (lf 9297969746852769595420) (lf 63225610002451) (lf 63225610002451)) (node (lf 16443285653) (lf 860290893927120932) (lf 16443285653) (lf 16443285653)) (node (lf 16577880279) (lf 882806691967041556) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 13087506460) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 12080185396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 882810542271004722) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 7305793448880598712356) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 927848737702264884) (lf 86322065875085) (lf 86322065875085)) (node (lf 864795044787683484) (lf 9298140896832749518900) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16040911015) (lf 1099000917779185732) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 7453367409167124955186) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 1134990677302902808) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625469003) (lf 1099000914021089292) (lf 59929625469003) (lf 59929625469003)) (node (lf 2105585) (lf 7453367388276404027404) (lf 2105585) (lf 2105585))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 9150666010240467468316) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843415) (lf 90166329573412) (lf 1843415) (lf 1843415)) (node (lf 8389615675) (lf 882786896999645204) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 107214061027368) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405433594008) (lf 138550948364346) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 942187) (lf 107764958822468) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 1098968476817260580) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 117660831105096) (lf 188431) (lf 188431)) (node (lf 1441187619047702560) (lf 123151745384520) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13282196226605658701896) (lf 1062972121162809418) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3260711) (lf 103366441795644) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 8707746011679214305340) (lf 286739)) (node (lf 4362346525) (lf 1135043458626453624) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 8855446081551400173658) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 6051198665889813790732) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885902347) (lf 3539297) (lf 2885902347) (lf 2885902347)) (node (lf 8633913991695749628042) (lf 9150593950447406153752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 882786897200971796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 7453223277486374420500) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570453523) (lf 107212048007184) (lf 5570453523) (lf 5570453523)) (node (lf 101716973625493) (lf 981883680853491752) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331868874) (lf 1004413778718703654) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 70926889558109) (lf 7453232293481722200100) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3959644179) (lf 12886237248) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029098) (lf 16643981388) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 945860937725395004) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 9002812842170206535722) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3260741) (lf 9002902928456405270596) (lf 1089541)) (node (lf 303139) (lf 1008885487810969616) (lf 303139) (lf 303139)) (node (lf 963883583311200390) (lf 1004392886252634124) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 138554573168874) (lf 7453223273088327909388) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953444497) (lf 10469605404) (lf 12953444497) (lf 12953444497)) (node (lf 12470512451469747699730) (lf 1062972117538930708) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549813) (lf 8707628896098669903892) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836929063844724740) (lf 107212584845336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512784544503578646) (lf 119852807847976) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12839366271999406604316) (lf 909820589593149482) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 141304224653501) (lf 9002812838871671652388) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129237069837) (lf 16107044931) (lf 51129237069837) (lf 51129237069837)) (node (lf 11658900736126696767516) (lf 837768491569725492) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15369543845) (lf 1004413780731969604) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 9002920928561263624234) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 9003074068540780544074) (lf 13221798021)) (node (lf 125356406513826) (lf 85772107743256) (lf 125356406513826) (lf 125356406513826)) (node (lf 99739700883462732043010058) (lf 909804096918732812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 882806691430170636) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723147) (lf 3506553) (lf 5301723147) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 864776895462899740) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 47834326425623) (lf 1004410480049553444) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 101165002620948) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6641530511650192507012) (lf 878304192388087836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719541) (lf 119858847760436) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450695200) (lf 1004413779524010034) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 9002893903664964468772) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638221) (lf 878304194132918326) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135011022429913244) (lf 102259682246714) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1108016365720617126) (lf 108858027245638) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408159) (lf 891810588928819250) (lf 3408159) (lf 3408159)))) (node (node (node (lf 891803995751956615) (lf 3539287) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1035927981061849222) (lf 10201137176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458639373) (lf 860278798225293332) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 7748542315054057996300) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784716) (lf 13086818339) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325524299813) (lf 12482723880) (lf 64325524299813) (lf 64325524299813)) (node (lf 2040033) (lf 1062939679261450276) (lf 2040033) (lf 2040033)) (node (lf 16980599019) (lf 8707754996888236507156) (lf 16980599019) (lf 16980599019))) (node (node (lf 7896026202252887867526) (lf 13086818344) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 123158187999296) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 122608835559494) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 8707628905994274553894) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 138551552344136) (lf 1319063) (lf 1319063)) (node (lf 1441222253865320480) (lf 981902372551442504) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925227) (lf 115461539463250) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 909834889216999492) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 7748542341442337062972) (lf 1204357)) (node (lf 6509830169) (lf 702640709391581200) (lf 6509830169) (lf 6509830169)) (node (lf 11953940559313576148996) (lf 122606687084582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930637) (lf 6936642381429482881036) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403029131) (lf 3309923) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810447) (lf 864776894657396764) (lf 61026049810447) (lf 61026049810447)) (node (lf 16175079569) (lf 909832138022010900) (lf 16175079569) (lf 16175079569)) (node (lf 13724936103172250681396) (lf 9002749779680795328532) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161191059) (lf 1008913528579162128) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 864793387331960872) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956382669815962) (lf 122606687322150) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 6936741473815424745508) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 1335372) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 131956025983066) (lf 1548349) (lf 1548349)) (node (lf 827429) (lf 103360469106748) (lf 827429) (lf 827429)) (node (lf 3326211) (lf 7453331375972059414570) (lf 3326211) (lf 3326211)))) (node (node (node (lf 565253) (lf 3211591) (lf 9003074065242245660740) (lf 565253)) (node (lf 1351843) (lf 9664299024) (lf 1351843) (lf 1351843)) (node (lf 4899528773) (lf 860285394758287372) (lf 4899528773) (lf 4899528773)) (node (lf 7584211051) (lf 9002749775282748817420) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887797112474236461060) (lf 3539313) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12886327440) (lf 131951865233436) (lf 12886327440) (lf 12886327440)) (node (lf 8929206034056095482002) (lf 860278799299035172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 7231925398996240449556) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 963859940656201752) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 1080983764853276712) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 1062942977796333610) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 101166076362788) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51129505521677) (lf 16912769148) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472891) (lf 1080962874132201524) (lf 139101174472891) (lf 139101174472891)) (node (lf 974951) (lf 107764958068804) (lf 974951) (lf 974951)) (node (lf 3277077) (lf 1062950679075455026) (lf 3277077) (lf 3277077)))) (node (node (node (lf 188423) (lf 3539279) (lf 1099008059235991644) (lf 188423)) (node (lf 1368103) (lf 9297861658262689251352) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 76971988475916) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211053) (lf 1062950676525318156) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731956871) (lf 3375485) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 1008892084880998428) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104422856248672278) (lf 909832139095752740) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756623476) (lf 7305757411287486660628) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 3691175955) (lf 963877533110681628) (lf 3691175955) (lf 3691175955)) (node (lf 136902151184567) (lf 138550545711156) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843361) (lf 1062954527366152242) (lf 1843361) (lf 1843361)) (node (lf 2056415) (lf 7748542328248197529636) (lf 2056415) (lf 2056415))) (node (node (lf 846764701413228692) (lf 1080971125167358006) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 516155) (lf 105558217130048) (lf 516155) (lf 516155)) (node (lf 8121016361) (lf 1098987168514957382) (lf 8121016361) (lf 8121016361)) (node (lf 3522847) (lf 9002920932959310135346) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899151889) (lf 3490139) (lf 4899151889) (lf 4899151889)) (node (lf 335911) (lf 136349643374616) (lf 335911) (lf 335911)) (node (lf 1695823) (lf 1004396185324437524) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 945832893736435724) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 878287698908119056) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 14362001448) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 1099000915631702052) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 8707773011286746021908) (lf 16846315707) (lf 16846315707))) (node (node (lf 1261025489527685140) (lf 123158389325864) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 67623924949035) (lf 622664) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 115461540216914) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 9002812839971183280166) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 981897981551394894) (lf 1269911) (lf 1269911)) (node (lf 12953526433) (lf 1135030259721961544) (lf 12953526433) (lf 12953526433)) (node (lf 7449960523) (lf 1062972121699680338) (lf 7449960523) (lf 7449960523)) (node (lf 3522863) (lf 108863999934534) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 945859282015502396) (lf 1204359)) (node (lf 10805813393) (lf 9297861653864642740240) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 122609103093823) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314408012) (lf 666609716838957068) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 1008892084880736284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131956429406352) (lf 1004418175557320724) (lf 131956429406352) (lf 131956429406352)) (node (lf 136905641320629) (lf 747678908178284564) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 1080969471201902632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718605901) (lf 1099000915765919782) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 8707628904894762926116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 14362632278) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 138553498501216) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564549) (lf 1062972120223285308) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 7305793452179133595690) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 1062958370959097926) (lf 2483200005)) (node (lf 1351717) (lf 138548129792016) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 860290892316508172) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 7453250294686092181516) (lf 7449960527) (lf 7449960527))) (node (node (lf 702640716170477700) (lf 3277173) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131954281660560) (lf 810733699665920028) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443400389) (lf 860285396368900132) (lf 16443400389) (lf 16443400389)) (node (lf 16712130803) (lf 801722103706828820) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339658901) (lf 1116999920173121560) (lf 99516339658901) (lf 99516339658901)) (node (lf 100617327796375) (lf 1135043453861691432) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 1099000916034355242) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 7453331372673524531236) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 878304193596047406) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557138589) (lf 1080962874132234292) (lf 106115557138589) (lf 106115557138589)) (node (lf 7986798663) (lf 1062957271447494724) (lf 7986798663) (lf 7986798663)) (node (lf 3424537) (lf 846774592655032370) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3277139) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120685952419553314) (lf 83567984312344) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 1062926485121916940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 846753701934104588) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706443) (lf 3539325) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 1134992876326453276) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 945846088077295652) (lf 14430036119) (lf 14430036119)) (node (lf 1153058410315284664) (lf 8707709960891962720276) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893319) (lf 1116999920441557020) (lf 10268893319) (lf 10268893319)) (node (lf 136901614280857) (lf 12482838586) (lf 136901614280857) (lf 136901614280857)) (node (lf 876647) (lf 1098976173398679602) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 945846087875969060) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 981891933633462330) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 1135012667535753280) (lf 1564859) (lf 1564859)) (node (lf 8121098313) (lf 1004418179181199434) (lf 8121098313) (lf 8121098313)) (node (lf 3260709) (lf 1062947375842820146) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152083120275460) (lf 3277149) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 10994736881380318601250) (lf 9297996766251510611992) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12322920488879339945998) (lf 101165002383380) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662547) (lf 1098955282677727244) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 13087408144) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 16643981352) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133398212635) (lf 1004400584578973734) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 9002956945263654748180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715631349909) (lf 11678277678) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916399648939) (lf 16107044936) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 129755191378028) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 846767995585265702) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237135) (lf 1135024766928781398) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 1135024762163740748) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 129757338239068) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 1062964973129269330) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 7453367414664683094076) (lf 90119)) (node (lf 8191210140627507527822) (lf 1135030264486920288) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630403) (lf 8265105228598277226574) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 1099008064269221996) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3473761) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064422562) (lf 963853888912949272) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714439) (lf 846758100181942292) (lf 16040714439) (lf 16040714439)) (node (lf 16846315699) (lf 6936714443421567451156) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570224147) (lf 837759150552727568) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447589) (lf 864790088797028392) (lf 103916265447589) (lf 103916265447589)) (node (lf 138003407855819) (lf 882810541465698342) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019293) (lf 6567788577942053109796) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269787) (lf 13087719478) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 14630469708) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 1004410481660166204) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 1062940778773053478) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3178821) (lf 9003074060844199149628) (lf 1335443)) (node (lf 12953329809) (lf 927820693310341136) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821732469624815622) (lf 1004384090159480844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135039063399416036) (lf 828752500785184780) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42333143932939) (lf 3309933) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040452263) (lf 102265050841116) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 1062930883168165908) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114357) (lf 7231889370199221420052) (lf 16712114357) (lf 16712114357))) (node (node (lf 29139004497941) (lf 878300893584719896) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 119852807815208) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 1004410480452206634) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 7453286336677250744356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537051025429) (lf 15033983072) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 9298023799943902789678) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676901) (lf 1004411581708681284) (lf 15906676901) (lf 15906676901)) (node (lf 3326221) (lf 7748542331546732412970) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 9002956974950468698186) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 1134986279256686608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829979639883) (lf 1004410478438940684) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 8707664920497642422284) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 63225878437907) (lf 837755297430192156) (lf 63225878437907) (lf 63225878437907)) (node (lf 134154513055892) (lf 1004406082002976804) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577880247) (lf 891813891221798932) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 878297595318222876) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 12080218164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 1004410480989077554) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 7453367401470543560740) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186389) (lf 981891933230809140) (lf 103914386186389) (lf 103914386186389)) (node (lf 1135012671898730676) (lf 837769591349788726) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16577781959) (lf 1004413780866187334) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 882803389674061874) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (node (lf 819750800901554310) (lf 98966247473176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688525) (lf 860277698713649172) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 882782498953134092) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 11677319208) (lf 64324987412517) (lf 64324987412517)) (node (lf 2040023) (lf 122606553104420) (lf 2040023) (lf 2040023)) (node (lf 8255266907) (lf 8707745989688981749780) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159239) (lf 107214463729704) (lf 12282159239) (lf 12282159239)) (node (lf 1116994424628740248) (lf 12885491776) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 876579) (lf 107764488331332) (lf 876579) (lf 876579)) (node (lf 8658067521) (lf 9003074047650059616292) (lf 8658067521) (lf 8658067521))) (node (node (lf 778255) (lf 119859854393416) (lf 778255) (lf 778255)) (node (lf 1441222253865320508) (lf 131948912148552) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13282196226605658701864) (lf 1098989372571549770) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3326247) (lf 1062952878501363772) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 9002893916859104002108) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 684626310882066448) (lf 6509830173) (lf 6509830173)) (node (lf 11953940561512800755778) (lf 122605479125012) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15772246187) (lf 6272559594774731063308) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033385995) (lf 3162467) (lf 5033385995) (lf 5033385995)) (node (lf 1433647) (lf 9150666008041444212760) (lf 1433647) (lf 1433647)) (node (lf 16175079631) (lf 1004410478975811604) (lf 16175079631) (lf 16175079631)) (node (lf 68727597867109) (lf 7748371182666264117268) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10134659219) (lf 927848735286345744) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 1008905279020367912) (lf 134702591025317) (lf 134702591025317)) (node (lf 999919527894007962) (lf 945860936248999974) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 70926889558077) (lf 747687704271306788) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3959644171) (lf 13087801408) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150620029082) (lf 16912449612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 893029) (lf 1004418178241675324) (lf 893029) (lf 893029)) (node (lf 3285391) (lf 909828291207708714) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106501) (lf 3293509) (lf 909834883042984004) (lf 106501)) (node (lf 319523) (lf 98965710602256) (lf 319523) (lf 319523)) (node (lf 1035941177349128326) (lf 860278797688422412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 138554371817700) (lf 7748371178268217606156) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174817455) (lf 113260167282716) (lf 16174817455) (lf 16174817455)) (node (lf 12470512453668770955282) (lf 1098983322371915796) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298276040563618513076) (lf 9002776801278559600660) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182836931262867980292) (lf 89620398833688) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512784544503480342) (lf 123151745384488) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12839492374438441861148) (lf 1004418177033715754) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527037) (lf 846777896021753892) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537319477269) (lf 16107724912) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900736126696718364) (lf 864790089602433076) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1099008066820014244) (lf 945863686705791044) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522833) (lf 945849386410852394) (lf 3522833) (lf 3522833)))) (node (node (node (lf 882795696851353733) (lf 3440975) (lf 1062964968028864594) (lf 882795696851353733)) (node (lf 125355399856260) (lf 6862891440528599253016) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 1004413776973873164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 909828289194442764) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723143) (lf 3539321) (lf 5301723143) (lf 5301723143)) (node (lf 102816619602099) (lf 8265006121918684200988) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426781003799) (lf 891817740586237988) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 1062950677062189076) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 107212853280796) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 123157382692916) (lf 101717107974297) (lf 101717107974297)) (node (lf 12987084341976450695200) (lf 945860937054306354) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 891802892347424804) (lf 2105535) (lf 2105535))) (node (node (lf 103914386137229) (lf 107214598111286) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898681500) (lf 1135009369000837178) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 8121098343) (lf 122608834805830) (lf 8121098343) (lf 8121098343)) (node (lf 3440927) (lf 9002902918560800620594) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2751668231) (lf 3359067) (lf 2751668231) (lf 2751668231)) (node (lf 8486322024707295297670) (lf 10201169944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 747678908379611156) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896979) (lf 909804096717406220) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956877) (lf 734170311808974864) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299797) (lf 12885426216) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843353) (lf 1062972118612672548) (lf 1843353) (lf 1843353)) (node (lf 16980599003) (lf 9002902902068126203924) (lf 16980599003) (lf 16980599003))) (node (node (lf 1253401) (lf 13086851112) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 131954281152576) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 111063493705802) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 828760199111524390) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 119859854393420) (lf 1319055) (lf 1319055)) (node (lf 12953559225) (lf 1008926169741606984) (lf 12953559225) (lf 12953559225)) (node (lf 7449976939) (lf 115455097012306) (lf 7449976939) (lf 7449976939)) (node (lf 3440943) (lf 107764488306756) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335429) (lf 3326269) (lf 909830484996472892) (lf 1335429)) (node (lf 6509830161) (lf 85771570872336) (lf 6509830161) (lf 6509830161)) (node (lf 11953940561512599404548) (lf 122608700391487) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016824881924623630630988) (lf 7231790286609372577804) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 85766739132444) (lf 61026049777679) (lf 61026049777679)) (node (lf 16107962574) (lf 909808494965243924) (lf 16107962574) (lf 16107962574)) (node (lf 13724918087124272316468) (lf 6567788569145960087572) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013723795) (lf 1080971122617221136) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 1135009369000722472) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555817037) (lf 1062954526560845862) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329235005) (lf 7453250307880231714852) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 1597516) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026805) (lf 138553095848026) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 122608163717180) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 846770194608521258) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 909835982554611782) (lf 1409392645)) (node (lf 1368227) (lf 123154966773776) (lf 1368227) (lf 1368227)) (node (lf 4899528773) (lf 1004400582834143244) (lf 4899528773) (lf 4899528773)) (node (lf 7584211047) (lf 828753600296828940) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321394720907) (lf 3178869) (lf 86321394720907) (lf 86321394720907)) (node (lf 16107700398) (lf 138548935098396) (lf 16107700398) (lf 16107700398)) (node (lf 1728709) (lf 1004393987374891044) (lf 1728709) (lf 1728709)) (node (lf 8121147447) (lf 7305712375291212873748) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 963877532842246168) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 1135030259721961512) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 1062972119015325738) (lf 794719) (lf 794719)) (node (lf 1153060609606910140) (lf 1062950678135930916) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 33537050976269) (lf 16913031292) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665309) (lf 1135006070465953844) (lf 103916399665309) (lf 103916399665309)) (node (lf 843847) (lf 107758515617860) (lf 843847) (lf 843847)) (node (lf 3293461) (lf 1098979476094484530) (lf 3293461) (lf 3293461)))) (node (node (node (lf 319495) (lf 3162451) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 10200875032) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982089117834) (lf 105012756447244) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8657969261) (lf 1098979473544347660) (lf 8657969261) (lf 8657969261))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 1080949679992668188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 909817291058266148) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130745) (lf 7453331363877431509012) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838659603) (lf 981891931620196380) (lf 5838659603) (lf 5838659603)) (node (lf 136901614297241) (lf 12214403126) (lf 136901614297241) (lf 136901614297241)) (node (lf 843877) (lf 1062972119552196658) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 909817290856939556) (lf 2056383) (lf 2056383))) (node (node (lf 846764701413228684) (lf 1135014320695902262) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516151) (lf 1008911876090298432) (lf 516151) (lf 516151)) (node (lf 6912811049) (lf 1099000917913403462) (lf 6912811049) (lf 6912811049)) (node (lf 3178789) (lf 945853784457363506) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4899282961) (lf 3539291) (lf 4899282961) (lf 4899282961)) (node (lf 335909) (lf 138548666662936) (lf 335909) (lf 335909)) (node (lf 61028197556295) (lf 860285395295158292) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 8707809035685718540300) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187981) (lf 89619861667856) (lf 1187981) (lf 1187981)) (node (lf 101716973740181) (lf 14630469672) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398278219) (lf 860280998456541222) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 9002920916466635718676) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094462613) (lf 131954482479144) (lf 101715094462613) (lf 101715094462613)) (node (lf 67623924949019) (lf 13825065032) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925351) (lf 122609640865874) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 882806693175001126) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 981902379597906006) (lf 1269903) (lf 1269903)) (node (lf 17248559289) (lf 981897974504865868) (lf 17248559289) (lf 17248559289)) (node (lf 7449960491) (lf 1098993770618060882) (lf 7449960491) (lf 7449960491)) (node (lf 3162419) (lf 111063023190090) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 8707809062073997606972) (lf 1597575)) (node (lf 12953329821) (lf 9664004112) (lf 12953329821) (lf 12953329821)) (node (lf 47834057990151) (lf 122609640030271) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788191944845590604) (lf 8707529812508821061644) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 11745452199) (lf 1080949679992406044) (lf 11745452199) (lf 11745452199)) (node (lf 131956429406352) (lf 81370034987028) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980549875) (lf 8707610881700160389140) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161436819) (lf 107212584583192) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 1116998268757737512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133398229021) (lf 105015709876266) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 828760198977306660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 14362894422) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 136355548954736) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564517) (lf 1098983325056270396) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 7453367404769078444074) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 1098987168514932806) (lf 4630683653)) (node (lf 55528894308389) (lf 7084387473004291375120) (lf 55528894308389) (lf 55528894308389)) (node (lf 50033081294923) (lf 846753702135431180) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 6936777489418304241676) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174300680324) (lf 3309941) (lf 79174300680324) (lf 79174300680324)) (node (lf 16107700368) (lf 810733699934355484) (lf 16107700368) (lf 16107700368)) (node (lf 2007237) (lf 1004400584444756004) (lf 2007237) (lf 2007237)) (node (lf 16712130791) (lf 8707664924895688933396) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537345173) (lf 1135014318682636312) (lf 10537345173) (lf 10537345173)) (node (lf 135801968418983) (lf 11677532206) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 105015709941810) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 846766896073637924) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 981891932828155950) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472885) (lf 1135006070465986612) (lf 139101174472885) (lf 139101174472885)) (node (lf 7986798631) (lf 1062972120760156228) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 8707709977384637136946) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764917767) (lf 3293523) (lf 4764917767) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 981868287690604568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688581) (lf 1062972117002059788) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 8707709956493916209164) (lf 1974511) (lf 1974511))) (node (node (lf 11745222791) (lf 3359103) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834789) (lf 7896134290838605381660) (lf 33538661834789) (lf 33538661834789)) (node (lf 16577650839) (lf 1004418176631062564) (lf 16577650839) (lf 16577650839)) (node (lf 2056315) (lf 9002857866071852417044) (lf 2056315) (lf 2056315))) (node (node (lf 12282175639) (lf 1135014318951071772) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184537) (lf 113262180548666) (lf 136902151184537) (lf 136902151184537)) (node (lf 942183) (lf 1099000916571226162) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 8707809048879858073636) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778273) (lf 1116999922454822970) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 9150666030031676768320) (lf 1564855) (lf 1564855)) (node (lf 8121098281) (lf 111057050501194) (lf 8121098281) (lf 8121098281)) (node (lf 3309861) (lf 1098976173398655026) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083657146372) (lf 3318163) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 10994736874783047434250) (lf 864774696171208728) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12322920488879339913230) (lf 105015709696020) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662515) (lf 9003074034455920082956) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812111379) (lf 878297594512916496) (lf 1812111379) (lf 1812111379)) (node (lf 134702859460787) (lf 16912449576) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626072694859) (lf 105015709843494) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 1062930883168403476) (lf 2072701) (lf 2072701))) (node (node (lf 10805780629) (lf 13087653934) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648923) (lf 16643981384) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 129754720993375) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 9002857875967457067046) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564823) (lf 1008926176385433690) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 1008926169741606988) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 134148203970623) (lf 16040960235) (lf 16040960235)) (node (lf 3326259) (lf 129754720993372) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p28709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf741c9438d87ba0e321c5c3dd071509b611b826c84d308dc134426f846e09ba145c23905150b4e11d82d285af08ec16b44b5881612d2133c23704cd10c6203843089c7150c271434387be0d0a1a3c3df068d0b6e11d82da85ab08ec16a42d984760b62146c239051910ce2038432885f101c217442b880e10aa216c40708591166204845888b7102422d43f987b60fe228ac5410a2914462a085108a1f150428745138a82144a82fc40920bd1bae20386eaa29f169c86f5137847244da2c4c589229d43f62d590fc84a308d412841db8476076a853c3df214d463e08082cb220e04ba8c6c175110a1ef646587bc84d7172c13547cd8f9a07a28c5c03f082946260979187a23610528c2c5790d5d460e403886b911621aa401c8cb100546060cb81d0a2ff1a5c8bec41522f720bc45f51798202455a8bbc2a101360a228bac7b7117d45ce31186250b151bae03585cb0865037e11d86f10dd60b6a06dc0df01b600aa20ac3fd082945c600c8573049d45be2bd801f21d545b629b87730a9945ae3778734a2d315b41275167831207028b2c20f111a07043e4c8250f91458e10c9152a2c31bc41c645518a6e15428afc6450c86162a8aec3df02be0d0a8adc8851193232c46451198b5a44628acc7490ea21cc28abc3fd007e04b488d8414a2ab1ddc86c91490b15454e29b87730a9a43841f551519d3a38ec0db8f7ca29f15ec00f826c871f0f741c7514d83d607d40c2514ba28e086c0fa81d4a29317242e2875e859708cc1655147843606128a2c6f1071d43663bb90d8a2871dec1fc51418b4e093a3cec87f0f3944fe1ed8225077e0fe289ec0c9053916fe2df8671065215ac1308797112d0e461ee8390a2770f743788390a273065c0eb51378c1e028c14551358ec21a4438e51338b2617aa898c231010a09ea738c231010a0a02732ce651ce2399c2308e7a9ce33994738845f1cd144be21d8593082939c62328e659ce239bc2358e64a25b01240a6512b87ba19ec33f8392a253119c2319032a24f00ec20b5125846202441404253846a094a20bc599082d1e2623785990be60ff4118808500761e22417c87f105d09462d6804d04a1448e2d586aea243040c01e82f12132424409647b790fe1eda125c0450495094e0228252a23f168c39786aea23b0ff423681b9213a435488dc8310f7320643dc5119809a093a88bc5770af21bf288ac56f0ae21bf2833c5cb20cd444e3ab87530ea209941a581fd05551e161ed878504560fe2888c77b0e6d443e31d83d901920a6a1f4c76707d143f611a831721f944362cb80332169442e2cb87150c3d442683f87d6a20f1fdc3d85105a1da1dd43af5103880e15142a18432a2030aac04e80e308b143fe048827e8fef23443fb50fd8092094287dc11f09690cb61eb832ca1f31e6c41450dd87a64372135c23700d60a9c13550f78662419a87ac09908ad43ce0cc819508ad43c62a181650056064c10347ed91c21fb22a7c5370a9e06fc877c8830f8b23643e250ed8dda1bac2c540c58a362e1a060c0c100260312875c23704d543a604c8458a0cf08dc83350e78dde1cda872c18b0a09438e04c845aa1c32084444c88b1111437e022824ea1bb08641f650db8dd206441bc46f987ba1be486cc6430ebd10660258418a1af1a8439a41db8d12047c16b41d983b207ac0ed50bb8ad642ec30f50d585d2040409750d384e2434612290cf80fa43363ec879b91a61e6a865c0f7017d43264138414a18f1bc43af50c58eee1cc2861c8a30fb5430613b8244a17f1c4c238861ea17b20cc413440f87fa103a85dc8a111a2223a85cc7130d3142de1168039049142d611682ed049142ce1fe8416a16302ec0e281cb040d42be209861f215b20ac451c8c3114542ae2ba856f051142a617687e98e2a1a623c7c78f117a1a623c4c2810fd21e244138416a14f1b2c0b58346907f20fc4688826a14b194c24d50a381ee126a850c1b90165427e41f88d10fad42762ce803f082d426e081812ea133167c1788248a12f083c0f4854d0f9623844405095880619ac08184aea12704bc848c7dd0f6b22b43da508f907e23443d0508d8f7e222c466508b8dde1442841c0970175188620490828c3b18842ac861ca11317c4232861ea107183c05184588fcf1be41c64111812e0a7c144410f8222043c10347e3a1061f8a39dc5450c9e123239cc7390e8e1cea3cbc7970fcd20ee43f883aa10f234441f5085862e16ac83648338f1220ca841c8d1113142062f985f11e2d41fe46887e8a0fb0fbc1b5416182c2081a42ec78f10b941ee2db8424913716b4127478b8f16226a3fdc78f0ff520d63c58834a0f308d4186824aa0ef2104461885aa0eb08d41254845880a10623c9c793108941ce0c0814c849f08d4127507191a21f8a837c7f90fd7230c3f5506d846a094a3d6c5b90bd518c645887ac82cb05940b4802a8c5b18c42b7862ca0d705740ad802aa0d31bbc0cc8510a0cf01ac13648d59016238446a43eb87a60faa832c2f702260b5a831c1ed03ea075a830d0611fde118c7fb506188ce11b47f6505f832a066422d505d8812101482e901908de401a82ec46908c6403282dc33106c9091611682449c7f38fc71482e71cc13ece7d99059a0b20b8c1768f1ea0b33ce416f8fb69f673cbc7d982e71fd110461fe8410a0af00c401780331c19) (ReplayFast.packedGroup 6 0x168420a47c987421f2291ec1510d6e0cba91dc5190a4e2ac259ec5dd167948e60b584e2a46f1ad436a4b5982a2054c5ac52359cca238c817846f2091046608e8119040d48ce0eb9139032a0a2a1e9c213074a0f4a918c3dd032e081a917c197072148b618091dca457025c914c605051144f610c913ca44f065c8a25225844244e2457c893115d472e31d87c30fda472a911c43109191f463e880eca443015c130521f8c1a0a2a85cc20f2171484690881c0a43b054c0f4521b8586436a90cc11305a543962a690e50e39202640488dea42f12d42635215881610242875213832e07528dcd1b9109d21563e78854a4231f1c40847c983121b943e481c2a41f1ef43e547cd8f9a0702906c0570b72434a905c0af24131e9c41852078f1620a2902c7570e6d480e872854ca403207c1f651ff8b8e10c28fec4c50e7147ee2d5824ca15741d41268013215547e60638794a3ef219c44251f58c72032c3d4c7a908f947ce4388882a3e30fac0e187c7104147be8da8414a38b06248e251ed8326065401551c5874247128f5c19903ad47a6103833d05551f4631887d0909b21c442648af915e19628f3c193026e07528f2c7490ea21cda8f1c43f23c318fc23e46838d061d7a14dc63f0535477e10f9138a3bb012483651db8bd647663c587d8a3af19b444751d5a0be12328e9c03b016547463c387d70491473e064863b0f5d47361d383d28f531ea407651cb84ea0fa28e4c3a722a5471e0c491c58dca0dea8e1c605050d05862a18160a3830fac38f881d917a20728dfc13b026600aa8dec853112d46ee44a91b990ce135a459c8b30cb1466e3b8919aa36f091c8dac7e1106146ce0fe8184a3631ba421f8504a35f034423f5153841a149c8a945158df61452897c639225d46b602180bca337466c46ec8b50cb11f363e287cc8f931c7c3e488dca357057c1a451a98b4e09328d3c1990a2546962e58430a347062c29086e30a094686861861ea33f086c09f81d2a33b068437d8512a33708343b883eaa33308648cbc77307d6465641091559112154289ec77307d544be065847ca253103c8bd869aa24f02640615121838643be877854c916b208c45a48b3916615423dfc7bf104122ce44488b28f53212c3d4511d8c7e0a72880c85d105943fe3718502a1cb22f444150d9917a1c7a86bc82f0fa543564498880a1a71e443e950c983d2225a3d7c0ed0cb21ebc45a50bf8b3a45fa461c6e3118542e63b285270a9942d638e85970e3d42c611b9154a15f167486450a9808642c284bc537212d42661fe90ae8b7f08bc2df454f841e153a83dc409220123ae01990d291d3165c85c48e78b3e42a2472c597217d238e234912891c311bc89348d9806a44ba46bc6ed21b10fa61ec913c87a70f4c1f448d3845a448220bc3fd082d234601f911c919717f487f48c38a724392458c3ff20f5222e01e909890ff167c85a4875807e4352412c77521ad044611c8110848308b412043ed87a60fb214dc3d9053509f6118827c850308c4140428384620a0a13fc23104fd114e200845288430ffc210442787fe109a197c3d7065d0986117826084bb08bc12e425f845e097a14ec3d90539113e200844e86570f5c195429987b20a62123c22d048d090e116824284f708c413d4249845a0922166c23305990b2611982c887cf0f4c1f343e587a60f92209c3fd082512b620184ac88470ffc211442587fe1092254c403095112ae20184aa8a0b14e4282447d8a7a11f23e7c8250f9d208e4128822902720944094809904a20223fac8250fe91f0641287c08f5f20943d741e9911607a23e3c88b0f8d214e44588529033222c43a47bf91161efa007c819001d205e40c88168fc320643f047a790321e9a3cfc8190f3d1ffe40c87fe8f2321fc3c847a590fe1e9242fc87f10bd214645888508fe322c43f848679196219a45ec8d911ad21c646c887090932364424480d91b22032449c8e111251e56470879490df2384437486391c2218a425c8e11095202e470880a9003238440048ad915a22f243ec8ad10f92056456881490f7230c43d4841918621023d1c8c30f4519064698640911f2344447478791a21e1a42bc8d110ad1d16473874491bf23ac3a248ab91c61d1244bc8e90e89225647287449127237c3a24641915619022b5c8930ad52246448856a911f223c2b547d5912e15aa3e9c8950ad507a63e981e88fa31f440f447cf8faa07a23e5c7cf03d11e563e581e8801f1e5400747918f22003a3c6c78d001d1e1e3c3800e86f30f541bc437b87aa0dea281c5390a05134629d84d089ab14ec26a44d38a76134a26bc53b09ad11ee29e847a88ff14f423f444d88021132228c40108a1112e200844a895f100c257454d8a6e15322a5c5370a9545de11c9176a2db08648b6516187ba4582845c5412115450e1ed9142a28b0f748a2513f86b244fa87bc5cb21ed092e11a824aa1bb1dcc86e51258bfa4492879c40921e543d620490f4a1f71a2487d50e38812438a84ec3fd2139464e2cd90b6a1b70f5486d50e9881243a220cc4050831464602388448fcf0f743f35079809241e2155c3e10555093611a824c891b1514246428584720a12144c23905110a1e11c82868a1b1504286445d8812117222bc40908ad11562048454a0cb08ec832434587be0d121a4c3df06910d2e1ef834a8727)) (q (ReplayFast.packedGroup 6 0x4b7469c804107fa0b142dc827307be0f6c02b843b11b220c4414879f0fc21e2c03f8241226605bc16e86cf06ca31fa69cd2dd1a7237de02082c504e609043ef882f1bcf0ff446c4d39a5ba010416285b904e6047c1ee83df07c20b7417882d305aa03ec01086670afe19fc1468c611a7237dc12283fd058a08bc3eb8857111e12bc2f985fd09ea381c67d8de6a5bb0b041ee83df25ba0b7490c8bc705e2322a96ec11f1b5e100c62182c50b7209cc11783dd07be0f8496e82d324320b5407d80211916199c2bf803d051a090469187d710ae223c25785f30bfa13d46dd8cfb1b514b7616282730486310c96e8cf71b754b861ee83e10c0a19c296ec7dd115a4b7496fcdc105f2359296ec11f1b5e19ac6b282f311ce360a3d5c7d90f161f7c3ce807d00fe17ac064821102a21adc076832d10061eaa472c5f311c94b6e27b8450a5b3430c30d52d78166148484452d587c20f6c15d52d38b5a437a968c5b70bd14b3e38c8c6ca59b073c06151698202040c65e811f19b530be01a841521f201f2162cc2f22d20b12965c83b0fa54b264138414a58f1e3c41c52a7814e1e1a8b4c3df07c2099c00883df07c245a413448698aee18ba162d2a7058a16542c98cc8858b4a9c617886905894b1640187ca90d30f841ed8663056d21464288868a58715b42bb862a8bcf1e2c2f352c187ba0f7c08982daa57f054c91b908da11a05d28dac05900fd42962bf86ae9b4701046894d4987ba0f7c1f08da304cd344e8f78246858b0f741ef83e1058a344c6a48da3803a0b6c2bc82689a930f7c1f082669a27344c6a28d49197a355402082770f5209125e3c3dd07be37049488d448ce3025c14642c7810a02ba162cd1307ba0f7c1f0867104ee099c1348cc9199e33ac028801b0aee16c401a843b051a32e41628cd508b211d44588833104e46d420742c58be60ff411983dd07be11840488413104e223c3c382c7058a2f1a338cd130ce2368c667843b1833010444ed1ef048919c61e88c191992304c675889d0ce2335244ec0350b6e10e402c83ff046611842f88413104e20c44148833111e1e7c95f4671806a304c2db843900b20ffc11983d1258632e42f990a5113a1f4c2f485eb0cee19d433887690caa225c43591b50826209c41888330f3e109c922807ea36b11ac67150a5806a10e441784148f5300d421c87df105e103c23784610f5130662db843900b20ffc689875d04060f4401991b5183236ec12292c10fbe1f64691879d0f164b0c03e85e9091a42928dac03307fe46d446c47a98b6e10e402c87d70fbe1f64419879d0f1622c403f807d0bd2084406586550f514b0e1ee83e10c1e028c14652c18b6e016411985f3048a1f5c3ef87d91066223c3ce92bf8f1622c421386770cea19c403f85e90bd618e49228769257b21ac44b52bb80660b9c12052a7985e4a9c1f083df0ada09a295cd1d90bd14ade2f9888ea56b004442252b38bfa113a69fc6cf06ca34fa958c57708b145568aa8806a54f30bc9538844a55f040c33584aca55b12b4955c85d1071476e2ca91db048143368668244a55314f406881e8a54f0f7c1f0801104cd4a7e23a90a581ce4292933c4af10be1f7a68bc7910fbd344e1ef83e11a0f172c035826e99f7180c8714c6d8b3609248619088985f30bc6838cfb098231b265ac01b017930be6898cb508d611b468b8c2f19ef0f841ed866301ee0aea65accf7196a01042d0926705ba49be85988311a371f841244d0f810e1f7c3d280b29a07120431044218b6e108267fc087016533ee6898cf7196a08b467f8d1b111633fc68d8cfb19ee32d42cf8d0f007a499c16e87df0fba1edc456929e99ff343c67b8cb5007a499c16e8d030fbe1edc09781bb19fd340e67b8cb5007a49bc67b8cb524ce0b741244cff9a060c2c67f529f825e1a6437f929ea543069495052a5836e04ba94fc1a507ba0f6c0dd83cb1a0533ee336929f19f5343e08181011a1e33ec08fc3dd07be047c34482daa547180c31352a18dfe0f2a94fc3dd07be199c33582db023e343a94ec8a30c311fd63fa88dea53716ac127529987ba0f849425297850e0a142b78013049d33de67f9267060e0c3c17a830d1a06346c67d8c6d252e30bc67b91191a0d33de0db866d0202499c16e83fd10ea1ec43da87f7105a0b34470836f1a2e4a5467b529787c20f6c07b82b4a52b0f741f091c2a527073c1e252918cfe0b52947c5a704a54a3604280b2a51717cc73847a38f461f6a944c3df07b60604943c6d906c9460e8c19248a50b025c1425283887216dc940c059084d49fe01e9091825a4244123527d886a16dc899523f808248fa93dc677021a12b293bd277048d49e612492778d2e49d645687dca4e70f741ef927185aa0b4c2b8801520d949be2d084bf1a0d49b63368696a4d71cbc1e35269a306135a933d26707be0f6c67f84f106c1499e1ef83db06c633fa932c18106c1498e1ea86e511252eb655e8bb707422eb2930c041081e46d68da82448d071a1c341471f8dca1c7a92fc03d048149762d49190a4b703448f0525980fe4334123525780ae00d403f90f90821495610a925382ea1ef44428550a4a3068437d8510a1cb1d94872524f81a60354015524d83121b941bc524b8d920d2a924c6bb02b20cba923c527038549160a986b509a9490e3f087d4a4830b043458320a47f) (ReplayFast.packedGroup 6 0x6ec7004aa7858a0f741ef83e11886321494c8aa718e5310e33685a100820f7c1ed8101188609243ef87dd0f6e22b4096869702de1b3c1b28d609887040433685a10082310c1244c61987216840208c35184630f46308101049219b4621c7d70fbe1f743fb87b70ff322b43d5c2cd10ea0e8434c455984fa0bf408f855918860f741ed87ab05ba49ac3fc47ab8b42010465e87df105e42cc3d58ca10fd6117c5d48c948f57010465e87df0f6e0f741ed8ca919e206943d583c499e304bc08184b91a9d32f62d08cb980820922654c1010b4201043eb87df10ae1edc417812f2166322e25c8d751af2319e28f8c288ab30bf413e811f0ab10f461e886d48ab31564621cdf7187332e463b82f11ab51fe63fc8ca905ca35523fcc5a100821fe485988310fc230e23fcc7eb05ca319a3f5cca108d632a22acc30b07ba0f7c1ed83c70d420d8a13ec2fd023e0f741ef83db1a8a310c645803d05ca04046b2827d0ab209243ef87b7025e04b40d2816f0fd6370418583c90d420d923f5c03d023e351408082e5049219b465e455987ba0f6c2cf859b1b8236ec185926a84fb35141628c8b19e2359408082e5007a360c67b82490ab2156c2cd8dbb25c2348c1b7925f059a095c3fc87eb04f933de6a28c8b02020b9401e87df0f6e04b40b783df07b60d841b486a7064133c61628271007a0b940808ceb1b8212e46d78db50cee0b2c3fe87fb0f6e217c3ee812f1852091c0dd84f70b36360c6d48ba91b7533ae2cf866d048e0b2c664c7f70fad331610691f0998303dc0604cbd87ba0f6c3ef87dd0f6e22b409792a10d3132e617382e5195d2ea63978ba8985304346144c398b42010461c82c498cf168402082c51aa211ac85988310fc230e61398244985319dc2574bd3a552225a12dc4610be2187a12cc2c5045e0f741f0825b04b21f543c385ed01060a325e8c00b05992ea62d186030c5d2e961cd8b4287a3208c46742fd823e32f46648c2907a20bf45e88c67198a0b8416283dd07be0f8494c8cb9154f0dbc5d28aa717512f4608f8cc918520f4417e8cc1197a30e466282e3251233c2564cbd117a6146c5644c3987ba0f44662811f197a332461482fd253232e41b783df17520b141f08b05974a2a9e12b8b0485fb32f45538c6718720bf2671c8ad114930e6660831119e2167416e8cc518720dbc33682cd0fee22dc34c871719c52a9e65e81f103f2048419081d5154d335616687ff0fa9304e10983ec97571db41f64aa7998a4a6465c836f07ba0f6c5538b5b0d5a0e9c5b243d1823e32f46648cc118520f741ed83d117564a4c6334bab87a230a40808c13117e3354678866d05d22eaa66ac03f02020f741ef83db078e0f1466a81a510621ee4094816f06c1304e01f83dd07b61edc4178c1319e20f1c66ac72f19c633ac667c46b082d304e1ee83db10ea06941e243d198520f741ed82dd06120c2c6338cf1020200fc3368bab117e1edc09781a507a20f2a5d5c59d007e0f741ed86990dfe0f2c0d2812f19c61ed4474882d19d61054859845f17550f46678866d0b3a00fc08082dd072a0ff46148c13058a1d5c3a783d10dfe1a6494c88b7117e230465c87f70f6e20bc16582cd025e04b420a90b302a20dcc104805b0f2a1f0c0e1845f0e622eae66a80990c06116421b8481199d016e117808900b6003a55cc3dd07be0f6c5d48bab07322ae266dc4f7095d30e608684bb19b51eae35683ca823f0f741ef87ab187230a408f8cf10cfe0b6c5e3c0150042432a08fc7ab187230a408f82fda53232e208fc7ab023e30e466d866b178e30a46b582dd19920bf49608c6707ba0f7c16d801501f6008401f8d6f1a3e33ac67d84f5095e21843dc8cf69a3f1eac08f8c3919b619ac5e38c291ad60b7466482fd2582319c1ee83df05b6005407d80211a3e23a46714d6f99b619ac66a85fd1ade00fc3da8cf69adf0ff4162822f0b7215aa68fc03f117e1edc67bc12f18ff069406146718f0e1ec217ec2fd19d6047c2bf8cdb0cd60b741fe86710d321bfc69c4671916e19c465c875703f231fc2fe8cd50a2233ea63fc2c5045e16e444742fd8afe19c465c811f19b619ac16e83fd058a08bc2f98c7f000a45a463382fd198a1c5434c8d1f116e22ec417888f114642cc2e0861908c2333c3298cd501ee120424d4c7f8afe19c465c85f3023e336c33582dd19ee319c17e8cc50e2a1a6468f88bb10be228c2578c7f221533de2bf811f19b619ac16e8cf7117e35bc34c4cf78cd633da6b7c71319c535ae08f83dd07be486416a867f098d347e1fe82c5045e16e43e94cf790be20bc257909d18ff13d423090e319a930e61ee83df24e233dc7038bc7023e0b1411782dd05f60bd46be8d6518fe35d461c8d6107fa19ac08192990fd2347c45b88bf0be6215c447882f095a16c42e0909d099235ac230842b090235ba62bc1bb18ad35f617a8d8107ba0f7c33f830305a933de67b92731af933de67b8c3924e70bd493952e9a0e2097a703c3dd07be0c0490c4bc78b221eac2c982c119922f1c1818dc08f570b043d585a10b3e381a973c015004202fa972c01b017d4b8e0d280c0a5bf008405e52dd8a7612b2703d2df178d1fa633587e89a7315c42bf862e8ce30f741f086708f570b0416283dd07be09cc2dc92dd008234e490c82dd04821f5c8388057087609843d5825e9a73))) (q (q (ReplayFast.packedGroup 6 0x41d2943c03b098236e293ec5a7245948ee2a185450b7216dc85bcd150dd6373a5c9c0510a8615142164ab1814a07cc0fd84c3194a32640e98467010e49f465690b7156212f46478593007636bc41388310f4e02cc0de929319112ac665280a503e607ec0e98c9d09ee14fc2a08ab1172606f491d8c890e5e2e5a85bc08708ce0b749438857254231ac2ca8039216e1f7c3d2882f016642cc0de8c8f191212f417f8c9d253e31ea950d28710ae0c0c63d929f09723272943c2dd010e119c3d087d7216e31ac18a8c89037a02cc01d9286a16f165485b529f89ee30a2949c72f10ae421c1e684b9193a13dc68f8c290bfa31ec1be8c74a4fb021c233858f0be24a4c64e84bd191e00ec8598827106220ac84387a7114649f422852938be2100468f9087104e2384943c4bf191d0c1633f8113060a0b6293ec08725ad49ce9469209082d49c62a0854521e9471e3358d93213521de29f854501ee1262439c85d0f19204e09084c68a0705bc6fb405b8cda1ee42ce83fd05d221d408086990d2e08240c58d61059a0b2c29085030742054443988771006204c3e7923d00b6471a605c53f0a8614d42a08545181630240ac9245019e49ae43387caa44b054c10a8765231a15328f8c4610be2216c42e8841105a11440018416a38317c423284f708951e3e3c7882c90d315b443451a58b4a46425dccbbb157e146c5dc517588c642ca8b4c5430a82151422b8455004244b62bf84b4a25715042a280a30c1e1172883c67f05b1431e39884710e262b7283ec4cd099611e423b90c8819f033406787869c0f16ac1294e0187de0df41e34df78d9e13ca6f6c5430a8236326e0c5430a821514215842d0aee006c22e4dbba1fa1cc26d7c46d216536a61a583669b3f1ab439a4d93a2ea1a6214dc0d10535344e29f8545092d207640e871c988310b42158c37802215b442247f9822a12d233ec43b0b2619f462087f91a26309c01f841510621ee461b8c5b037604bc1758d9e986f150c2a080fb020604046298c370d1212d2689c7f91b5e19f4620843b0b2607cc0fd84c30976316c0eb8c6518a61c5c3358d13082a20c4416879f115a36a434c82ed05c630b461b81132259344e3fc80411b2630b23fcc67d188210ec2c98d13008230b43fc8c3a9a2730ec16e8daf0cfa310421d85930ff2344c6164daf8cfa310421d8593187636bc16e87f9185a01046dd8c2706220bdc6328c370cda105441688ad0d321c5c62d4dbb98821fe461680411b760be4632841510621f8443f4dbb98821fe4616804105ba30dc080841518b620c40dd87b9025d1fe616e830d061e0bd46138c65186e00fc3368101082a209c418882d0fee1ee43fc4daf84ee367e8d48c2c9b1b102c87d467d8cfa30ec6bc8277185935e62d38d75860e093233ecd751b1a10ec2c98413104e20c441488570fc21e2c6bc86cf1b3e30ec33e82dd060e36ba33ecc270cfa31948d48c2d1b6b0bc4123467d83e607ec2a085450e5e447c2bf867d0cfe316c0e98c53186e30a427b8c4f08ba028c89583cc9b5f091c6164d9f9b3e0c2461d4d9f887636342c9841310521e2c6bc86cf10621e7c6d4907d1875312e6cf8c4a9b53150c2a2816f236a01fc62580571b3f1bac6184d938b4e47726c6c041007e30b46138d838b4e0c4c8ee4d759b0235d462d4d818a8215146bec60308a935e62c985430a8a49f462586eb186216e421d85ea9aeb117c2368c4e8e431d943904d6f8d6a054c3b683ed103e219c21c84d69ad71bec0d0839094f70e9c1d08a7a9acb1d9c37191c09ac319d437282cc9aab148c36a915b0a99354603591a49a9f0ee48a24d458eee431a6a0d107059934fe90385e89a63018412f4d238cc618b268fc08708ce4b6a67bc565095d33c684991929993215c3d84cbd9852217c3fe4ca9a55612a2650c3ef078d325617781b72135322e377850c990b18143174c778c0a18aa639c6630c55319e17581b721260922630c60308b1315e307845a988717c42348ab9187a4a7c30d4c3d810e11a40574183830605ec1034ab9810e17c455c4c398b6e10e402c8424986b0bbc3f481b7117e1edc84d4c23866209b25d3c6f10e652c162dc9220957716dc21c85ea957311a42274aa788de104a3f5c6cb247115662b7856d090210bc17ec01b08b109f61dd922484b3043416f82cd1992092208fc2fd023e09f402085a10ab22a9c12c8c35184630f4172810104921f7c3db8c57025d096655d825905be0b946424259957616840208259190a092408087d70fbe215c3db882f025e42cc25c8d8d18ce364a12ccabb0b4201041ef83db04921f5c3ef88570f6e20bc859825915721fac080812f025a05bc9438c8a8fd70b141ee83e1253231cc1b78b0484b301042d082490fbe20bc85987b70fae41fc3f08abb04b24a64639836f224a32543ab81f90972144467d87ea84b31ab43fb83fd07c20f6c080812f037612e46f68677059a0b2c1b783a1073234c412c8ba6957716840208c771a820bac12487df0f6e310c6784ab983e207e455c4aa78b4201041908c3918c22a9c6ad82490fbe1f743db88ad15752ae60ea8ab8957732846a08c771576310e0dd8d509577350463b81f103f20f6c0988c4303aa2aea621c16f07be0f6c1cd8c4299430f745a04c439a7e1a6a553c5a100822a9c6578d9f020209243ef87b7025e) (ReplayFast.packedGroup 6 0x32b420f8cef097637d48958d37094e159c05285410a8a11542f6856f159236fc01d92c9080608c44478677245a355a564d12b1bfa34dc3aa874d0a7e07cc0fd854121fa0944705873106260c041c88d9d03ae355c1b7871715912b7e2628e0a956319ac34b441f80be2ac456f841f195a159c5fb91691be9159e2a185450b7216dc2b34bf7981e165411685410a8a2fdc2f68454981f00e46074bf7880641fc4478e710cee19ac1b68d57060a382a253cdc11ba610d42608dbe883f2b7c042805f0072165411685f317ee21542538c9d1b82324c20f8471194923ae02b88ea894f45a402f441f8806150c2a08545170e2e0c5c284a7083e12948694bf795be017c01c85950a8215148b4845708aa006c2bb910317ee1b9c2f9853f0a8a1f7c3ed87a511460b1c950861a97ef17cc01c8595045a11c42378bf7098a381491d8df10cd6100c60ed2430dcd2fde01c8595045a369c7008db307fe2fdc607c7d70dcd2fde2f9907f111e4a2c33b866b06da351c1828dc497db075c0a64b9d973a146c5cb4adf80be44ac63a912b0072165411685410a8a34cc8b4845708aa34bc00d85ed0aee100c8818d290b6e2b7c3eb87df111e20bc3358daf1a7a13146934adf80721b9a558cd8100bd27ce089814c9173421c55c47c18876103a3c9c5b900ae09d412f46e78b2a43022fac5950489159e6e986eb1a311526024831320e913ee302828a89a317f444744798b7216dc23bccb70dd6334a0eec2190ee60fb4870916c836b4824209415787de0afa0aac5a50a86151495a842c80bf02942a181f303f614d42a28ab103ba329464c8c0f03a632cc200808708ce164423b8c8f007636bc4138831105241c4843879f0f4e1e2c42a805f08a2159c2fa85f902ae324c3758c7100ae10ec5f582750f0e44cc03f826102aa1b4436987c102e9055e6598ca5191e164401d8daf104e421c2338087014a07cc0fd81d300be11442f88cad0bf217d42b38565089a10042a18541086a11e40da8bed0b2200ec6d78827083e055c3c341b58946131a0abc1570b2200ec6d7882d10fa22b460785430a6a150464e840b21f631ec08481b50d6a1a4c34b871705ce1b9a0dac4d510da219c3e78895036a1524296405f90aa164401d8daf105a22b441388330802303c2a185350a8213dc27d8c9d081643ec63d82330cda1e4c36886d3111e17d4223889710d622e426884d5086a017c21248b98a7e150c2a28c070a362b7a42ac5430a8a16e42db8c710dd6324a3c9c66d0d261a5c389871705ce32b4373cc89190235e4635463d95b2146c5f9447788ce150c2a08545096e327427b847719262fe45fb841d17c511de2a1854518810776260928715621d543a684bb0f260ff42c9803b08da077423b8ddd1bd619ac8598827093e223c116823319b2353493e87311bca1c4c4f9449f8a8615142dc85b71a1a1bac6e3447788da00ec2c983fd0976150c29a8545010e127c60f8df9087623643738827106220a44199071210e1e7c3d3878b08a2113c5f584fb0c7a11dc6e586eb1a2216e402b8b0504be495c2f585e90d6e18ec0a886d309f911de2db805908ee22e4213449f88da00ec68f883f216507769438ab10f2612ec2ae81dd1bba37e404385f10bea17e46fa84bb0a7e151442a80e70cc6127a45cc5eb00fe1b4436992bd2489215623686e70076164c85988310f4e2fac21d88290f16307c29a80ad037a06b46c78d8319be09dc9608c2f0da21b4c02a90c88dcf10ec2c9805301d230bc31ec27719be41e46bb41dd8aca4a1c558879308da00ec2c985352166209c41888570f4e22e460e8deb08760774257800b0012041c08586e70c7a2fac42a80e9185e09dc66c90791ae5215642a847c97d711b401d81b501d602b2373c5410a8a2faa0eec43b183a11b401d8593216620a43c5882720e220cc2ae85430a6a151437384f903ba30e46e386eb1a1a015c13a8b0504be495c2f58c2f0bd21adc31d81510da64b8607480eb2191077621d8c1d08da14d4970863d0dce11b401d8593216620b445685650a321a4c36886d31126225c44092eb03ba1542975c85308f94b8629f8be48f831f0446f52db8ed24afa960c59308764bba45ccab1250e1e4c23684f70a8210ec5f147938a7e150c6d688b90d9e4b02006c4f70802347c421879310ba1f4c00684ae9c03150c2a285b90b6e305e68486eb1b4d22e66e284bb1b6619ac2c88467010e305c29a92db25c2351c9758ccd045a4bb42ae85fd1a4e380445c878b25df09dc2f54e018d261a5c37f871705ba361c7008d68a5db13dc33585910802347c4218793115a21743e98693095212bc2d985b50b6e1c0c386815723754bae04384670b224b846a384f70cd6100460b853525d612a4257800d02ae4bb468f88430f2622b43e986930b6616d42db87030e1a46ea976c5f124fa36fa975c85b10ae210445b84510d2617c438b8dbf1b06361a970c4f70cd64a7c42d8857108222dc22886930d2e17c438b82e71b7e361c6c18ccca5b74b6c21c8da6a5b712ec6d984f70a8615042a286eb1a1209d457b52d788024a7c0868872a58313cc0c08d6889fb13f427d90c89baf150c2a28d1d0dd6375a3fcc5430a821fe2955c11305b14a1e6f08ab1010e381494384c11b72118c2c890b310621e9c29f85450932039c05752a181ce194c24e52938092)) (q (ReplayFast.packedGroup 6 0x49d4123479b8f361eca5cbcd890dd6341246fc8a30c2d22666a586eb19f9217e2dc85b705ed1f4e2a185451a221bac6e5467d8a7e15145e0851b247515a62a1854508551346564805f040a0b7417b84a71a16362419883ef24c9129e02185430a8a1bac8818d0500364b3217bc5430a8a35b43758d0084bb09dc95d42058a861514625410b80be150c2a282050b7216dc62582050b72129c2db8dd70b6a16cc2af85610b6215746078ac90a82010c67d849f04ba042c0e7867d1a16440c168c01b0185042e2ca822d05ee37b43aa81fb0a6a0e4490c8331182a34446858cf91a0a440c04882ed00a209dc12180330fae1f7c3ee879120fe1e7445681070216449413f807f00fa0dc406482110f9e237c369869684bb010c2dc85b71bae16c42ca86050ad2025c685828b22060df40288d0504ee0bb401982470fbe1e7403e80e7017d0816607859515920bdc0898ded094e017c3aa874d0a8208146328df9008633ec6f58b971a3a09cc268814d039e381439a84f70fa6181404b922b05160a3c1689065064a097483888990bd2194c31642d18ae20b4431482af06c11f4e6f68df9080608b43aa81fb1a7a0e442fe82d90cce223c3e987d710be091400284ae89a309cc2a08cfb1bd637b46fc84030b2a08b40b7803300ae01fc3cc907104be2c14147832520ca48ac33384d11a792e5e2a08cfb1bd637b46fc84030086165411682f702261d540fd8255066215a46eb9065243234f41c886670bfa073c447814d0f3205bc13b803323690816102867d95920cc483285710afe31ca2b4c33120ca15fc0884205959206041024447a0e21e62102cac905ee08145648569094e111c33e45699592017c2b4467d82261d543a681fb008605340e783910e6a34e416c44479592044c0f981fb0c0a48ac143828906fa004c5f64205981e2b2417b81131bda129c02f875b0eaa08143a68541055644ac2238c311a223434021814d039e345439a8d0509ee0bb438b8bc4888f0a3c6078ac9094e017c22385698cfa1304623444784e60bdc0898ded0eaa1d34021814d039e1cd422385690cce19ac8328325098209746d99071008242ba223c2730b2a111c5cb84011786365c6c784f70982361c02090af20e2215c12f8009095d2f0e17687170982368c6dc4b979bc21c5c6c54447888e362c26082ed1b5a1a64020917c888f08b42a0844705da365c6c784f7172d111e20085410a8a1a645e28bc3116e111c4474c0f959237b4253831300be1d543a68541185a33d466f8cfb19b211e46078605012e0a2c1be8cc719ce1cd427b8717172d11e62a1854508f1303e2a08cfb19b232ec2fe82310b2237b466f866b0806010c17b81130faa1e5c60781cf20e5303e17b81130eaa07ec1c8921905b20c941988579196e303c13a8260981f0144030910319a5302604b82889807130c564483d8f3e20f2600c05724b1129e564805f094e127629f85450cc612725fbc6ff0c592b2602f8877184d1fe62a0854501321172383c0972195127607b849c862f08c42c792b686271d543a683170e0e36ec383831700be1fe483c831318b6317c38990fd18c90c4e024874d03e6421456483f90626382c70287191b410c4e5fb87130e2e317c1898d9c97ef316c6fe87151b2e0c4e18981cf079d2b26189824a8ff31c1c02f90791af641e461d8ac917ee1fe46bb927109ee35ca3fcc7f9029215c48ee4bf78a822e5a3dfc1750f7e0faa383c31700be1d543a6853f03e607ec2a08545184e32b465280450e0e32cc398871321ea32642328c011806146c56e81d519020c1c83a4b9d81ee420a564c53f0a822e7455b470780be309c20fc04525350c5e02f8317229e309a18bc41f062e4a3c253c67d098a311a20fc74d1b061d5439a8d228603043433b8cd480bf017c6c08300879b06f405943018602107c635805f225631d42538ca508e202940f981fb03a617cc42a858f0e0e32cc25c84bf193a323c01d843b15921e2484c867706da1bfc38c8c7b19120c0c1e6470788e217cc1188adf0e26323c25b8c9d08061c1a180c4a7083e017c180912b1976339c5fb84c119992fde23885f3010a163c1fe803b15be33d425d8cdf11c21e24413883110560db442b87a711460c14059861f197e14846144301894e0c0402f4567a40e44ca180c4c10b1e44ac2b383011a66349c1fe84bb1a5e238441688ad17ee19ac3494bf7a25643f469e47119a521bac67c46938e261a4a180c4c109761c4418084c31b890c0626084bb0e222fdc2c78ac90cce130c6fc86770f12357c1b6811306020b625fbc5b90b6e130c6eb4ac987fa17cc1188ac88e2317cc118858f0e220ff456f923b1be219ac564d0d711c11c462f982310b1e36cc70087111b71159e260858f225612ec26185671a4e36cc7008db91b8a08c42f98711880611c438987078cd642ea2b3d12b087a10ec2b390791a41159e237803b17ee2b242f9808508de00ec2c7853f0a6a15042a290990ace104c38887070d66209c418882b20fe1e9c451928b04fe4a34163861b07aa148429380c90caa30248de91e09593381421d831715912fde237803b09762b7c6f8843b0cd6159a56fc3fd11ca42b44704ac98be61b3c2c790990ace1bfc33391228acf17cc118858f07fa104c413882b111e228c2e7861a894f32b425385930b222b7c6df44a780be) (ReplayFast.packedGroup 6 0x345443b8c3103a606e468a8d1d0eaa1d3429f8545092e198c8638d18840b016c25b8d090b2606c421a84b71a12150c2a0840b21f633f4102853f09723474174866d22ae140c8bf42058a86150408181011a22363467e41b1807e01041898cb682ab08b4445910911950446133829f0721020641d87de80b7016c2c88dd70b2612fc2b4405b8222055418980310a86151402d85ad009a02046eb84b70fa60bdc0d886eb1a2a06a42af830720d906c66e7867d03530bbc2eb4081897e016e04087d3097215142a181b10dd615a41fe88d9105a22b44188827087604440aa83130062016c68a40818ad204440aa8313094e0cac04082050352375a102c11102aa16ac2b483fd11b215142a181b10dd620c43dc843b062600c429f8d1504ba08140b784f2865704440aa832b060604448fd81548657128c088815510260c4a0d8c56907fa236441688ad1062209c21d811102aa0c4c018832b00b6373a0d4c3fd11b2209c42b87f708760ba48ab81710ba9016e6eb87b90fee15a41fe84a702422f0c2a185350a82131c20584a321f611e4040823305d221d48bf91570d320b2c0d481b100b6149c605432b9a1615a41fe88d910621ee4413843b02220554189803100aa16ac25c87d304ba373c10282f7061e41b4009832b02de0d9c19880808657215c2a08545046619dc94f888f1b8e17b422e4205894e455c09482dd0372094c102425d8db20bda0aac5430a8a11da088c4d31592044425d87d28223134c02f8205159200cc2ca822d00aa100c2c48dd70cd605546858111111e1f5c124825d05da0cac040857909a104462f687f90222371a0aac5891bae19ac20184d31592017c10280430b2a08b402a87550e9a150c2a085450dd618f467d8d0d02aa223c2f685fd19f2025c14586890fbe20bc46c85690b4a18bc06183bb0e691a26019859504920974176808106fa157a0aac82711b205542b4463d8b12375c335840309a6017c10280330b2a08b402a8d19183a16c62f685f10ff234322c4c40309a62b242c484c50ad1162601988d910621f8437345698a86151460b44d3894e00cc13b85950a8615142b482470fae1f7c3ee87f710ae1edc41788ad212204bc2d882f702e21bac2c480810baa1f4c31e84d319d612e46eb463d8a8625c446c84b71b4d134e8c184d28bab19dc16584ad24921aec93445898a8a150c3758ded06621f4c2c4840311b2369c25f8dd708f21a6425785211b9d129e0818101094e1f4c34480808b63342c20382770066165412387dd115a14fc2a1909105ee05bc27986cf0db2375c23c86968ad30b7417882eb05ca375c17b80810db237b43e984030abe0fbc2b085630fbe20bc46c84bf1a11158e01986e68ac30cc41b1455f8a8615145cb4557a572091a27cc03d18cd129e2a1854101f6040c25a87d2893f1cbc31444798a861504335866d0fa643ec04041118bfa0444694432b85ce020417b833120c9033619882d7003a308a02ac0cd05ba16dc2dc85b110be01546eb832b00be0c4c564820508f2060402182e705da0204089814d039e129c6c4432b8b6e16e402a8dd710be033416e85b105e20ba423c80810656004483a432ba206308c68540818a86151444c40558b6e16e41958e01087600d45e185b50aae157c2b085630a8614d42a284c310aa12e420a923b0fa6209c0818857095a12bc27b84f9093e44ac02a817302e2135c43687cf00a61e1c044871080ab02042dc85b709721f4c91d855f10be130c42a81030656380421d80350aae10544138857095e13e425688310f3e1ee436c8bc30b6a14fc29a81290a3601542ea8a8c810316e42db84b90fa648ec2af885f09862154081832b1c0210ec01a8557082a209c42b84af09f212b4418879f0f721b645e185b50a7e14d40b78129034a01542ea863c80ab020403f820b00aa014c93584d6865716dc2dc82f7100e16c42b485b70b720cac25f8dd6865703342db82ef05e219f423c40cd819a3804195880789822b22195c5b70b720cac6eb80cd1c022f0c2da85b30aae157c29a8031100e11e412487d70fbe1f7442b87b7115a2c0c25b87d29607040c256812d095e1a5c34c81530da61b8c8dd48078b6e16e40668e01096e1f4c2dc85b710be033470085b10ad219f41958dd70aae175c91d467d9b120c1c12845d783761c5c8e3432b819a12fc70040cd978200fc2db85b910be2f0c2da85570abe15842b185b10a8614d42a2832b1bae10ec20a88271062215c3dc85d70dd6440c028880719fa37b417c87d3020612bc2569157025e1e1c0c5815309ae05cc33e80cd24d5175e5e0803f0aae217c2db85b90656375c21d8415104e1fdc2da855f0b62342c2eb88071a9619fc17c82d7003a09b2403c03f082a209c42b87f70202455c1658171065e201c25c886b0fa6135c25645d7864a0cc46a5810105950cae21d8bc1007e175c23c85b70b72217c2da85b30aae157c2d885430a8a45fc36985d5065610ac685432b807e105441688ad0d3245fc5e185430a6a15143758b0d112a200c5e28d4b06560bd41988b02978b00fc20a88270fee0404165923d22ad2c362a285430dd615043718705161a0c1c6c44bc38a86151460d86eb1829175e2ab855f0bad2f062db85b90aae157c1898ac908f2130c0208dd70baf175c8bf84150baa46da2ebc5570abe174c2eb92768f67)))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc2a84807900e33aa698c1e508fd34be8aa923c9a5310ec21c8f449a4f0104859410f821e05b2690d20f02e9347608d82069a331c6438a90009a2b118420b4d118066158c21c8059219d3436327849a9a174ba43eb4d0987761cda682d29d0fb534062e08d3086ff046c1bf4cfd807233f416340b1807202c467ec7a3048933e621c8eec99ef427c2284cf583c20702678c80311b133be033826c99d73d4c74582e91e4902d605a8f591e96117c7b14cdf80d643aa185c30b0db20daa65cc0671971336e02b8c748fc716e43c987e30bd1336603484dd08610dfe1bf82d899ab085435b81510ed6154444287bd1006232466a44478062111a66ac8d902ea0ba436a4cd38ec21a4436a4ccd8d6e05448644cc78db216ba661c76b197f08542a84cb5802232d265dc461081d32260218c8899730cdc1364cb7812a07240614cb3896e1faa656c3830515327621c8f5099332d5430a8b46992b044c16b4c93821e0532647c6e921a932260e792df0299320608c84b4816b02d47a484651e8d02d6230846b1ead02c605a8003016131d601a8c7498f7435c84e4c7580fa2d9687c840e96b7456c2a8439796b60e941cb8b6496b72d6c1cf8b7298e3025c05f4c35900230d2338c671025d31ae01a843b088f015c3c9844700f9319e24190e898cb0a3c3c94c538cda04041664c4b9a7e104a61dc12f0167002c059432b82020caa61ac8c50da930c600d8288985f0ff4857430188060c02616c23325ad096633b8258985300e46784c278b3242621e6c08507991a4e2cb86928fd30bbc3f44c1f85ce33aa60ec59718691ea62cc87a89837083c9234c1787c241ea3fcc11b0ff119f6107867c982b16541244c1180720912607c03b22e908162c9820498170f746a24c03806e32525f6c03b1b5d096e2cc825a97870f649544bc181a2478a5cbc191236124de2d089368d131b2c3444b0584ea2c12586c3a124990c461889288960708348e648e187fa2382465c2311195222e116888a959304841894a8d8ef644fa4b8c54120d124de02084128f83164c3e045b18b4216c249ac0850be609fa46cc6b70659233e0cc8510913b01a4216489983ea07b40e9485f8b8610ba42ac065040d035610e80d5040d20ee2dc825e900f201c17382e51ddd201e75b82f11f9d1fe60fd81f90fa71a0c16c47118a8a036410346eb842605d2373c237080e172c8764689897248e233ec51b0a9919ce49a89370b1518f643d885a8baf175c2358461202d175e8058465200d1756065863908fd16c6020926e8b5b025c14545898e961d4c3984569843e0fe22afc20f038111e63b59236865719b41654205886a462a088c10319b5042e17c82d680b7300c25f811100b636fc2d18479199a165425c8db3040a040c01e810b188e319c6c3872f0656129c16e82e51ad2351c36c84d38cfe1aba253c03d2126091a085c111097e016c24e8dbe80b7044423c84bf199a165411684b91b660814085805b07fe01546018103007a09143eb84a71a4e157c62392711b5a0244269455f822212fc02a805b07fe042c1028479199a165460184a71a4e00f425c8db3048a1f5c081822d010a134e02c8786894f00f425c8db3048a1f7c3db87d7045a44ac6d685f1111e199c33b8d47007a12e46d98103094e361c175812f037636e2253c2ff06fa0b541988d6888f312fc088825d1ad10cae0dc8db8840b044419585ab097e08146b4432b822212fc13b8ccc8363446c0974111865621dc02d84350b2611e425386d909862b2401f8103082a20c43dc81110616134c1b5816f025247ec13b81b089a7129c1f78110836330b40dc8ce68223129c2618ac9007e016c21a8593082a20c43f087b906561b6443b810b0222134c11e81b11971134e081803f04ba30b466381b12549129e195887700b610d42c98c3b00be00dc081841510621ee42538cc30b5613446b181b7025e0b7412644d18b560c5412644a784ee11e224fc5a30c0a127a23cc4790082016c21a8593113911e643b805b086a164c2538c2d18760c4c187803f082a209c418882910661e7c3c58478894f0cac02d84a7086a01542c9805f006e1054414878b0bd617a43b4882710ae421c41981030d16016461c8427185e18e491b80cb119a35ec42982f708f9129e02d843500aa164c02f8037082a20a43c585eb0bd21da4418879f104e215c419832b02061a2c29a825d1822016461c91b5084e30bc31c817102e6132c91b80cb118a233c3e788930a0219cc257447980aa17ac2f4876902421a2c29f81f303f601648da842702e648dc466888903a6154454e8127161d0cae43b805b086a164c25c868b00aa314c02f8037082a209c418882910661e7c3c58d77065617ac2f4876900b246d4213924508ef48dc43188c4865712e412e827719bd09762d58205861e0932088c2f9022106c60d88cbf05d6350a0d8c2e505c2331a088c75503f619fc198856105ae0b541f7801d0221042e1028ac900be30c41898cb7097634442ca822d00b60ffc02a825d1a3a19ac68084c11a1210d40d88415104e215c4478d150bda16c43fc8d191a1a042c94f8cfc84bb300c102cd1500b6097468484350362164c20a88310f4e081468885410a8a0cac68684571b0243d40418d19186211c4850432b8a8213dc22f8be285ef13dc67b8d1e84bb04840f981fb097e) (ReplayFast.packedGroup 6 0x46ba8ddc3c30e7146e600b8023017d3a2674482f105ce3ad28dbd1a50982074a7cec4391f3946c60c08806a35f172c2175109a21209221c2c385243d3a2674482e91e45469e34182d4a337167c93c5195831248448e246859dfe3b9c22f8ef48d031a14340875ea31b0bc425351838b4a211233dc46d0f8119e633d86790ebd4476068911c8abf0e9c2af46bd8d7e1af42c5517f8c0a16b28bec77f06b645a28bac3572355423e61e908f157134e60a98d38a2d30ef42b44e258eea1cc2280c63f07b214e440f88211036219c5e188930a021352703ce0d05d2389208fc1d3014a047a18ac3151c0d427684e8d8d0a6145962ce88750cda364a2e3c46f24e504ee2e3875e826704ec09983e101b6081c0ca91be962317745885155846e0aaa429c06508590a7631f925b10a60a723fac53d07b218fc3fa829ca28b057c0c2513f8c76224a89ac2ab05752e9609f81d4826318e409849919322264c0154b4196822e945aa51238c161152890c3bd06b215a2881c6a10e7143ee3568738865f08643b9832ea19b1db446ec219065d214e42987f282631dc446e83e6825704c4002812a9a2f345c1204a9387362a4a58aca9516420e8458a47e98b2e1fa260ec0371839196e32d90cc9b830c0c6e050f98c7e46ba60ac033182912ce37984b2a1df1bbc8d34cdf8b96337a633c60718cd43461dd922689fb14e427e507d8a7a41f26aac7611aa9431e1f091e890bf121c42f50bb8ed6153283dd0ad081d363643d882a9673434471445c58cbe171258fc1bd153309dc86348b584ee41ea2e2c5c51b191a8e5b381dd16f519662ca843900b241a2319c2772175152e10a854a8b8b1d4c3a58a99116a1a8c86785c50c220e541e18d8b0b4e3c2457886330cb2083458ecb1f0bba2c7232ccaa10bba2a7a319c63315f6438432c83e4916b22d43a9874b1533362c3558734951f2bbc8cc8af8916b0efc1e185c50c220adc327849709de18cc1ca88b5153213b403c85e30bc22a3a54cc4ed072a18cc3ac90851672292c54a8aa1153235be1098d6e967343bc59c8b1d14c22ccc1068d6ea1df466c870c5dd163d22d65be8b6723362aaa32cc8b50cb1435604892b2a1a33cec2318f3c96db2bbc0ee8af895672acc5b650cf844e0efc8a150cd8b4a362a863c2751c4541ee13a8f0e8b8b171483d82a7044e0ada860c5a1008247ba857d0af06d142fe13a8f0ca17709d478850b1864642be19883209e1309dc13a8f08a14317148754d9f877e367a84fc5b904e6476a84cc035217d31ae13a8c6aa0e709c483950938cda1a6255acab516dd42463358698a11b09dc13a8f0aa10b0da41798d62a1072c648cc8b28a0f70a9c15b8269077e0d348a14f0584ea09dc782507380ae41a601990cf048d3d4e01f90be95033d4c5b34a5394a62a027a9caab07322d726bbcd7709e522ce3b7821511652a066e38a80956b3d4c55a455f8316146c2af4cfd8b2a33f2832c77107d920162d09260865f465486e4299865e201414c4b618ede22ca559cb6115651a8e3a587590d461b727a9c39916c52d861cc8b60833b45840ce91448cb31dc432c4a539b8e084c1068a529e8b168c2694b5b8ed62d6c23c4a4594322912241c607090611520f0c8d903c20de2795c199233d399610b8f2a91c7399491a88e308e211b48184f2b815214948904f2580c20982221c4431a2d28fe0a481d8943704840ba4a199432286c1d08a3e9d6f185438f48d591aa4712402c7f1100928661cd83a714313a2e10c85509c1704f48a34daf859e36bc1c74e01885201b26fcd0cd00fd2b1e1cf8ac69a3b10d49684bc180722f023adc75d0eb6045c68e4df58eda0faa6f5c4631dcd377674982e91e55375e33f82d69ba70b9c75f4dcb80664342570c5250a2e2b826e3c219041e08545284dc58f52158a5e5c5c308552b3e0a9815117952a065408209159d370633f91229b77025404982069a631ad420e8d3109ad182630482889b67027c1034daf83ea0d1a168c01105a1235646a871e9a5f053c1a54c8f8a6e323c33e4c1b8a4e43bc60d4447842a1dac0a884471a5d153e292854e9b4f264c4c8858a8ca315e42bf86509b43054435b8d7287a71d743a9875b0eb2457c858823904760f4a6cbc347068a059c875419d833a0a2267ac765024e149c67a4cf199e21f2a5accb59212d0f4e6cb834a87a30f4c34883d08e7f1d8439f4d9d824206fa39fc20f0e7d365e0fa83929b1f17fc3144d8d8d5a162239fc3a90e7d33d6104854d110a220c3de87c519ea05d239fc5270d221cfc2a64d8b8bfe18aa6c4c033219e158a554c019004a030a467c3a9155112ce25988ce9b0f102c203899f0fd6261a6bdc9211246162a4d9c9b11366162a4d3c9a5134e162a5e0c59b04892e5e2ee85e315f51cfe4428883119222f436a873f226921365cb884d17811aee0c4855e88ff03440ac841d0d7611fa6bcc103094d35de25b84e29ae7423436a4d6d86fa0a1a6b4c0a915550396010801d01c9152e8c6854a9ac705ac1a5472184121d8429392030e41201e21c8806888f111c9294d5fa2ca15326abc3550db920f602c9283107a01f26a6c3b5077e0b62404c3d70d762024924447fa37211fa6a5c1531a79351e1678d4e9a8b0b3c6a78d4383ea0d2a69fc15111b134f620e8d398d6a135a463c8bd118d34de10a8d2e99d7)) (q (ReplayFast.packedGroup 6 0x36e62b985810c5536ce6dc8db2a57718544cb52b9867209b24fcc4090816062c0c489a30a2a262a4e9c9d30fd627e295bc1eb07f14ad62c285730b0215ec4d952b38c6622d438c908ca3b3087c1e09142940f47644c74a039406281a958c94b0fd62552501c51b14054aa6204840b19154a9e31c8b60a3b34a248ec495992b2148429389fe92b3256428c8956a54b009400c80bea54702a40e152a1839e131a94fc149098d4a761d0871ea513193c203840901c61232943c1f503da075293ec4070812191c24652718332485239dc0e30e75499e10d813d03a9436e0c4820f0ed619f444288811106232440587c521b607041749236a4cb064c09a81d4a4c3087c1de81d4a3e7086c9184e838b4618aa170c2e105da36ca170c2e11d2a0b8c74142e185c20bbc79648d5874223528c3c48118c145d626c84c6a2af0d4c8ae4e898a0e131a313ce890c4d17fe2ff86010ebd30662d08c18a14b15bc8524f4b8b2a164c2c78f4a974f1dec5d35155807e104a895c66d059944462c985b9189542de0d380ff025d2f461b78bd10501368e2d08da2836300fc23681b10825214635a81530c72032c23e885109a93f5e0af8cee9e9b461c0954a119e9a3f5c50f807914213f5e03b8fcd80ea295a7a6caf1146601cc5364d638d96358a2b3c43b0ace1f02313c6271e993b7e1129144995332a49414d699ad228ca75bc4811139128e23784a308e23f1a702c481235d028e051860f051137f604e848508ad128e251847109823af2614c559090221140088013256210ba251c47108d2128c0098c291bfa2112614c4711852378625f8fde985311c402c91191e5230a46f044a3896e128c2388fd68947128c02c911908e212fc7ef8c291e51128e2388fcd094615bc422801108e211a42bb842f09023f42251c4710946378625b8fd68947128c08184bf223237826fecfd10ab23f32614c103080600dc11682f1111630a495387d69bc311a42388fd11e523f7c7eb845b0cd6222c27a92669b9f11d461c4db985ce0bb41788eb29b6736cc17282eb1f8136ce76f82df1d81360636191749aa705449628d3e838706241d081c29a671dfc9324d1184ee344263fcc7f10e9339e34182da998b16845f64ca587ae05443e74c5b8ece062c2908cc49863145c21f85058a9a47cc2824c218de2444260fc7631d6d2e4e13482670aee30c20f0c39f03c124c6142809b1b650b26336836f059124be498892f00550b2e08682ca9593043460f47a38c06116a087c10f040d189e11e8e891f960b947744535807209243d180aa897b16042b98626893b15b4218447f84724552189c6c3068d023e2cd92d9178101862dc85e880bf18fc23f405b8be6187a02ac4bd1b7210ec25e8db900be339c189803f00aa164c1fe8415011e209c030805b1c0a4a1c24e8de12256360469983171bf9018625e8db90a821514030808308ae378424ec46308c21272030c4bd1b72017c6738313007e49f41fe822f0f0e2e4c0308dce811f12f46dc859300be339c189803f0826209c93e83fd194a023c6f0912b24e234cc62d8503846202143c3408f994a12f46dc859300be339c189803f0826209c838927d00aa0ff461085350a06016c117827524ae097c3c38c7502e205cc0648087011e1f42281ce0500be339c18984bd1592140c1748d528a073814943882d115a017c673831324fa12f46dc85930a7e150c8ab85030d2d12f602f911919cd017e43b8c5b007212f4702859f00be378413b82450fbe20bc85b8db9241710ec20a50b78a82151422a84570ade424600988449be3482c207405f897a38142cf8c5b04ee021c2008ca5007208b412287d70f0e49f402f44bd897a32962a1854500ae016485b44bd98b612f46f88de108c632926f8cd811bfa11bc652c4bf1b7112f662d90911bc244ac69980851bda36e425e8df108063292848cc5b0802021c6f68db9194b424493e8ca4a12300e411687918f221f7c2b14ded8b4210ec13b9260994b13146524d539aa637b426347b38b3e1ecc848449d98b612746fe527d8206040493e52878cda19ac93ecd531bda37c293cc66b095d49de2d292a2a3b30abc24d4d0b8b2a09dc2b191d915752316685824483c30b0c35b86e503c2231466941e19002202c0f052758a4e083c8725273833208840ea487181921f420cfc87110c9066e0cf819aa4df478c6d8526b8b46189a934c1a10df60e3a932c35f044a0fe20cdc19b00551bde0fe84e28a2b068428a46f38de61bdc2c54bff89622ffa92cc59f0e2e0bb4848524d8b3a2fb2924c29f19bd491e8f781b91086490e43e852ca477222c6725239807647bc41f8412a46b19743af522d8a7a14e404885fd08a546768ce85aca3c347dc8f09202a44f481c6d8521f8132486602180bea423026405f520f884220cc61751ef8a7a14e48f75209851e0ae2664ccc92135481e33585390a7612a2901c5390a6e480a880c5390a7619ac8808416a4071c4c2955101a20212a28fbc53d0a7217c422544218a7a14ec21051ef810e113231ec1b923c618f429651e9837214b28f1c5390a76040c25551e1a10e21e28eec8332505063683f808d050206343c342cb8cee0b2a8edc5f108a146fe017807c99d733ac8fb84d699e31c542cb8618853b034414e40fd81fe03f40808cf0a37b0f7c361875e98af028c62b51af80d6) (ReplayFast.packedGroup 6 0x24cc27292710ce624e4497855f883a10fc28e90368a9b123c2a6807513c5153616e84050812102c03a894f24e205244f384c713c210fc28e902f00e63fdc6d1830f1ead0c0e49f8a0d13da1774505849500ea246a0e1c997034a070a146c5850ae616042bd89a6838715cc2c08405081218bc55488e2837f1014204840b037e26dc14683030386145426381210abe16c20e1c997060626dc14681bf038647244c741c38a4e1d94107854d11061f140e181210dc2262a0e1c3e3140e149c3b2820f0a9a220c45e88811096070c1ca89f9131625fc2de8c1b253a307c47e8469135e124c92d899a8387149c3b2820f0a9a220c45e87c5110a200c0e189df0e3645c4191471b87c6281c4de834d139a25a412b923c83870e840e1929d0c2241722d8c5270eca083c2a688850f7a101c2058175244a05442d846e18742459a2ddc86124f5157e2c285730b0215ec4d987650a4e062c107854d11061f142af8a070dc6263c2dd85bd841e1534446853712fe0f640649097194a054c6c345bb8b7623f415989ae8b771d942a688890a6e25fc1ec863b0a0a225a181c9b7051a06fc014801f004a006449e892f0a4e1d94107854d11061f14202840908160c0c47892a3015224ac28a8939031636742634303860624cc2498479925a177449d43038a4e1d94107854d110622f43e2888110de212c204840b118624e428a892b0742070c94e8c1f08d224ec92d82b112490a3649192b5051a1ef44428cc2851b06fc203840b051a1fac180c54709e50a3610a84050816131c090814902ea05444a541eb8d6e34fc89586d4837f06fc506893f0d160a3446681ea851b222466141eb8ed6101c20586d508f21adc4eb41bf851a06fc50391c9128906fe0df828d0eca1a2c2a38409081607ac286895f0606263c6e3916d110a220c44688c9117a208c180895d14020e9c38e4301a39a0c0436a43038816102428687650d1614dc18183950b761d243c185bd127a24e448e892512761b8c33e83a107b218ec44088930d6a1adc37089288b7b1e0c1ca840b081214343b285370b0a15cc2c0857b042a153444085bd074226cc10a854d110a23243c1874908f21b5435b86e10e1327542ee89ce8dc3101c20587eb069a36bc4ed45bd92ba251c4ab895b06020f64371913e8b772514345830312460e543b283a1034e16f40b885bb11f2259406483d9212d16ee2dd807311fd16f60128581044e0fe4144898b05f20e322ddc3d902e2425c06380c901a22464487927d0bbe245a0f5c54703d648544af89230b0a15cc2c0857b13661d9434582150a9a221446486d50a0b1ad435b8d868603101c20586b50d6e4ac20f5c7530dbe1d443b28537080e1024205818703ea07dc271848d03d6149c48e895d128e25544a9821507b2054c35a850483d7101c3a9840903ee12343a8840b03ea138c0f581870e8e1b7c34583010b76263c8b683a7110a25744aa88c908f116ee1ca876507f20d344dd85850ae616042bd89451af64b145ac45058c7e2f4a181c4050812102c18086df0dca1b8c370850d13ba28044ab893907621c84091900b202e40748f884ae851b06fc345830324e204843b285850ae600942c0857b003235ec4d182150dc615348728883072a22f40ec871b257602fc4cb89af092608744cd81d5087e061c28241bf837e05241464303a4e20c0a2d8c9f70fd62742146d2710d160b744d1828d0a320c3c76643038a32148c4f7428d8eca16142b98581080a15ec2048d7b1346085437185190a9a3b947798e91110616c445e84610e3506fe345854705ba102c26181bf072a0bfc146895f1df23af408683010dc632f46b04301a4ea439410a891c851b1d9420384090816485428681f50ea21b7c27192751ae506fe3b28547080e102420581bf1dae3b546418ed91db6149c4ac891d242a143410a818703ea07dc3a886df0ea6138c246895520fa254a0dfc7650d16151c16e840508124be44af8ee51de606fc1b6828d123a255c10a86e30a9a220c45e871b08c22542146c4071dd6102477984051dca102c77c87650d1614dc107854d1102220c45e828d0e361b8c4d1428d993e0b7438485f10b3211842d88e9106063af411983010b7616f444941bf880a151c4af8ee50eca1a2c01285811b8224ac4a689dd042a062c1d3867d140e220c14687c5117a3aac0df878925e53706204854712be3bcc2028ee50eca1a2c012858107420e6c48e895d140e085485d828d11063aac45e836f25e63af42308dc10b623a4297cc765080e10242058515242a14340fa875109c64be41d08d73923a25746b98954a5f31d944ef892b13b635ce35a8153042a35ca97bc3a718b54bd606c848ca5e71c6c37286e313b94bc63b7863925e2225a18cc4632035050e0a1835906314bc6444867c918710fc461471d8dc61d9c38e52ef9faa39242318fcaa5db07ec3af52eb8cc60afa892c6c3068941be1b782cd20de4492607d087104e303a974c19707154b7e007884708a547461168039010e474296cc0330b364b6412252d78be2118430d4cbb8b3232ea966c5a104893c962cc8b65a0f6186a4fecb6500fd17062e08f2493af275c3f589fca58b266c068897e92f325ec4b3873f12f126ee1eb83d913754af628b884c8def1bdc2464a03842e03b225ec6630979257e4ac8a0312bd281e50382ad131d))) (q (q (ReplayFast.packedGroup 6 0x4aa42b980250b0200640f289a3132e18ac0e1851713364a2493e897f018e07dc1ec80bf080e102c8cf8945015227e484b8e75099a39aa0f2c40508124a944718996805300a40c8819d8b0a15cc2c0857b09de269a014c191037e0794866876b0322088c35a81bf2552281c4c780290bb214140ce89c7129227044dc8205191d06760ce89448a0b04fc282419d9316268c1ce851b21b500a62c280290b020ed40ce914306a60b5a282c3c108f703dc0ec41e58ed64aa42a68a8d0b8a263c74588851102219c42583d10a1a157c2828953129e10fc69e841d03ca11ea2afc9e70bc625ca286c9e10bc625ba282c18b0ed63a2c440884b110a219c10c8029003e009400c850518621d0469889908a0b17144cd83d1880e102497a419183221432115c76b0cf906462af81bf2552101420581530a0a1ab40c88957041208ac3dd8720845706fc954855f0322255c104850502a614ec400886304560f444fa9289137e0f643ca8187031227746a38d4f13a20b0446c43d182a64aa469e89e6845706fc0c885050992031c27986ad255215cc203840913ce352c4fa848f091a362c2c441918b9e14142af81bf0dd61eec3de881f032218fc3b68c1283230f445d583d110021ab40a9853b09924aa4014801f004a10142058a07131e0f6c3bd83bf0e3a14fc1158785098e1cd41a686f11376068c38d810f032247e2375c1bf0a0a1ab40a9855f080a102c37583d10e43286c263471d922a01cc4ba46eb837e14143568153080a102c31f88130dd518fe0df86ad0ae616044c783bf056618ac39c45cf8a8e173a2ecc3d507b226f22e3c591258e22c2282c5050b8e173e26484f28abf14140df854d124e06fc2a6855f1392171e4e18075120612542ee89ca8abf054c202840b0ed608545ad92530d16204a2a6c40508161ab494f45058a0a14362c285730b0215ec6bd450582a61ad4282898f0eda084c28692010f7a23240ba82ef0da91436109876d080a102c1f587bf103e0484464850d0da9141616e81bf0b0a00a4282821f0782157c0ea928703b2065c16c83c123b20f8c5038025003215342e391e48abf06fc28283c1004a006426187390abe171e6dc82b3017d157e0df82dd0a0a130c1f18a070ef60f0439a86f10b0a00a416c875123b2418c2a6d16f1b5114160df85050a9a08244a2454d82a60b7400c8029029a0f8c50380250b020a240ba87bb10c6491469c92a90a9a25144d1851f132d15362db857300320b7483683fb080a10247728ef31d223aac21a8593045a01042fe8415104e223c25289a28a1b1a2c2634505824e25121e8c209042223d20dfc1bf136d0f261d992e8840b18ec31f89cb092627120dfc1bf040a0f241e8898e897b16142b985810af6101c20586b50d6e19cc3f5892887a31d9c2c285730b0215ec4c18923136614141e843c9837e08142c285730d5e00a4202801908160f240a684c6879300942c083e3140e0a240df8573003241b42c286af0052087c1e484bd07f21d1c91782d91f66260a25ec3c90ae606fc012858107c6281c14481a50b0a1abc2a684bd0b0a15cc2c084050af6260c4d986911fe63e44801850d1cad0f261f783c88a9b101420592a0879349c40df83c90b0a15cc35785810af6102420589831366268c3489021203613dc812450d8076171a1e4c9830a1a263c0128581140e0a241ca8585005200641d4839f128a262c10f8197245e075c1c587470eaa0b5c2b48333246203bc05f42058ae600640df906d0b0a1abc102850d131e260c1d48945027e0f242af450d874a260a1e4c3950ae60064836858500520d4c16b92b505c21762102c5cf040a263c50381bf0b0a15cc35784ef003241b438e854d0ae600648368409081645bc95a91ab1e121d444b389750a1a1a441e4454d803e15ec1378f090a991c762b9801920da1614014801f0af6101c1a9818104de0b5c95a871d100e27a439f894e8e3b259c370c3ef2119173e102898f037e16142b986af003241b4014813f0abe0d4c16b92b50b9e17664e185e312cd173e2b9801920da101c40389928abf263c50385850052007c2bd84071dbe09bc16b8f0912ce201c4b6454d928225e44ba43c992e625043719274840b0f8c0df85850ae61abc277801920da00a4204840b040a145493882d9079215347d9840508160604263454d9392454c4a442058b0a15cc0df86af080a102c102895f027e131a102d163140a27244ff82050d221c744638cd2837f06fc277854d13da153450685e312f51536146854d12c649c40df85cf140214642af81dd131d157e89087830abd173e2f18029003e009400c89908a9b15344a2455f93d61784504454d837e0a344b191c9131e0d64503916f22e23c220e1c475093106fe0df81c305190c0e3c19168840b101c20586b50d6e274a0e1c1c30606153427282050dc22572102c58107f610142038409081649c40a484c724d626bc2af89eb11da27944f389e10a3a1854342903d2066413c82485cf0bb20814252844121ad157e3c48615080a1c842af90328e43101c2af87208f1317744f8455f8a3a157a390c43520791b864a785dd12b516f64fd85dd13c916c61db92128abf1774500454d880e1024247854d092a23d4485890f24e21394489890d0abe24422a6c48f0b0a00a400f8573004a16042bd8019080e10242a6891d125a) (ReplayFast.packedGroup 6 0xa5214cc79510360f9214ac77921cd0a4e15880e706890a36146829307322632149c23b0472009c8b0828d0a9a2762146c027047608e48b08581051a009c54685870aea160c2be8d7a851b01cc03a896a829b0a644d2814d0a6e250c107823b0472009c8b0898903120ac41ec82350b0215341b78371131a2a342bd892113621dac146834d130a1adc2058d53052a2252146c027047608d418d414d934a14dc4a1820f047608e401391611312062414c82b107b208d411b847f1e163c841498291029a26ac3b78327130a173c146414d847608e40139161131208d47908375056208dc7858291052605344c28505131a0acc2c288fb12c2176e03989208a0b14dc15883d9047608dc3b9913d1042206c0f485db112505360a682b088ff26944a1823708fe18fc28282b31efa26ac4b080270a36268437788250bd514164a1898d0a0a265223fc47f0c7f09cc4b0447f802e008c05d88fb128608dc71c838d8152265214dd20905610a6614d82990566258447d823b0472009c8b085870aea160c2be847f00e616045468d7a8533258414d823b0472009c8b082b1051e0ae44d582270c76450c14c858108fd0a6601382b1151a15ec1a6892113620a644c2429b847608e4013916105620a3c4c689a5056a0adc2a6877307ce206c3f6829a868b0a3c15d429984ae054435b829886371ab418d423f85620a3c15a4027871a009a0a1c2b1051e125415b40278286009c158828f131a26d44b08989134a1d9c1cd8219227a208440d87ed051a0ad411f8329a23a0ca211fc0e70fda0ac411f829b85360ca62498998847f08ec11b82b104ae26146b1899d134a14dc2c382350aea160c2be829324c61ac435a834b068a26cc0af832906a224841b989811e4208fc03c88ea8bb71ac4697439f84362e921c6c02705620a3c146849505690ca615883d9047608dc12b8291130a358c6c0899d124214ec90e428d85620a3c15b4143936a08ec11c838b032e250c0138143074e26320a1c2b10bb6050c0a6c25712c1050e11b82351e1608ec7b882391ed20e2c0cb838d0dbe088c1b68027131a26844a18521041a316c1468d6500720b9c2cf91092515009e158823b004e08dc11c8017073e18fc4b089b504ae0ca41e4838d12861d1c3258143130205bc1d48127029a3a6a194c39f056218fc4b08257047608dc4c4864b065226041618f708c9725842bd85ea8bb7176c4c2463f930a0e7c2e7c9610b9e17ae2ef89b08b9f08ec11b85ce873f0e7c15989aa8bb708ec11b8239071a0e2c3a88d428bb307b41fc45d7843e47aa2e7c3552249161611d823722ad11fe11a823704723da41388f1482870ac42c3823b046a15d42c182370afa26d46bd82251a66050c1fc89b10d5e26041a98691130a095c7ba8f7f05be3c4a1cfc5870aea160c2be89b5073e258403b8da6873f23dc484847f02860e7c2c245bd8b0a25821cfc23b047224041cf83a9120e0f244794585846a08dc3708f08828708ec11a81428af708ec11a835b0af516064c08989073a250a194c981136a0e7c4c4432786ea0c9c19490c88af71a9c18d454d92860e644c4447f80ee01e447742b192fa11fc4ca82b10a9a46e42c1802308b215d400b88450cc6238a2b9c1fd0555157e276813f06d51536158847f09350ac62c1847f0046116415880f70b0615d431580170a9911fe071864f08fd153642288e28a8715d42c18c728a1b409479f82e71f7914162929162899b136c21842238342088a25ec64b055511f611081d288f30d348b444478ea21d241d892b7071d102e35b81510f7a200c46481751a7e1b540909240881313646a84407871e0e2c3068c08880b2fd456a852117dd0fee2dc859504e617aa1e8c6bf0b990a363b3881d07cd09be1d28adc844708ec11c86fb072508162ce841484071dbc92a41eb88723faa00cc0191246258c03c899283cb198c250401989e200620e1c7530e6906fe1d98568833b00d44fe41918d1e1a3463d418fa0c2394a07ec7510e69031e1088da0804b175c80c900d08be408a00fc21320c9006695a801909d2064200cc025051a00640df86ff080e102c0c887eb003e079406380e7092606744c38cc3110a2324401876b080a101c20586b719aa34fc36a85db087210ec3368699205222dc42b927a818f330c44288c91006223410a8777080e102c3f5876b0a6e1bfc10281511a6e335492a822f00ae00c424c8d3f080e102c3f5854307f64a2493e8647038626ec06382030ebe1ac465286d501fa19b42c88699116e1fdc3c3818f03d508164e780751209079649685e3123d06764968cc31102212c3b5892d139e278c0a88d3724aa09d40188447107a43e200fc19d140e007c15c41c3880e102420587510ea61bda0cec191004a0a34203840b0fd61dac2028e8b110a23240ce868b098e048423c8219080e102c3f5876b24a60544384419d8daa1adc384401f804a0a343b5801f11ba263a00fc01f080e102c0c887eb004a0a343b58537037e4aa4202857b0ef60ab48b8826f13760674784836707de1ab42a685c5098e1cd41e881210ea21b7c271814f24aa24e425e893b12664bc448e419d92da17744bb41918032267a014c74108f9009600c85850ae616042bd84ef09ca27943398025092a01d44884025803213942de40198322067401488fd0ed600a40df819109de)) (q (ReplayFast.packedGroup 6 0x15430e481380aa469a404c055192517fe02a85fe900301548f9410f80aa043a0c1c05503051f4e02a89308f8f015467347bd80aa1f4a099c05502651e2602a8dba8d030154340467980aa19e23b3c0552379035602a80d48d070154341475f80aa48c208cc05502311d5602a90c68e9b0154854474180aa235a390c05522910a6602a82988df3015437c471d80aa1d7a103c055040d1c6e02a868119011c2602a858b085d1bee0058005015d135601c80371d09129625286b909a903160db853480ab031402a46f388761bca37bc7d90f164b42379c2771b451bae019827118011af62ce86bc8dc319ac18b46df860e092a36ac46f10091afe36783668d7b0ba48bc42f7a10e215c17b46b187820afa0d8c1b903611abe896845c8d4b146454d4659807e3d32208c03f025e446c208464b8072466a2ded1db001649e22a0c59f05ce424a121c2ed04861f743ed88ad11461a642b2910a8a7f0ba48b244558bba178455041fb8b2600fc85941f3842616f2062c4550a7e2e2406284550a82192c3aa874d03e607ec32c8455072a0f0434ed19916d119f60a492608cb31cd426181d4818b031422a8aac818b11542a080c48c972e1c28c8b8e8a8b15fc2b8862a88ab344c33185450a82192c22a88770cb1192e331864a8ce70044972464b8c961964339867d1bca117c6df467d88d611946d646738ade464232cc65918be119c6f2465988e21194627464b8ade15042a290f508ae42443258dbf08e2311a325c46b08da317a31fc3dd0a7e1de4378813a8bb3148c0ee444794f6293c1cd8a50868f0d342238daf068e1d1c2ec461d8cc248d22f5cddd05e2374a2edc35b219d173e352869d0401145633685970e2a17cc34c88b720fe1fdc5e844178b3a11ac389878f082d0e3e16d82d705e635aa0d0c1a10df635ac1c780a303b614522e1c2f11d6116f60a987be8047008c4b0411f83f207c408f458b80d221522c3c77b1b3d160e67d845b0c161cda2bec05921a514067a182e91e410f9e070802a87cb06641cf40018002002409643d3a59610921e5c103095d0f163ac874b0db90e4e1168d168277170c09d401980321bca0cdc01903350e3600c91ec86af006435e4133803204ca194c019249d0b0e00c9172856300648af42998032441211fc01921e1088e00c90ec841b0064835416580320592015c0190055080600c858a829b381c71a40bb8e261872011c14d11f60a6401382b1051e0ad41de89430046005c05d83ef04ea08dc1c68e36829b09d414c80e7041a262410082b1004e05341df82b3136a26ac1ab86e50c761d8c11f84e71339053613a8027072a0ac4147814d056d0836013839505620edc1dc82230762250c4da89a1131a0834581852125ee35940c5882110361f1c40c87ed0382468c88e8037211d0a6613a8027072a0ac41478299056e0ad40a6c98d029a250c10683e510361fb419442998402260413a8027047608dc11c83ef1ede0b0c4c4822307920ed44d08943136a14847bc4201847608dc4c2829904020e4c8ae912512420d5c1e283ca853308dc11d89851ac626741e985bd13620d5c14c83cb80e623ea14cc2991312054c16e8275004e0e54158823b046a08dc0a682b30796250c4c686ff041206246b7876d07ce09dc037881f10421ab47838f1310ce2f0c33685c71a710a6635a8153004e0ac414785870aea160c2be83b70772088c1d88943136a268415a898d04122c0c3b091c90a020a644d343d38b0e15d42c1857d130a0f4c6bd43cb804e053415983ca8b7b08ec11b835122490f160a683c486af0d5c4d843c59362009c1e282b306af177c4d54201804e0e54158828f07de08041ab82b7056a26344d8814d0eda0f144a183e70446083441089a1111212544d2851b21750f4e11d8237069e45721c9c2b1051e08ec11b857d04720e4a100c2b1051e009c1f782b505620a3c01383ef0402053415b43cf83724272100c01905620a3c01383ef056e161c11d8575046e16141b583c5079e1b0c1e9834b0402302a2c2c3ef06c10e4e1a18d9703ea1d441c945819ac60da22bdc1f925d9153628e88c285c30e5417042c985c60b22282c4632471124e377873088ff0104966440b807221fa1b8c3531dbd0d1604b838481b7006414782b101b50c9e1eb8ccc8637083c6af429b842a3552146c3a919e9095e13b8d88847f14ec4044219887220f2105c2770cb105364ca814d043226d401383950a46458c1054219892a2692105c2b31319053601383c1029a12544c689a50432009c1ca9196829b009c1e0823e8287166430b402792c2009c11a82372119009e4ca85830aea095c329862b004e050c0a6821d051a082a149c4a31c810a3607b814c84af05340a1823b0472009c8b082b10046160c4c489ab092a124c4d2899908b2265487792bd1341082e0ec81d720be47f4471414d847e23ec4b08143004e0a6c3bb8293029a0ac412b823b046a08dc2ed912113020b0c78382eb027e3a5a0a6c9850b0a176a0a1c943029a082c0a182b3051a0a662488998851b265411d8239004e45844c482b10aea160c31582951342147c426420b91f60a342de820a852708ec11c802722c22622105c293131a0a340a6818b0a720ac410580c907b20a6411d8237064e26146b1899d02a60c6a193c151063713bc49042938526053401389a10cc6) (ReplayFast.packedGroup 6 0x3a0215bc3e1056b0adc15a455785ca3ee2280cbdb0bbe2f6206fc0df0e690e9e2ca82730b72155a137c26f175e2afc1d38bbe856f0acc15b42e185c21402137c26f17ba0ea4566426f874609ba4f3c9e71cce06ec70b49e7837a06dc77249e5839a072410349e38ada46124f0c2d90ca21ef24d1c03f2311045e08b89a293bf1ca4316471983761c624e6c237066e162a0c7d061031e273422f8e4e938f271c58e49dd95e22dfc2ef8b7c93b73064769492b925624b6496846908de3b8a391c5a30bfe1c8c31443d184ca0f424ecce8d1eb60ba479349d7960e0cbc58749d59bae19fc4bac11b022e25d416a49d396a6274c58485df1769274e2f18b10932b181c22d47198e3214c2491c77b1329181e303892293a31d9c4a049cf96ea17845c549cda0c239324e4c0411391272e2928ada938f178c4e38bde82ff1dd40bf494987be25224bbc03b12ed272601c803d1c2d26464c88a6a916718ec459445588aa2b942f18a9e938f178487047298b461ca42ff862a938b171448d49c397162bcc2ef8b8c938327044e18f4908ce38aa4e1c45f08c638c24e0ce2d1e8e11b47ab40c585d6031228ac2e30a29157e0a4855e937311bc4dc4133843604ca270c2b309c120f601f883c821719fc085488982be2222410c77b10410b6e34382da8e43095439049bf88024b7a4dec0351be126ee20091d0937317cc792418d846206323dfc2130f7d26de1d091948fc709d43f149b597120cbc5b449b385d60bb476849b185da0b8c79449af8f0e4b224d5cce30c31269e2bb801b21d526962308ff69347046c10349a188d23fda4cfc99f162a0e9c1cc8b16933f2a8c5498a94829b053423884691ead125635482b081a3034424a4997874a2bfa4c0cb55132e2d0a1cbc3971681233e4c08a6a8d3b1a744678b72933b06ec253499b8eee1cda4cccd2912520bac48647f596f60cbc5b340b9816e02e401546c989e612ec3f544958dca1fd2159c4950d922be436482b3131f0cbc57746c9892a266415986c9131d2666364832f130e2dea364c4f10d91265e1d38aa48e671bc439949958dde1c724c9c32f173526461978a708ea71d4c39b498f96e2178c5b3498194ee0e6c5344135826a051401546c98d9212545bd807914e11b26159832f13022d9a34ec3a507462ada322c2771e5d190e26084bf2161173e34e8b888b9b1b242e643c58c8619142e783c48e430b14390498d969e0cbc5a1498b96ce46645bd49899ac6337c3f546f98aee15fc36686f8930f178c5cd4985839223ba4c1c13b12992606535807915dd25fe87988e28823002c20848c984ea3dda202c40511922b6c28d8bf092fb13246fb497984ee3cfa1c4c52312f10b6e1c4811b05b525ee13b8f3492f314a454e4977807e38324bac3dd040d25ce842836a92df183438e496d96320cbc594496b966e46645904969965e466458d48f780aa23dc1034967887640324b2cbaf23322eea4b1c269186e099a4b0c52503b9257e597832f163525762238a548e671ddc399495b8c461894111894892b31c9c300862e813f027c6564681942a01d454b4679861232220ffc6790d0107c60f881ff0309255e04f828a92ab02642464139827200aa161c77705861c724a9c5ff0c5124960e6892481871e24061495186660b5a08cc01b0231253e26d84f28d8b004405f42c3827610c436282c28d871dfc361494d80aa10c24a5c06304cd2526364871c928f3ce478f82e91d0924f621d893c92433cdc4908ece928b1dd43b3490ba0ea0934008890a9287149c91249418e4209b249fc71d0e421b24136493d8872398a49dc04518e124e62aa84e5021d1a0634084c6926715dc48f49319caa393c2328e52925f10ec773492d9bd63bd2495ce171c3e118470c4929887610e477046c98d921b1c100419b8336144a493c57f05b5249697380bf02da1e22491c60b0e3924861728fb4923f15fc366491d8ade16b2313c43b0c4d0466010816c821f081c087816d0232131a1c1c383013e13ea48dc7270e5a1c7236dc6d70db61c7248ccc090ade437a48bc4db0e3913862e28d8e80d301a42704915807623d2489c48121e524466c9812e921f10a4279435788763e720bfc3570db905e60bc817f040d243621c843b2009101e04b84070509242e2b6826c8b93172495c490983ee07bc0ea49078ea21d1c36e4905a15e0daa481c65325a124060238c7091ff040c8c648fd9fd20bc476148fb8b4a18aa47cc031035123de26e842c91eb164c62548f38662341a478c789017d23be07a80ef040d23b62ca858f1c6523ae0dc87df006e1edc3d28c3a91bb167c01e8db48177430c05d48d9a10e215c8ed800b0955235e2f88cf6919b1a0c16b445d8a16182c22e48918dde068a2dec5970be2100427b866b112215ac420885d0b792326293851915a5138627091fe85a3028422d40d581aa0b42463c5e31689230e0f791b2911b0f7c0af82068a0336cc2808e8691130d3c7054347859e0ec41a3487f8e3a015442f48778b42349a43ac0db0555019e14f80a280c7019c031820690ab00dc0dc909a8f5b16443d6484d8b3a462a195c2e9065520f643a911b0409208637883b50e69207604f82068d871b0c6ab48198dca0e8493a451196fa11665ba86151701115e22c84570c1614422c5c207071a202202ac0550b1504ee02a813a8c3b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf61be89271ad92d861f782b496b70adc1034b598b3e372a5a7c5950b22163c7b34b418b4a18ac6c592c32306180c0089222967b16944a6c62d2586253239fc73f15fd14064e3850096732bf45cb8af0965f06e4299495b96ea2de428e8b809267147c60648cd832a417c49989948a332bdc57c851915fd15ce2bb826524960a2c2b943d984220f62312c8b5153211c4319462388d6118477945cd8c4a188c2e6895a87bb0f744664ac195822d3a0e5c0c10086072a305c5ff0c152ca62fe8282896b12d42634b2184ee38c2552c8b51532423417181bd15492c7e5768aff15d6078457e4b1d8a6e14ec29e8c06958719248504aa395822b0a1c4c3891546149459b4a1984ee3a1a223c44700e62862571cae115c52c6e3ce800900fd256e1ef895a81ab035433945bd88ca16f2121c71504852c5e159862a87a319341e84b158766477a491c3db124525fe1da8ba688bb028422e43d387fe0f4a0c8c3fd0321256e3bb895a8c6f07244bf42438b2e090a2c1c0990b0518d631a8637111d2c4656d81bd0376384a587c38d03ad2c1e5aa8aa50a4e2d3a581c9fd05752bbe0ca81d693eb27d438e4ae5828e04dc01544b583aa064c0cc84b495bb18148bb4adb9d863f940dc8e4a8d0f044c64a868705a51b1662b86c494ab1cec15d4a4581522bca50dc7790e69046e16b82d5023644ea4e0c77922d526ce27d913486330b4450d87a285bf0c6416f89c08d8b35f43d1864f13661b12520ca4112f526ce00d826c91fb23f44d98f3905de3a12520ca5508da281a50ec11705a50b8e171908c9433291450c8a4107322872563cedb1e7e0bc48124ac19772145c2928ac086ff0dfc0e944778d6a054c23b84d694f71de44a64a718386363a535c21716b50f761ee82d285bf0bb416f92ee93ef165427c493d93622432438c05509d51f1e27292168f3708448e745518f3601fa1d4c20f0aa109ee1b7827a83a307dc0f781d0873b2eb41ce8ac715b50e761d4839d179d0b8e438827705c609d47834319967238fc49e846306320b9c7dd442989e612ec21484e287cf03741f341c38e96070a3a4c1170f8d03f63a480fc936307c41768d2890e309dc4384319863239824c5c21125b525d67b982711e452526833826b129125361118734927b3cec7dc82e7201d1a1e343922e8a6b252c21d89e686af24f469481f106ae02142cf85348ca32c7c45a448b85a6204c16a811709161942275c4eb0859252e21d900a91932cf459d450f8332143a16dcd4905b52276831834b03b244e4955450d913a143216dc26912960b6c390487184ea3c4a1ecc3d910e122764d88f6505be3f7a168c60305a122464ba82d690d335444fe462793fa419c39d460b82760802162cf3f1d0e06e47144263827e451a099c26302be04cc8a342538c1643a20e5c1cb11e10836535861a803b09a439086f104aa0b14134826712961c8400d801d112107c621d84392059056e0ad816189e229c20adc663119229c409f88c914e2086c8a681d3004629c4464914702b607c410d914d118605844348627129a0114129820d0ae2026487784b514f622724a6ca711192230c31391d91e1222741dd894d134a2bca4a6d137156d2276464914b14e121a653888c9027a189c1e1914a8c4f29c4464813f14e2262c46481f1043645344618161228e056c8a281eb1d6e25342b6857910d222744f182d703a626941298f090c4e2c2a44eca71131623240f8821b229a230c0b081eb129a21a48a3889d091e3adc4fb914b134a2a4e1ca85ce93ef0ef4504498b919229c409f8a711192086c8a681d3152629c4464914b072a0ef4277898a9193198c4fb89a7142a232457949f793ee269c56e4a95952a02a45104add95e6198c50a49f7934e27dc1598a9e95a7130c39c4acd8126123255fc2b702f12ade15a865f05551c262448708955b08348a3481d8136207246fc8df0fb52aa63c491ac9543044c3de4a9f9ad22dd217ec42b085a15dc17e439b96ce2d741cd8b8083d710ec0f548c98876232254dc07514b92a4e1258f0915e12a368ac86dc932f2ba44cb8aee924b030405f801b124929f668c90030e2e3ffa303c60721c505a60b48a7c9507120447149558126255253ec0e11c0125be94c896f0b5929ee18a92a0946f28c41978a3694e30acc5084a6ba15a104a50dc09d040d285650a8a1b08da11bc7ff4a1b9caa11ac72949a594d6286c23589a494d73fc47ff845f1ff129a649d804510e91a9629386a494ab09dc7984a518d3e1aa41004a4f8876306250dcfef08ca3fb250acff11fde11c472640bb8b3602ec122495d9a0a0912223c44712ba2a0c1cc8a7c941b17845cf461595f6185457f4a0b946a2bcc0398a6e8dab10ec36a4a09844a1e0c1fc44998566126220cc5a50831281e13b8e26931f263c57c4a05839e0302500c60511f527f632786c4868f10c400d8346934f0acc06046c581c60aaa1a3c2b30d8a10c2143c29f13fa0ad41a38287134e0a124ffc5a718ed27f614f8b9293f71c7409d86cc80f700d403d49f981ee12824fbc2751c6d1a6e15f82b501e60aaa34ac69b0ab61a523cdc79b025504e60a5813893eb0a8c30446158c2a2bca1d2c3a523310ade1ed82b693e318ec5b049ef961e466458348fd91fa3cba4f6c11705b115a64f580c10efe15a24f5c2270efe0fe24f4ce23036e) (ReplayFast.packedGroup 6 0x75c02180bf0ce613942618119139a189c0e1848f11ee1732188c17503020f041b2833b0cc60aec686891a83e701940c0814915a6072e1e0836a82b3019426181590e720f042af415989da130c09b81470aaa0524032818102b205d401186630a8a126c1f3858b040e071c0e1848d00d61bd41b341758ef21d5c188838f0e6105660e781cb09861d5c50d406580ca10a48ec8b7325d501960328663085101960a4849909821de4261815900ca073c27587350eae1bc45508fb31e5e1bcc7f141598292130c8ec849902421de41ca84eb0e6a1d5c3788aa120b205d2032c1490852151413e92ab2586476403290a702b233646a8834282b31304090818f03d62f9c5ea8be103e62a12032c27d08524764260812109ca4b0c0ac81eb086210ac6a8801b00ca124424389b282b3063c0ac442989da10a2304cb8514de2da40f98b8a88534764260812115a60e540e788e309ca13bc5c68b85085229ba275c7590eba070c394874a89bb07ac5ba449982924a4a0accbe702b22a1456c8bd4892f00e46878c1088532da40a9876d0f7d05d65a184e509da13bc5a28b4b16a6299c0a9821302ea17743dd8b5110c6123c6a58b4886531bbc3bd83c10e690b8e5178a6700e62ba216fca2f168a01dc5744285877e1dec1a6822707b620843a48321009608fe8468a99116a080e0de80d283b72dcc1b040cd8ae215b4066416988061b820b2c75f14f1051632782ba8273126424b40d381b2034c52641158cda040448840d9952201e455540d395222dcc50b8077155502de3018e8280930acc024806d89da2832024cb7300920f6c11380f3101201b40138b0f016e012c58a82ad00360a1483c84c3098213cc089895706aa1a1c16f406d804e012403681f701a6036408a406d8092009c1fb82ad044e0f6c5b98809161e075c83185d70036417c48989950aee1b1403641158652045422b41138566273a05bc3ef044e044c05b8aee822701241f78027026e0ca41fb82ad044e0f6c11f81650ebe139c0a48b7305660d9c27286cb097610a44f0898880972ce4276811306aa012a089c049044e0f6c5b982b309e604e41b386c902d60ab466f8d630476044c4f983290ebe162c1fb816913c104e61a6804b82422dcc1598a5715f62bac0ed8af8809304e40a283ef0092012c008812116e60acc52b8afb15e22ba459c83550db22bac0a8820315f21244275893c83b70544101414b866622420a2c2ad02960fdc009801107b6051414486090c1a1c741ed84db027505160ed84e5028a0acc24b414587de012402182ad0296337c15981db09b613741fb80150026089c1ed84750902121c388871d13921c8c2a2862d12461bc40d181450dea1a1c17149c98086012454c802d01ce18cc8478277217d076e02182ad0296337c1f7804900960044159842d0862120496184c30e724acc4718b8e8273005c00980110271052e021814b07de012400a801116e6418c0ed816d069a0cdc19984c31549076e0a58b7303b613944e441db802a00445b9835509ce05b20a5c3ef00860ab4024804b00222dcc0ed84e309e6052c0a384c306aa099c54c908d116a06f44ab89b11555138e2768b3883b713941f782ad009200445b989c906b60d5436b86d904ce138c0ed82e385c6255a4e4c14b0d920d9a4abc2b312ad0e161c289f4836b00ec0da91d293830ad45b091d892ef27244bb495795d22d143a9c5e116a11d2e3a58752866b1c7419a881292a700cc6fc44ff8bf213fc1e5907708a50ba61748c528eb70a7c14390aa813746a44ff83e10566026a266c09b071f198c96a40df81be0c82154c6730b46126c31692c30e52362c266848c8137026c3568d228137198c25085530552026c97582b9069a0a9c1c785a72232450400880150b9209b44a9857912461f1a1c7c09b25d60fbc154834d05720a9c15285530aaa0c843a488210c590aa633184a10aaa026c97582b9069a0fbc4ab865b054629c415485710b4e0c843ad838f0f8d255e04d92eb07de0ae41a685530aaa18b424d882113fa038c3a489ff06411b1619c82688c4f07f424d862d2586070c520409b8cc6128433183090136348c4e092eb069a0ae424d862725861b1204dc5530982060418486051a461cd437889570516006c04d8939069a4baa571c4dd09e52ad657e85dd15f5234680688d120452ace21c8e6a8ee310ec80741f38ee207ca203c76b080d22760138ae48deb03f444e4399956a0e649538ab2880f1dbc5cf4391943a22440cb86f5080e0e4224ec49d10892b865bd916316cd04c65be813116ed2b663b887be959f1394620499393262dc2098c13116cd2a1e21c8f4e92672b8c570893294f327b41a541e1968a2e045ab81e116b9253e36d894e82b32b3c543815914f12b5e396862c8af7166c8d08bc0827704ec21844339ac6492c219450b891a0284285857a8aff115454b8ad90bbe2b5a203cc09080e15fc4484aaf84ee3a4a285c50b08b50e665b58aaf07322d7a5c9caf1100e2ba25c3c1eb0fe92de62c9858f0b2240d24c0c2eb24fd1d3e3a792048d3b1a744c043a395560e8c5b34b1f963e2ba22abc5571e752dce2788b3985662832520ccd90919283659c89dd172e28323c7ca4115e11d1e6a882ab13fa2f2a284c59d0f1d047608e85088d5f1d443a387228a13028428486ae924f04fc44c84c10309)) (q (ReplayFast.packedGroup 6 0x10247d140ab95764b4461c928310a246d2051c25500ce0b7460a87d90f161f7c3ce87d7106609dc019859520ce3e8c55d92d1187246d4897884f100648f4589406785ba30543eb87f70b2a082c8398fa31ed6419c16e832506623e2c16584091f4d001e0038f7500ce3cb413980671e5a028c7e5804101563f842cd827f0fbe20bc90540f188ea126a051c0671e5a02ac7f0859b04fe1f6c45180f11f9e30a47ea85f10146194c0eb861a814703c47e78c291faa09fc3eb80a31c9203dc0238c711f1a02ac7f09087093611d486a81d788ca3f7a078c0071eea09fc3eb90710b82019c7968d0b04fa0aa43b486b7186a34fa051c0671e5a02ac7f0859b04fe1f6c45187df0f4a1f5c8439071000e3dd401c84a318863f546148fcf1a020a3c2608ec11bc206e494680a31f1902ae13f87df0f4a1f5c0338f2d0cc603c42d28c771f1a00cc0fa80e701ee392404284190156075c76041f58cc6169463b8f8d210e4694724849b083211d476081f51f9e30a47ea90d508ce3f7a0fac0071eea015c0338f2d00660ffc281810303e903c633182d11c9203dc660862d01e21282168cfcb04fe1f7c41780671e5a16845f68fde84ff019c2b18f2c84af016421b91be800f001c7db41f9834a3302003c31100ce3cb40fc829f1f1a0a3c2b187d720fe20cc46580071f9e0aa4688827d187208448fa400780ce3cb413b81f9053e3e3414785630fae41fc4658fd505a20c4472480990b2a0a946ad8d5d1ab2172c65c83131fc217cc13f8007011a02244a9825701ce08443a68ec102e21f42189c099230d0c460338f2d04ee16540fc829f1f1a0a3c60887d720fe232c7ea8af105a310ec21c8fcb18523f3a154c59504ee158c21c86f684fb165413b843900b2254a0fcc0671e5a337c7e785631a221f64073878b00ce3cb413b859519be3f3c15c8439120507d625b8fda83e706e4069406780ce3eda0ebc1b91fbd026e009809a8327039c266406783260c1c7e0830d1d82019c8a78e49036e072e0ec80d28137026c9144193a352019e03381930876072a033d0791fc2019c7e086df1c92128c0c9858f04a23f2c5b0840f051e209c83f9071126a1e4c7c6875b1ee9072e1288fca80cf019c0c9824a80cf3b040c98fe11c92128c0db81cb1f9616640da840f000e021c04288271faa3e34838806721563dd414782751075072e1288193832644647e54193861a3b041838fc1032639240db8fe105ba10ec2cc84a31d8210440da419381ee44647e590df0b1a15b47f0819322323f2c02280bf01323f542308a0a832710ec1ac834f057e0ad4329828f0fc63dd4339826c811f2f0404787d90aba179a0bec1cd0e1227920bbc679039e05f40bb8aa882eb00fc01d8e2082db391c29f8e1e829b0534235897b1e6a37147fa414d9fd63cc461c80818102158a0a2c2eb094d04de02b827112a504c62cd895c80cb019497382d880df1bc4684406586fe076200fc01f004b0acc2778a10803f019401281d90782007c24882be804b007c037802502ea064c3a74025803e01bc248817500ca15543bc813124e64a1c2c188f1008a13b487d8025016b13b44e14025838e009405a82eb13a504c600f84910782051400f80f1092207249738725078219cc0ba85550ef21c7409884e509de12e44b88a55026e37f44f2816d06822c0a098c4db130503c600f849102ea1ac439c406f892205d43bc84bf008e16248ac873109ca124c05f86730eae12743038acc803f428c00f849b159e05d40f9858903961de40eb83bb00ca15540e987f90e621d5c8ac86ef01e209441e0839503ea2e4c03788070ea501be5b980e7168a04c4536814d00de095a0fac1750b12075c1dd877903960194128855503a62b3c3fc8b75100e2d1a0f9c4bf003d075e0ba806503b2497439c41cb82ea01941e191bb0d5646440ec41c78d0a188c77284651dc5061e29d853917f1007e24d8065003e11ea078c45d0c0e074a00fc49b07860f045b9801f09da0daa00fc3c307820eec1ca817500ca155407881c703a622640c381990c6e1ac45b98b45179a2f545f38a8517c6007c374881b1016486c1bc8bc905820c4c4e141c781ee1ac2078c3c100ca15540e381d3032607ac47b80f1057d071e27681750c6e270a0c9c17500ca1de43ab811f062a1cc20bac66300d9051e032855502ea07540c981f903ee07648d28491091e051c877854505521f1a0bac491091e051c032877907760f041e1872702ea07e41c182bb03871cec4fe864f122e35420bac4910aaa074c8db917f251e047c15d873b10fe136c434414780ca15543bc860320be074c0ea91b718ce026487483bb07820f0c5d4872709f6123c24884850ce64a3c08f82070e3a13bc0eb8938826f1de462b90e7077644da087cd8d216501960a4813700ca130c25d897102ea09f43bc810f0b121cc43ab86ed22b2070c89b81c707820e5426084ef028e13942aa91231bfa26542478491040e006c0b681cb139a048450a8608821f019426184bb12e205d413e81c3226e071c1e084c109de13942aa8d7d090637f4247849125aa1e8c00d8603021e246c18c81d78682072e60b82ba8387155439c82d103ad05d667d81cf0e7105660eb8195113901960a480650302056427681cb01ee0604024836a82b313b40ac81fd03ea05240328175004606042aa81f30622) (ReplayFast.packedGroup 6 0x5d40c98ed082eb017c77480350f8209d44188ea10f4e1d6c1638eae826f0de40c685a700be3ba409b89ff0c563abc3018ef70b2610ec3e088271062421c3cf90d508ea05d4073849a82eb017c7748c7504ae015c0ba8eee86f306342d3805f1dd204dc231862b0c063bda0a3c62d093612840a38a9e831b063474a427d80be3ba423a84811dee118c86a425f88d2021c5e088d70be211a424b85210af5017e09b83791c4209f4781825f1d2a017c2b187d7210e0e0c21c8eef235e30a45008f0108ea3bdc757846721a90e0e13e8f03026e0e0c0668ef687070de45ba838f1c41097e13e8f03009a45020c6c59500be0634777843904bd09f61bc8e210822163c01781370ac61f5c3ef87db210e1e94451827d1dde10e468586cf13b90de69698e95008e04dc07b921112023bdc75785630fae41fc90488ca82eb46bc7504137884e3abc0ba81371c4105d63318f0307063ba4329843b137104de1bc8e950cc63c0c1c18ee9006a0fec1598653008a05d421d88f5222216dc7508eef026e337a1bcc6631e06109c75785f307063ba42cc83fb0ca64b6423f846f0fb238843c58d1d06f2017a213c6530852109c74a442987063ba421d86631e06166401a83fb0ca61d6c75087e322220a3c23789191c410e0e1c18eaf22323a54329842780be0aa49248eee8707194c1c18e2125a63a5402f82a906f33bbc1bc8cde8707198c78185f307f60e0c208d1191d290e0e3318f030ca64b64154846907063bba1fdc27704ea3a5475086631e06194c88c875b1dd23abc21d89b900fa38821f3c0bf12aa13bc09c438398523bda1bcc2b30ca603041c182a5195e279432982a91dde0de48334383847a09dc1548eef20ce42c457482e1066223f209bc2b325ce192409b838314d23a521c1c05f026f04dc1308e94826f0a7c75786532232437c8a78ee90b1a3c0c21d8035026d098613b8af284bf09dc02c803312a609146e58d0b055208443eb8769257e47720c6d2491d5e337c14785630fae41fc4658e051ded05d623784611c42484477b41378be60832063c5f302ea083203ec04501ee484477b914f1e06163c774807d0ca610ec23085f116c901f602280f724223bdc8a78f031dd20ae4147843b08c232ec413807d20fe3a843ad88cb1d5d01f64139071006a16e402b82752222194c904825e80c3026402290ca80bf3a8413a80570b7200cc2ca85f5118a1f5c838908704c2031c0308e2107063ba461491a51dee3c0c20085f100fa12dc7808efd08ca470427b805f11b101f671083831dd2011c13a85b900ae00cc2fa87d720e209843ef879d0b2a2314658807d026e039c0a883d918e20634757438384ea293a030cea1018e00cc13a85f50fb6228c3ef87a50fae421c2ca80611e0609f436a8ee884fb30a46218ef6818f09d42dc8057006617d43eb88331dde09f421c8d0b0552109c4c58d1080c33a840308ee90cc60f9c1c1406184ea16e402b80330bea1f5c83882610fb21e2c3ef879d0b2a10ec960807d00c204dc3b480c687cf033477b838f88ce3c021c1cea104ea2bca1bfc6630c5a03dc660801f09410de619b8ed086ef0ddc294852315a90dde4e58bf486870acc266431983ee07bc0e9411f823e07fa18acd5113fa214c3a34179856e486404a809302f22842189c0c10292092a0f0c1e116fd0c467df87131f790b4655b82be854329f47f48fe50e263f9a13ec27d1ddd09fe15082b484e70acc34d80f904e3181440e828a83af167434c4119844e0fe206fc9e91e15033630188fa80d7046440e406787821dec10f814921f61ab423c8a3f24ca453c06f404b819a012c78b8067061a3e3a033c04b1e2e3aa47c7830f1f5a00c40358f6b00ae039c13a81d700fa1e7c4188067109a3e7a0ebc04b1e2e10ec88c8f9e819b01ac7b5805700963c5c073827504a2092c7cf8e3d0b2610ec63a91a908de3eaa035c06b1f2a012c78b80cd0a923aa2066c0671f3e10ec2c9806b1f2a00d40258f1716e613447d68415104e1fdc7c78d7507de0c1c1b080cd064a0cac7c5406b80d638f40338f9f00963c5c7c790791d5210ec0db825d1f5a20f47c582f50662242a035c0671f3e012c78b914f1f561664022907525360b747d68de70e2a20b445686990cda3e2c17a8f8e80cf012c88c8f16809709c47b58f8f006609dc02584391f46075c2e5806b08123eb4611826d1f4e3e2c1928ac8809709c47b5804b1f4609dc7c782731f3e43dc0338f8b16120b941738ea9098a3eb2025c27704fe0b7402c80331f1e2dcc073807d0f3e227c2ca8abb0d9e0dac1f7804b1f2a0bac754427f81ce082a139c43b16ea03dc71e846d1f5109c67c7827f1f5a09c421d8f9f098203dc7548e3d11160bc43ef87b704e509c67d6859f04e200cc02b8b7301ce01f403390730f320bb48388f95160a0c942c2427f84e200cc02b8b7301ce075c03e80670f321e7c838889f160a0fec19286be83af10ec0eb42739f5212dc42a8fa683eb06dc06941d7897e3e7a055c03105e2028e13b87b280cf0b7460a87d90f161f5c3fb907104ee00cc2ca8d2d1a56019c0518f6b0b721bac910909f0f2617a40a882110d6e1da431d80c9221e1fbc3f987f1100607a43a2832d021219d41bb82cc8147019c16e8c150fb21e2c3ef879d0fae1fdc419827700661654051832506623e2c1658fa70156))) (q (q (ReplayFast.packedGroup 6 0x3e63fb9071160a0b2474f875b1d590136183914f061a076418682f5060e169c8a791410022004c00a804d013603e4187819a83471c5c06c419b80b60b7426686630092066c3168a810dfe3acc769866d0b26036207cc2b71252133433180f901e6012442f918703361a6c2e58cb9040e18b40ec81a30812322a13cc91d21bd03be0b7830080bb0c3c186805b05ba017438a8285059a03bc2cb869922f62382077c30d05ea03bc708830f00b6017413c85151c1d09e617a8279060e0c22166c2cd223209e402e830f061a016c18382f505fe0c2662b9269226d0bfe28a8ea6859b0c3417a91191d690a16077830f061a016c02e87150b2e0bd42b2866d0cd638442518ebb0c3e229c41788e1096e3ad213cc0ef061e0c3402d805d0e2a165c30882f5223224ac13c85650cda187c7088eb91d6a229c01d882f1a2909e6186861101de4464495830f00b6017438a859705ba1a6445f88bb105e228c30f85f11c3223847714227a0fe1fdc3368bd081df0c1c1878061061a017496986110e72016c38a81c7171d0176186830700ba03bc0308ed6841b165c4d5869881df0c3418380ef223210ec76940ef861e0c3402d830705ea3acc33682330be210042cb91191da600d42308cbb041a309c41386530dfe223c2e8861480bb0c3418380fd060e0c3470a82271d4a00bc187805b05ea3acc33682dd082e03bc1ba8373010a165c2378c83190e10ec4de80eb01d202142cb846f07fa17cc017866d0466103c61381b5041a209c38581c10c6a41fc3e189350fda1e5444991cb07d201742df4227860e0c3470a802f061e016c17a8eb30cda165c16e8279044e4464769846f082e03bc3ad8e9b226e4a5c76b828f0be2021c63580eb0876309c4db81b4844f0c1c186836d01de03f688c8ed281df0c1c1868e15005e0c3c02d82f51d6619b46418c8705ba11bc20b88e1104e20c43fb87a7059a002c08286fb0212474c07480eb0f99036634c917b1bcd033629280d280932ce402482fe816f24340f882ef1251012615682b30922012406c8227016e450c06680ef0db21ce2077c0cd044e02dc8a18113092203dc5b984f321f60d9c39c84bf15061a22066c04909220ab430880cc816f124402480b7055a0acc06cc511019b2dcc1598b7b14da2df44598b3e816f0e54024811309220ab45b982b313820efc1da8b7b16ba29b45a28b7d01b20624093876f0a4a0c6a024c2b3141a12440898049016e01e45b982b30bc229ca05bc2ad0566039c0c98af915f603bc3b78cbf0c2a220c2ed87c512ae02dc4f591d9072a0ed40698aed024e149435d40b787de440a024c2b30c5a184424882ad01de01241f783bf23523c2466f80cd03d5012615684910c2203bc02480b681df0acc073819315f22b9c4598afa816f089c159862d22861dec03580f301ee0ab407383db019a243407792f50c0602dc58b85a71362255c1ab834d034a007414240ef856618b43ac8d8b0b8a277c2d389b112ad0336159865b019a4bd2024c487055a337c11382b30c5a450c3bd85430226124407b83db0612253407e8a0d0bc2169c49185db06aa2d4445a8933009203ba184cb7305661abc4a789de85ff13b409c411382262bca077c2dd05660b840779181091503be077839084470f7c36587408403080411185ff0e6d0b1e2cd8d1b10c10a7e17f910684fb00f446e927f16361f7a139c2ef020219b483742718cbe1282130d09510c21f84445425f8b36097a0bbc2b702ed095e2cc92d684ab1de4249423f876a308211cc40d12ed01ae159806a845319448464211846e2522106c5990419066e159806b0fce4584314419394ae2dcc50f418d8de20eec412417f903a0a220baca6b15f1035e0698a45143d026e04d914080d7283403580d7055a13b44c7406b8c5a035c14f82a307c201ac0ba818d22fe13ec0099141032605fc393823e8327035c0c684fb0026450414f8f090326035c156806b031a18445b98a5307c20a8c14f913704220e6427d80132282008400d862d02ea08e41b4836b211a1c9c18482f31236066c6b186c71402485a108cb7325ea2b8c139419381ae063427d8013228245fc316829f055a0f840358b73045209c445a8f0915320da41b5833b138a080c846418d82ea035c1f082a3053e18b4378817f055a2dcc0c6836906d60ee407e8d44831b035c14f89ff1e1105fe30282390db63c242d3817e81af035c316416b96222b6c72981b71d99035e0ba91c310420ad2035c21d0c5a01ac91591c3077644e2035c06b01ae2dcc3169295003e0874302818d0e4e027c103816b09e60a8c4a2406b8c5a035c5b99295043a18140c6809f0776081c27d806b09be0a8c48d418d843a181407b923282eb168c63b413788be07ea068c0d10ed61db45eb40d197e61dcc5ed40c7a2320c7a02fc21b124d016e02f8ee9026e3c0c02d846b1e01016e1308e9500b6031c3ad8ea0818f04dc781805f00fa3ba202dc05f1dd204dc7818eaf00b63a8403ec057006a16643e0843b04ea16e4413911118ea06742b390710cae08446d08b0480b7017c77482611d2a1f04413908704aa016c777807d235e09f4710405b80be3ba409b8f030b3210dc207882b1146209c419907f0be60ff42db8c3925060c5c03e86b91c42031c49a8e710cae034402d4137831a04dc8a78e20826f0de40c681372352) (ReplayFast.packedGroup 6 0x1140d8816d013601341878b7901b201c404181a305d21ff43db8c7e834705b40d8866d00ba013416e843b03d20e8441e40718362013402e803102da0404119809b05ba071c0d1805700e21fdc19582e9064a0dbc1398fa520ce3db2038c0310f62209c09680711099068e1fe810104661e1c3c687b1116e1fec0d141c787fa016421b89ae81b301340d8816d00f6071c17487f70136017416e80d8838f01740b6809b06da0dbc13c8fa081b3011401881010f6204bc0d282931f42449c0e3407b82da06c4336805d009a00c4080823301360c3c16e911916f2036403d81b7044e08140978fa10f6220cc13d902b07fe01642db8c390ce2223c23a84490c4240c213dc04d00ba06dc0d8803102da0404119809b05ba081411a812f1f420c943da8d0320ce40c47c08401010e015c3c6422780f606dc080843b134501ee3368031020239a421d807b134610540f481af104e1c3c3e4828683d310ec14b40d980ba06c404d830f22322de40b6804d061a0b7438a866d0062045406c89e6836307a402e804d01360c1c17a830f061a1ce40d88045127602fc060809525d2499c0ea92610aaa233c51b8073131d07a607b830f00ba0134183830d0363081c0e5419182e605c4864405da2320174183830f0ee2026c813900f0b3201340b6810105ba064423784611cc2406c022809901ee02f40d289a283230174183830f2232403c1fe804d006205b408082330f82209c0c88e61008a06c480980590f0e020c86541b1860e017418791190ee206c47bf8275164506c6183805d061e446480787c1104e1fdc0b682dd20ce0c94165840920410646187830700ba4464807809b204e1dc42cc804d02da040416e81b12049017602e830703220c3405281ca80bb0b74183804d02da064488c81e900ba06e4805405d887601720f4d119032205b404d804d060e23420c8c09b060e07a472f92d3060e026c0f48e5f1b32366c0b6866d009a00c4080823305ba403411383fd12ce03646f3883d0d7a3d4c3b08827034a05cc0b886d10fee0a4c1748d611f32062415580890a5243242fb85b3032107a688c816d0cda0134018830705ba07a420b894b00b907a616e8307009a05b415e81a5059239640f485f3060e165c0b6866d009a00c4080823300c2401c2008091059a3dec2048d5104f6402426485ba859319b4486805d200a07a41ff85b7062e22dc17f405d8cda00c420b8d9500b907a672c82931f2501762cb866d006201744268f530e161c0441381e910510af688c8597057a17cc164816d0cda0134018810104660c1c16e8e5900c2401c2008091059a3dec13d88c105ff23a480542cd8802024490642c982da013421d883c857b165c026803102da040416e8115025e1c4c3d887f705d20db41838f9704f2397214bc03f00b90a4e0228b9c82db0bd4187800701360c1c39c816d1f7e0c447de91191f7211ac14b416d85ea0c3c003809b02da1c5c38a8fdc82db0bd4026809b061e001c15e830d22320a4c7ee8fc9037611b422f816d00c23f4a149d11905921194235829300c23f12164c4a31c8a0114164889b1f8d0b262518e4508c201847e842bd860e026c187873905ea001c15e8fdd0e2a0a5a15ec2f5061e001c183809b0e721c5c14bcbe9052e30141ae8b3100f22a2a14bc5e3166107a641e86bd04121fdc1748189065619b40808233007e0ff40f4837b0be6223c04485b3064d022602980890f0d07a635b83d702a20404119803f07fa203c408880d100607a44558bc5019e16cc32a85ef052e1902155c1890e3e1f2446a88db0a06014c0f4429987da0eba143c7f705d10a1621d827522210a0e14181bb036e39ea141ce5f0372408a13dc10104661ffc007832b00b20c94833900484e70db413c424f91922caa11ac66d231d089e2cb859d2019081e0dd81b71cf908160db8037020219b41b78d41025d071e28a82732061068e2ce81010cda1eaa04dc3432282004411a85a701364464187830d099a2dcc31586030c024b0c3168d8b056e012434d85c90e3a0a643bc813909e645d497a405d8a120812026c04d00ba026c2d3914100220d6c15a8351099a198c07984e105564b0c13641098b4e04163018c7280bb446402e40f98e2e3bfa02ec30f061a016c02e82f51d7e19b402686cf05ba3b9c497909880f716440d1404d80f64b4c03d8045049e15b4026830d00ba0c3c59c92111dea3b9c4978105014a016c17a8ebf060e3b740e380350b22104c4138831105241fc83880f90f3e1e2c19281091d3e09d402b87ad22221e4c03f86d30f3504263ad82691d5a0a3c1b7809116510416026830f061a017459c807b00b616441838edd05ea3afc86f92d300c215b4773892f1dea00d451182751d3e1d6c756836f012217f40e38413104e41fc07c8283064a0a3c134407ba2320174026830d1c3e0c3c02d8591060e0bd4773892f167201ec1438e9f0b7209d4082840f122a209c329907118ca0ae2082c309125901ee186804d00ba24bc773802f061e016c17a8ebf060e3b7416e807b064a03e4617407b80b63b9c017820500b616447738ead010a3b7475f836f1956329c4138831105241fc3fb82270f3e1e2c13d912b0aba17ec2fb828f001204140848207057a0da4329816f0bca01ec36986d125c1081e76e8ebf1d5a0dbc418881707c60eac0cdc1bd1dfd)) (q (ReplayFast.packedGroup 6 0x2060018dfb000600bc29c8537249a11b4416887d0a5a06e425d8caa808311c490140038166000c01780410102311409b8c8d1b6e119c8f7884310ba12ec9134003808200bc2ce8373008204dc040802f184a3164001882710ae481c25d8c508007117c2ce853d0a7221dc8598c2b0006360c2268c3f10861c5c43e81e6808301040178081189a02cc6d58137192e377c926882710ae481c25d8dda826f02cc0208081005e14e429b8137047236ac6ef924d08da051a11cc02f010201040598591026e0dcc11c884323de119c6db4239826e16441b9887d1b6e14e429b846723d104de6228c4d047220b409b8c588473198c43e862d0dfe079c62c4147905a06e492140b38082020420c9119028e325c6348c250166119c65140b384ee47bc42387e10165051e01780810082460c00b8013002244642d2865b0a7214dc0a3823919ae33942339246847314e444587d710ae425411c84b71bb508e629c87d710ae425484391ef08ce086625b8dee828f14f46268c2b11161f5c4199087187248b46248c330c0a31dc145862f0de20aaa020c02f010204142d385a50ab2198c29d8041188a332c6d2803904ee10e410c80e7028d010611c836d18920104615436d80760db46688dc9240e21744168cc51b9908e6331862d0dfe14e425d823906da31246e68c9108da0f3a020c04106d90dce2318c0f23dd05b626c816c86db10d490742c3a17a1082122c2f111d5020607b808083cf14e429b845f0a5502063318081014a184466081df8c5a1d0c29c81df03ce1cf429b801f21de30343d78a488103198c67d862d01820ca415f402f848a3824017837f18c500be0408cf3005e37a412281091c1102060178de9048a382416185a50ab207c40408dd4858700bc6f48245020a3822017c02f08ce380a017c0a11b860914704841900b6169401791ef108e198c63b87a71a764a340dc8e028143118c8f79087104e1f0204ed1870902027405082c302710d5e4198827247d0d461a6884681030204210434d8fc2158a122c351069a37a46148dc3048a33cc0308c6308de120429e8b82869b0d341228cf306ae370c2cc850508c20c9c63188411056455407b831300b50d5e122911919e50d361228cf308760d321a8cdd508720914679853d0a760164211883710820d446318357064e01846f44357848a33cc1a88c6325a6370a1a8c53d0a7601642118833104e0914679802f06860d3688c8dc2868716645534245848a370c21d82451b860cd68608562865714f429d8059086e108a193c46123ed0916019859b04ee0c9c3eb8244864f14f44199087187237546148de923ee1194701408586820cec0ad404b810a021c025429da1c615dc14e4301832e0ecc0ea429da1c6247c180406380c60a72161c55505850a9e15382ba8643164434c431d9eba06e474742b7928e0adc02d82e5000d0ade17385c284030adc100417d856e05f218dc2b710e1059615b816483870adc0e14317856e0e12188c2b7066904ee15b813a861f0adc50e430d856e182a184c2b711990c1e15b892486030adc30342ff856e23c217ec2b713f50bd615b89ec85d30adc4ca4117856e045a166c2b713c90b2e15b89d085930adc48d42c3856e23da15ec2b7130907fe15b81fe81870adc06142ab856e0b0a14ec2b712810a5e15b86da80c70adc03140d5856e0352149c2b711dd0a1e15b871a80ab0adc02a4283856e187213ec2b7102509ee15b880884f30adc2ff4183856e060a139c2b70fa5099615b87bc84b70adc3c44257856e1a0a128c2b70e8108f615b871c84670adc49f42118dce0842113c2af19bd081613282b4838314044e38b1882db120417e4113827209c424640fd809a0942065c321009a0c7203fc0cb1d0e01fc769811303363b7450c8edb02da38545e0825f0fae3b5c4198c2901fa3b5432980f1187105b676d80cb1d0e00cc50c819b1dba166c03f8ed30bea1f5c3ed88331146464492e856f00b61c4c8448ed7185243a46e78ed481fb032c743807f1da630a41548ed481d7011c90840cb81fa01fe21d819b1dba16640b68e1508de103c41588a310621e9c4139087106600d46418c8700fe3b5c2f88087157230f412b825b08a206d4065863901d61d8c290818b0dc607043e1884b10de1e5444985d521fe133c941407f83363b742cc816d1c2a11bc2078827106641fc1028e87087a01fc74d875b1d4a24d4147829d19be30e476a407f80ae066c76e859902da3854237840f10521e2c418879f104e41c41028e87006a01fa0b6c20502da3a1a03fc2750b722c1403f91331d860c940b786cf009a0d9a0b6c16d1d85081621d823d1432066c76e8563100a1ea41028ed48227066c76e811301ee38542388eda840b066c76e82051da630a476b84651db508160cd8edd08d63b6a0f4ca6f16ea01e4579419b83360dfc70a419b83d23a1c0cd8ec283d309dc0f485a50cc604143158a011dae17b4752808701661f5c8438edb08ce33f422781f981ce03c20f4ced3087609dc4ed41c7953e2dcc53641b187462d120d1c2b500920ae20bfc2b702fd066e02691a882db01341254115893a0f9a06cc59f05e209f2059c5951821026e956928080f70a0c76e819b1c3d01c61778717158901760598128809b05b40d8805d009a00c416e807b00e2165c38a81f9022901c603d92d300f6) (ReplayFast.packedGroup 6 0x10c42b685770af246440ad80c103de08ec11f82d1070e16b211fc15b0db2032c12582e1131908ee36c84e707ea12d20f7c77d0476217c11e82b307de0d1416882b503ee07bc071831b027108ee3a886c1027508e63ac8955027108661f782f30b0108162f186948403166c46e871311bd006611e801905d107ee82584810271064601e819083cf0bdc3d08cfe83bf38cc70f8e7f20ae064473b41c39eb23bd40c8c8dd0fbe1edc3eb885705e21ecc84a85212135061e0e1849a82c7061c1e183bb0e561c941e0816306220afc33f823b0929058e0c383bb0cfe0f0c16c82d502c60f043548191067e0afc25f815a832319fc11d807d06920ac415341878d5206443bb806f030e43ec948418783221ddc037830512124a1c33f823b23ca08040c386a103ce0bd410d836b03bd079e17c81df840a0d220c8c2bf030f19fc10f877b07f208fc17c91e705b105f61bf872f098607620bbc0230561000e001819082db000c1ec41478006432209bc003115d04760018d20821f000c44a410d80061f2a059c0030f9d028600188968103000c449407d8e561c9411e405589da447a020c907059500fe1bb8be506ee00fc2938be8807f0ddc5684037856a0f441b04035a096410c9578ef2805f07240be4005970228f403a8a768007001401a8003005e00dc92e8da4806f0014017843b00aa0cd4668402f80fa010401780370a7a10ec13b8081087614f429c853b007e379c413908710ae12ac254800b0aca114c6b8408189022c9201fcddb007e020203ec041005e01540018cdd0166130c634402f805e359c01bc055000600dc0178ccb098632340208db123c60d3443040378006130c020807d016600da03ec43b00aa0cd466e40558006107c01a403f997620fc1934037800614e429d8de7104e41c442b84ab006e03ec63c810b064a0cc401f4005800612e402a802f000a10d46d84055800a00bc0208db1006a000c02a8ddb010201f420f8cdc810300d407b80a51be6330433181de80fb1184193883f126d0156002802f008236c401a806119ba0d5c19540418972000a002c02f000a000c04091e310b220d409b403f960a31ba002c005104e20cc19540058a7214ec01f84ab095200142ad8435082900fe42c8835065500d601a80410a7214dc086846d014200fc0dc852d10fa20b40fd403f80aa00fc02080030d163244702809d18de01f465540a1806a010423680a0821b00fc6518041000612e46f780b3a3c621744168de6814301042c98035007610d4161841280ab02cc01f80350006028425c80548143010405080348167010401a846308da377a02ac5390a6e377c64b863d1bb5010600184bf1b6e00d400180551b7a168c0598843008204146d540b390ba000c26184b924de323202acdb7006a000c29c853708e2015443e852d037202062618c8c80ab1f7402a85631995015602a80351b6e000c6c281bd21fa072a02ac7dd0006158c66585ab1aea359a021c19908f9010623391ee807f130c00140378cee043496e4035800600d42618c24806b000c01a882710ae478c25c8c50806b00bc622803f18b2333c62e8035189a000c2d18104806b3164001802f188a00fc0208c5d0b46198c63b8c33245a210c43e8bf703cd00be25f8003806a000c017853b223212dc01b80431be637bc66e81471116376c04087d6808700bc90388610fc20154021923a80ab000c017888b19d9010e017866b006a14e429d8043028e335c6548c2919a100de01a84b7006e000c01785390a7632ac64d8ca30cd6051c6548c9718523242021c53904c100de2608035821e000c0178037006a02cc08e804300aa487c6f1845f02d9010e01b80350166043c08e8043000637ec02092111bbd05b6017859d216620b443e80030a7214dc02a852b1afe1c5c0bb8d9a823b00dc01a802f04320a2c08e908710ae08e490380b3000600bc29e8539055601546f9816d09b2378c22f922d0896061c69a85ed23390aae0018dfb1bde01040b68dde851700dc4138de68473000c0178dcd00aa374210cc003005e328c02a8caa806f043c01b8003005e14e429b8c451b7a36dc389821910f24b8c2974219805e215c9038db11066000c6de8db7028e36ac09b816d1b49051e23291e0821f00dc087814680ab167402a410f806a043a0a3c0f71889047621b832b217a2132087c0f7016700bc2ce80370006317462c805588d6043c9014041864e20fc68a4037805e00dc2cb80b3007611bc88090b3105a21f40208def016600bc01b803b0b2e11bc859882d10fa0104413883306e6377c02a832b1b9902ce08e84b7016600dc01781471bb6481c42d887b0082377a0a3c11d006e00bc614814722320864903886110b61f8443d8041098233944458ca2843304dc6e441479072217443e9207008237ba09bc53b2505047601b802f023a36c4903885b10f601046db411d816636ac01b8003005e14ec6db871308e2480c43e88a511ca349408e8c5704aa12c45fe40b3805e00dc234853d1572210c43e9203016636da08ec5390a7614dc5ff8bfa816711a429e8ab9108621f4901885d240e0862040c83318524a0c6e44037800602046de84c1195600dc6fd81b900061304655802f223212dc6768df305e23324903405589b212042168b1d023a155402a4081805e000c0408df3240e2174416924d1bf5)))) (q (q (q (ReplayFast.packedGroup 6 0x211c42190870f4e21f445080ad0a66039c2a384a10ca6185a0a1cacf027104f613b825e823f44647178e791c3630a438982f104ee222c7368e5104861f742f88e5b115a08042a086950bba390c1798bb081e312dc078811f08ca11c46148e6c823f39d42348c29208503c630884bf22322d3c260811f01e213946a888b5027a11a40828bc10fc2050c2dc8c29045a100c779904b015619ac30987d4828730a47c1413d8806415c70e8e7d1c6238ec614888b020608b41308057088639ba08fc46508e203e408f8135185238b209ac2770321047e6148e7281f330a470c40f18c2212fc88c8b4f0982415c078846903f6041408a866b0c961b3c11684690806130425b82770ac61f5c42b80f9099235443d98613111e13cc2dc85d302de036474e4115820a0bc46148ef2820b30a47ab40f9985200d2078c611169e415c70e8e7d164238c4081866b05e249fc1638061a33605bc03040e99e82064480f409f80fe1c5407c405d8f4a1edc0dc847100b9019e7ff81911e6d01864be84ac8083119c24b403b81e203a476780611c26019c762803b008210ec1a1882720e23b34268805b15be3a8c3ad8e9902b6027c3c940e98082169c0828ec90c22018470980671d8a00ec766846d18fa10ec33d88310f4e045402d80e91d321d6c2688ea3079a3b0a074c0870cf620c43d38beb104e421c8388593007611b42dc827500ae0a1466d8b051076159c0ce876901d2054435b863b026e13f42fc8450822b018470980410b4e0414764808700ce3b14766867b10621e9c5f5882720e2164c21d846d18fa047c74c827519b62c1492b80e902a204540da411f80c2384c0338ec51d9a19ec41887a7104e421c2c980410b4e0414764803b08da0ff43ad91a91d4608c42fe90d5079a11d476191af05f63b1c75885b723ad03c6030811e80cf4464020cecd00c2384c0208ec508da37b4742404180c2384c7428ecd00823b3c13b825f1d9230a476380670ca60aa2033c0411d9e3a140308e131d9a09dc12f8ec918523b1c5e087d7106634440fc8c388083198c033918300263a8c0308e1309aa3a1476685630fae1f7c41990870f4a04d4764846721aa01040784135985231846e78ec6823f05ac0e5406186fe0184742811f1d8a3b34767846b1bd9018608f8ec51d9a3b3c23585990876107c83d811f1d8a10ec76780611d9217c4766846b00b61c4c0a1865304960b747678ecd00b61c4c08f80611d9217c409a8ec508d61664207882d115a075c34a866d0d9e3ac417d8739049d04d608f8ec51d9a11ac2cc824b083e0b7402d8713026a050c2f085df225104d645388a5105e22b4102840e823f49748d2805b096e02e208ec099008e432a08ac1ad023902e63458ecf1d96016c05c8ec725a63a1408a87d70ac504569698e85045a30a476485f11d9619ac201858f210e223c2dc8e99235e11d48e08ecc817310e42db8059017220cc0b488b11d4611d431091191d923b34742822d0b7902e63eb856322323a12057c5dd16e9027e14781a280d7087c1804027843a479c01380b902b20762034c3c30cc643ea033c06b25d6019c3c281e480cf198c03592eb0c0a23ec3168605013e2b741f88b5b07e6127c03582b9054647641da83bf0e4e0b2427d91370a26137c0098287098e2afc13d404b920e1d9a020c0e7009602ba01bc4ef027213a401b817b0436199432f82b30ce60bfc03480450082122409d843100ce0b3440083e5222d0106159865f0cca13a4339806909de04e410d803702f6096c0c0801900820b345ad848d07ca07fc2c1845b061212d444490a4808300dc277813903ee038c0c0821b16c2075201bc21b09de199432f8019056600dc09f84e90272098c8a688c3228a0574034815b1aa201042468721053a141c744908b13c501a6023811480833f5c0c24037806e13a41a38d510ada46440ad403789de04e409e866522d2197c0118955155a011c5c3401989da01a4125866300820acc11d806f198e1b5c36c877d004613c40bc813904e2255408f82af0e7600dc00c411f84964b9c15a8b610d860f7417082e280df011c90880bf09da024c0894041856608ec3be8041008e12fc05f84ed04721b72020c2b30ce6056c56182b30efa198c034824b25ce030411d804100de0ad42b481bf039e0a7c276813908ea13740f58b45029a2482037c2af047613b45c34041856619cc3be804102b501a6353806904761df41598023078a13b409c89550ce602fc020804702b501a6276877d05660304339835b0476008c09c827112aa0ad405f81350e76011c36c86d7052e3a241744067934e197c331823b00ce0acc0bc8777056a01a418a84d909b613a4263823d0d521b9c159815b05a225cc484406980de25bc034822280cf269c3bb8663056605e432f811f003e08ec8ec83f507de089c03391e50e724a1c484868b02ca0d9c274821115fa287c0ba8af4844709fc4b782cd23c9084610886630cbe1ddc15986730182007c09c848902f2047c037822305a225bc3a884db0275088e15980c10eee01bc45a81a50ce618cc0ad8f4b0dfe008c32983e3055e0fd41f78067250a0754032908d1e0a0e342f9802d0c32229c454882f102e333c1d6836f12e9084633187771aa2419c11182110d5216ba11dc1ef056605e20f7c2b30ce613b409c848909ce3544159877d0276) (ReplayFast.packedGroup 6 0x211400b8015006a39e47178e1b11161f7445687d7210e09dc17885911cb61c5c0dd83210a821a5425385650cce390c367800b0012114c72884f500e2133407382b308aa41a2038c1bb154601c416c863f14f502062668abc80a31304006805101a606e40de803500fd014626081d9008300d4006403983b200d60a184890cc62d0447d862d09b61cb413c400d898212dc00084bf006a003482991191ebe09dc88c8f5f0b3e39dc77d81b918520104822400d806a12dc0009119097e13040288d510c66415c0ef800d1d263d9c788866b045e015c04081030806021c4398110801b130488c8001097e00d402884b71aa218cc0ef905701422d3c0a184751852022c27b800d01a6143c596400d834a06e401c8e9f00ae16e43358403010e13dc0068c2d089a17f475f88471d5a015c11687970fc2003c5828793081603ec192828f06fa3b72050c4c10002446425f84671852022a028c4c1006a12dc0009119097e132402880a104ee077a050c4bf2232000425b803509821324028905709d21394614808b010e119c27b80a100b600e408181b90a1e0bdc5f18a890f4201d405640a189ee119c043866b0952216c420844d08ea04e2045d04d04ee070a028d057169e38cc7498f670372040c33584ad10c2216442d87b90f4e1e2c420887b10aa04a40b98051010330a47ac4051810e119c27b8d1f015a1134298852d0aba01d434892a70bc900e673f81f300b500d625b8001223212fc73d8f6320aa413c33584c11dfe0bc40818035099212b40458860806b040c20191191ec600e41168d511f0e22d402b88dd0fae215c2818787212a3ec404384f518ae4122000d119097e12dc2608035008e46442b68cd900a20284000805b1eca30a40a18f5b08ea119427b91c1108621f405587191e85000625b803500a2028420191910ada33642c680470982446433580811d2233840828143020600c42f88475015603dc79f8c7105de1c543f48f1b238e083445b88bf046202440d386570caa02243c3888f0f6e13fc00085b5000502066148035232215b466c8047015612dc01a8051014246442c684c12232106c0a1847501023a3447c8f3c815732dc06a8293085e02fc06080dd059902868c8858d008e446425f8f611eba1c4c61481431eaa11d423280f718e23c6486a908711424222028c035232215b40238051196e0172040c4650141017666c802f05260302028c4bf096e130401a9191028611d4614822d0b1a446420d805d015e02046d980510156016c8258007020630542f8867701761f5a02ec4bf0c221ce425b84c1006a46440a1847518521634058805d1ff502c661491910b1a446420d80b101564002058d11911fa01468c8858d00a219ac38986991182022e3f08c14810312fc25b84c1006a46440a184751852163488c80af01160144040807f01624962040c03d0352064487b908c80a330a48c8858d00b6040c028901b04ee0bac4ce4051807a040c11680470be213dc8e0884310ba12ac264849d00a226fc04880810e0e3e6a045c403058208b420d80ab00b6412c6ff9025020600f42f8827705d649fc253824902e605c40d387d720e202ec3378053021a200c1968b0521ee3e22029c05301160e4a05dc8570806223c25685b9099235447c440ab880608b433580bb00fe405c4bc8d910206222c2f880ab0fae1f74447870b0e02215c45685b30b6a12b40878867158e49fc69c8ab08177239c058c8c10fc24432057c6110e72017477c90512086407413b803d05e2222c2f887150fba04c445686530d2a1b3c127405d80ba016c8239021010300f417592ce80bb020460a87dd0fb62054451805c81030bc41768ed880bb09dc0198713048e1f7445686990d2a1594359866900ba3b6480a8465040217745f4405d8da609dc019871319e231b432a85dd1bb23bc404080d90376206c0b98298806b047c07891190982415c25b84bf1852050c23a803501f202bc02d81030372079c0dc86111eb62d3c2b1827701621f7c02e807516e902be20d85970cd60284077856304ee1f7405d88ad015e1a4a077c7130cd6165c2018e8d183a040c0dc8f331e7a471c1f782dd13b203bc26484e909ce12b41b2905b10c20c947868797160903be2cb8d511e1a08bc2dc805701de1f942b5878d0f2617b48408083051e0a22077c1b90e2622b43da887d0d2604a459786cf01dd03e63089119083623b407c8e2d014238d207cd11901f239cc1a891c081f31844476841b014204d407c40a18e2619ac2f884f72382210c84388ad10ba21f44508693095e12a429585310c2e1ad4083820f19d500d620190570c22106c01a88ed1c3a39f462a8b211c6239bc44580ab02060bc4335822d0be21f5c3f0870b0e0249fc3ea885702e216cc2da84ad09ae21ac05040358806184401a8b4f1d223d947ab81030cd617c40438ab91086217425684c91aa23c3c117920c806b00d48258351157100d601a91931782222c17388b512f643dc75e40358cd6106c3eb87df210e215c3db8ab9006a3bcc08a80ab11a60f2c84d864b2346067c69c411f898212dc88c84bf023e39d477c90511eba222c61481430fae410c23a88b8823f12fc88c84b7098203c408f813d18523d548238ef1048a158a09ec4bf096e13040789119023e021c2f88611169e415c09e8f61063a1c4c0a18475089e)) (q (ReplayFast.packedGroup 6 0x13b44838e25006a0e5401c80490b9d00e62788a0a806b23f419181d91762034c583897b150e01ec5598b4f1932023a00bc6630b4a211400b80130022000450080390942126c2a9803513fa1cec327860308b649dc3778232806b169401c84a109da211400a84bf22321304000803d007600d419185450c5a353415d403d80720aec2d280390942154c4228017097e0fbc59e403b85761e145ba862d0a8a35344038b530bba2ef201cc0b5138604e407984e7168100ce47e832316150086010809710e900c6324864701c900ae0158049005f05bc508402b80ea151c01585e1131d00ae1d28b6f056628c200dc4c103b1002e1ce92510809001e5ba85e31719001644c91468007330400184b7023a143a001c001097e130425b8cc1000e069400191910ade16342b69119008e0294871801b0056002c0a780f7120202fc041802f000a08b4018805b207e4144081803d07fe01643c84031806240e477c8faf2086016421c82f1094e03640aa8b5901fe05b2002c0051d2100c647f8eeb08721164154402f916a32e44bd402b898200ac660401b8982330400d802ba50e011c00080f700de0bfc05f8221043608e46bb401ba32215bc8718001097e130425b8cc1000e15c488c8047039a002c0fe802f003603dc480802b07de01ac17a82b680570f1c0158381100e256a017c00b21c60edc1de85ad0dfa00ae0fe80f7022603dc27284ef0aa60c1c015823d0cbe061c15d402b83fa0d04168401b969a2d1c28e8b54800f46442b791a5008e162439c8971003e002c87181fd001100160188f5d1eca3d5c78d90811e9e100c081866b0b6e0244118857c8007330400281fd232215bc25b91a5097e000400380030b1225c400f90e30013123409c4007898200140d291910b1a15b425b91a5097e446400080f7000e327467c800911fe10e481d400988724102003d1190c6633bc65c833d100e031c16f4003a23212fc26091a5096e46442c68571000a069494380090ada000c319827719723cda001c40309824a1c0d291910ade16348d284bf2232000400382dd076e16b400d8e931ec633a47b38f511e3a040c01891c70cd6426c2db805904621c34381809b0f62154433884cb0112223c04685f70005006e0198c150fae1f743ec8833115a1e2c6bc805b194e3bfc776866b0f661a5c2db8059084a4b4438687030da218e409b4007898207f40f691910ae212dc8d284bf223200040158f6720aa016c820801b20060b940a580068057130494384b7234a4464000802b1d263d8c0338ca124a2256a015c1a503fa07b48c885710b1a469488c88ff1dfe3bb400d85eb022e0b5c19980b88037082c5d88bb701ce1474075850f176500268298f5f1df60bc413b8ffd094e03ec0808fd905e62542002d1910b1a12dc8d284c1097e44640238001001206940058039207610e439c800480170af40e682fe800b001401c904f20a63d7c38b827716550026023802f018100160059026800312fc88c8001096e13040048047234a46442b6858d19b2001400d80ab005500be07a80c2805700bc82a805b204e06ec015402f801600bc01d8e9303763d8a01dc00b05da19ac019827704821ecc3eb809f10ae040c0308980807300ac017800b9e8209dc005402f805e0bb41778e92805f00bc749809f0066028a017c02f11f23d8a017c10304ee129a015cf6700b6409c13b81030289006e00491910ada13945678431092219ca005d02301d201fa002c009234a12dc000800509ca35447c291191ebe12fc82984c11df618cc46e87d720e22c141928acf232215b421880e109da33642b88c29090e154c248855505fa32d401787390a1e1d7c88a4005801227e400491a50002446425b8f5f056609dc0a184bf20a6130477d888b0fbe1edc178904f232215d42c6856d008e07bc005801b012a127402e84e9203e1ce438b8004801702f40d284a7025603ec0b7890f0055002600685a5108a004400b800b001100d6266831e80172564005866115ad002e09d84db0506151418640098012003488c84c120ae000425f800b006a00e401d82ed0e2e028a01dc05b040e040c175812f0f6a1f7413b82eb24bd00e625f9119098200340048001001600d40ec85a5108a00440cd803903e6398201cd11905e20644322908d0b92419c1358d510c86139427484e7160e0dac4918ac0806b076401a82c501a500d601a82031c1900d60dd80d2801707642d28845002644640058e311e7e07d4748400b80162b1c17582ed00b5002e82b841b0016066c4bc9025020623743d9866b0b3e1f5c3ee927f10ae22b484a84ad15621b8c69c86d321b22192005c00b00b639f408189f68017415c20d800b006a1ed43ee8c14801719ac0ec90571c3a09dc32586d30da200ec06987b30e0a1bfc70e840b0fae215c83f8c9f0b3e06cc0d583a104b23af401c800b020e32147558281226217dc147814711e60a448a840399c3a167c33584af095a13d426487a31aa23bcc8a88057137500d633584030206426c60190b7025a06bc62a8b2102e230543eb88572336425425684f51a721e8c4368e6f00a602ca004c00d098212dc88c84bf001241447ae8ef90b220bc444587df0f6e01040ec901d1cea06dc27c812b001603147fd80e700ea0202004c00d098200e40a1847500a212dc6148e6d097e446400684c10b4a) (ReplayFast.packedGroup 6 0x10e7ab8f6308d238c2020c18f142a042404e81eb0f1d00fe30784bc807b01341b5403ba3ca0942019c3b7006500c627980011965007601f86a2802b07dc8ea40118302002e277801506b2004483a82af07de0d4c1af822516e600ec00e800b021627547a284d301ca16a4244848513324b9c4718b748017089400a835906be007485282af06a60fbc008907502f605fc4f182690d1605bc27484b900162bf457c819315ea2c7c57f876b042e01141e481a10d49002e84688b5006207841e4800a8063178c5d18663256500760bd835306b200540089075055e0fbc3c18225097e00c40ec801d0cc60764069869f0d5205dc8f2892304522be45788af70a3614d2018c01116e6089417f401589d2010c11283ef06b21e0c1a9801120ea0d7c277803b05c200c48c080d3055e0b6c0bd803d009e00540208046809f0b8432e82570082046c023cafd0e7e2be2021c011044a2dcc0bd82fe808309dc13a80de80772d4c4638ae8802b1e0c170897f006100465b98011006e0302008c4ef00760d4c1af8359008209340a084e90ada004421882af002a0fbc3c1824d0ae20b5c2b686cd0ade42ac12e911916e60b7c05b82710272078402d838a80770d6402083ef007501061f78015055e0d4c00882670282013c25f878306b22dcc0ec84ef0002034c138822907ba2e4a01ec2730df205fa015caf914ae2ba457f802b15e100c6018827c8037000c00d403185a600c418740298682018a007c04714e601545c8800f005228e4276804916fa2e7c6b78b6e8053011c02e8a72801f011c539803d171601545c88153135a26a45cc852500ca01440148ba121721d944a1888111060494091880b117a003c5cf806907aa1b9440c8b0d238a06241d09097216a49b404488b6801f42e444288831092220443788671286048c09285250d6a0a6c346868f248a34e402c84390b6e01041e5886110ba003c416856b014e105422284728083468c2a6844107a500a60288b51173200f45c5852500ca01545c8804714e608240a989ad13521bfc0208b95031601845cf8407008a42ec2a580431102049409188670b22212c69c84a50d32016421c85c7116e10fc61880cf005101860288b51173200f45c5852500ca011c53985db00c101465cc803d1716149402a8b91008e29cc0a981270a9500f65c580d300d62e7c01e8b6f043e45f45a880511742007c350832923b20f045cc8b9506aa145c0c691e700760b4c286405181a601ac5cf803d16de45f45a884ed00ce2e6201ec06b173e00f40288ba0807b034c00f803c80a301442768b9880d71b3c5064069808e29cc3bf8b6300d22d441ad83b102320182034c047051a29ca033c04714e600ac5be406583ba2dba02ac05509d229ca02ac05500c328e402ec07315f5015602a804916dd0156272803c80a317645c54043903e221486e822b16de01045ca403d865e2e62019d139004e16c2017c02f006600f41e091d900a2007c57b851715f100f60178033003e263a019c03d005e2bfc28e806100ba13bc019867d0332019a019c06500d613bc10f8067096606640219273049600cc574806900aa12e4287809908ae123c1f78615124101a61f782b680cb13bc0a484c100ca009c644878480cb13bc03285d700cf28ac52f8075164d01961f78d2314290186030805d80ba2bfa030c03d057e2bfc01e8af1091e13942768afd0ec213bc0308a0f1442289c51482131a961074436847710461c5c1f5406189de3f32028c21f0332175c01381d4807b00bc01e85190332018459b8b7314ca08541598b3b00a218544f882ad16010146028896a80c300f402ec52315f100f615984ed049e00bc2768afd00922dcc159851d007a070403084e503320144578805d103e219c2ee8b33087234e2030c061164d014610e839503aa05244cb402f80a20e2401782b300ca14a454b84ed08a901960288389005e0acc276824e805f0144017838880a3033457c805105662bc42768ab480c3177459a405180a2147c030806500da0304033866307de0a52033c66304aa12fc50a406580ca288458c84ef00ea2962032c06509de295a032c4e509da2bf40328a291ade288a032c07515e101865158b2709de01d452f4051819a2a740288061056615fa030c4ef0d02292a028c0cd09da2a72013c1790292073c0e2802701aa059c02481da808b48dc8ad90ba80430d741ac84ef131e178c4c940178496269c034914f25a6197c1598045017e024c04c8023134e19cc1c68c71049601341818313083e437c15a82d10ada09b4028802101961d5411089a50542257c00b8073148d0086125804d0566269c33990df0ada011405f8093060631c4168826d01320bec4d290a7068e1372009c013004100d61dd803480bf05f40b1405d842637d2018c2b30061016e0fb850a80af1dd454640538c9a15ca028c2370265011e2778b73094100be277802f14ad01063778586807b298453185dd14b500ee8d491fb0e7100e68898a50806b434415981630e6500ce9558064802f0acc5098a5d00ee2a12003c007002e2c8c1598a2509de2a6a003c035000d005e1598a0b007200cc88c84bf0982000c00b805f15261ce4191826f0c8900ce25f84c112d20e5488c80328073130425b8001006a2bcc15791191e12258c3f5837109e500d600b86cf2232000c00084c1097e))) (q (q (ReplayFast.packedGroup 5 0x14c7958319005a13a41438019097e003486286ed002900661b189c1063200b4263807d00460ce401f88e31369004e27783c30025003e09f84ef005a086c00785b1002d004e00b813f0016008410d80330736004c795895b15c1004e0098003827e002c00b8021043600cc1cd804d05ba0694016816f03b201fc032800312da09dc32c8f3a802f04fc0058017072a01241cf4017802e04fc10d800b078e065c00981d2802f04fc0ec8017073e065c03f800b006a006403140358876000c79d86650cbe09dc3fc855713ad00b6331805c804f3df4037899e802733040e480130306009c01a8b60802700ec00c8665004e2d841f78cc106d60da400982a5043213ca009c03b16c219241f782cd066e0cec009402780762d843248bc700be0fbc6608027034a13bc247878100060c2c00c836b06d20b74179801d005a0b3419b8085002701c40098316805b0c940fe82a501b610cc016892903e208d40334063803a01aa007c00f00c5015e007805680e7003c06b4071801e0b42037c00f088d01b60078a948047008c528405f801e19ca01dc00f02ad00e60078a1e8053003c51d401f926211c44d040098cc600a44cd803b0dde438c00489a7003e476400189a51369002615980c10052009c48492870cc61ce4159805f003e1d2c00c899b0dde00ec87191e500721ab4157806b0696337c00440398cc600a439c899b0de200ec2d682b300be006401182b521f600e40354029856603040148019003e27040e681c907860f04035836b111a00d6071813880530e543bb82b30cc62814060801725ce00d400f89c1039a07241e183c1000619240ad8265054a0b3401490c5056e01b412989a512c900a6392802900f901b633190c50b5e1bb437786e721c61cea035c36700220d8a033c43b08723f0a012c4ef00d10076012806b16ce0074034801100cd007600e804f89e201a200ecb7b01a601a4107801d001e05bc157804f110e18c45198b3f0192071c076404f87521dac5bf401d80d62f5c565806d003a18c444384f101a20ea200ec06b1596003c0368bd714862f540548a0303c613c4068854f1cca048400e834f03610076036914d003a013c0d8406d801e01ac5218b1900e629fa035c06909de0cbc5bd4069801e2842033c15f04c501962ca858f1e81018e86883bb00be1ce2030c00f057d017600784a080ab003c02a405b8bc62dc202ccb69171a43345c440579442458c5164055946a2dd403b8af2809f351c5404005827e0012024c69d032e0e5a007c04f0092138c159800e80a3456402b8d76809f0124271898e801f003c2f087f4808f264403c87f4808b0cc41fa83f705b5) (ReplayFast.packedGroup 4 0x240008395001e004c01784ef006a2acc4b64017800e0ad200ac023006d003e00681e9002213bc4da400d80aa00143318013001e007c7ff4007800a000439d8138800b0034002801b0042001c006c00d004200540f5400d800a005c0068068802f006424787f4800b001400ac481003100160108005002e1372002c3950032123c01080130cc600cc00a8481000a130425f889900a22a3c181802a802b00cc00c911900423c24247864700260014332803912c60abc00a4039897e012c01840338042001e00391190026198c0198a07098200e2019c0190042001c0178481006500e64bd847103e62aba01bc48f210600bc0008013156600d6036802f00ae46640548a9c8067004c578802d80e62aca010c04f004100a62f1802316a60cc44034021805a0084019802900ea29d2019c0330bc600e2019c0750bc6295a010c019091e004402c80190006034c008802d091e008402d8961130d00b600c848f16f62dd4034802d00060332016c06900221a8a011c0130cc61892010c02f16d900660128138802f004c0204015808e263a009c069006e3302007c01f1262119c7fc400d80222822005c03d120900261ac80610007002c09f81d9001213bc001400b827e086c2778013002e00240e98195001613c400787770272191c1b187f91382)) (q (ReplayFast.packedGroup 3 0x5c004c4bf001a03f400984c120ae00040018161001e076400482dd0196005400c802309de002a00cc00f001a03f400080130982415c33180050006076416e84bf0196005439c8161005e13bc02183690016090419282cf004e1f5c4cf90710b82404200ac00d000a004c3318653055e0114011802f00e6010c55983a71c75002600180130982076400784bf0002003407e816100d6018c014802f0059000e03484ef00d2003400183ef072a03f40078139002a000425f800d07de05840048363003a01a41ca80fd0ac246c45a985e313dd00260068069069e003c00484ef001a03f400389630045002600683ef00d2) (q (ReplayFast.packedGroup 1 0x4471800e800300340b08009000e0004035803100220ad2000c0130006130400080050cbe002409c848d03a212fc00680fd20ae003c16e80cb002a) (ReplayFast.packedGroup 0 0x4a017400286630026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28709 : (runProg 6 (evenMask 217) (s28709,get4 s28709 0) p28709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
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
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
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
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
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
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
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
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 40] [30] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h4 h22 h28 h52 h84 h86 h88 h100 h102 h104 h106 h108 h110
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R (R Z7684 u28 28) u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),Z4704,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5810 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6698 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u4 Z167 4),Z3758,(R u4 Z167 4),(R u4 Z167 4)⟩,⟨(R Z1048 u22 22),Z5008,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2004 104),(R Z6124 u28 28),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2952 113),Z7037,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3994,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,(R Z5221 u84 84),Z1322,Z1322⟩,⟨Z2314,(R Z6248 u28 28),Z2314,Z2314⟩,⟨Z3182,(R Z7169 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4258 u22 22) u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1480,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1480,Z1480⟩,⟨(R u113 Z2535 113),(R Z6490 u28 28),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),Z7360,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,Z7722,(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R Z4773 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1786,(R Z5938 u110 110),Z1786,Z1786⟩,⟨(R Z2779 u22 22),Z6900,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3810,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),(R Z5071 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6154 u110 110),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u106 Z3003 106),Z7067,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z459,(R (R Z4058 u22 22) u86 86),Z459,Z459⟩,⟨Z1339,(R Z5267 u84 84),Z1339,Z1339⟩,⟨Z2358,(R Z6304 u28 28),Z2358,Z2358⟩,⟨Z3203,Z7216,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4294 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R (R Z5416 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2551 49),Z6532,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,Z7451,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,Z7796,(R u1 Z45 1)⟩,⟨(R Z885 u22 22),Z4848,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1879,Z6060,Z1879,Z1879⟩,⟨Z2829,Z6961,Z2829,Z2829⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3849,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1235,Z5110,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6186 u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3050 127),Z7106,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4124 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1387,(R (R Z5328 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6406,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z7246,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z694,Z4376,Z694,Z694⟩,⟨Z1542,Z5562,Z1542,Z1542⟩,⟨(R u49 Z2610 49),Z6566,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,Z7587,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z941,(R Z4934 u84 84),Z941,Z941⟩,⟨Z1930,Z6098,Z1930,Z1930⟩,⟨(R u88 Z2900 88),Z6991,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1294,Z5184,Z1294,Z1294⟩,⟨Z2235,(R Z6217 u110 110),Z2235,Z2235⟩,⟨(R u63 Z3125 63),Z7128,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1441 u84 84),(R (R Z5359 u22 22) u86 86),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2516 49),(R Z6450 u28 28),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3265 63),Z7282,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4556 u100 100) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5755 u100 100) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 Z2666 52),(R Z6616 u110 110),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3496,Z7632,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z7691,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4724,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5828,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z6711,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1072 u86 86),(R Z5024 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2010 104),Z6128,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2958 113),Z7043,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4010 u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1326,(R (R Z5225 u84 84) u100 100),Z1326,Z1326⟩,⟨Z2339,Z6256,Z2339,Z2339⟩,⟨Z3186,(R Z7176 u28 28),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4266 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2539 113),Z6500,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,(R Z7394 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z7735,(R u65 Z32 65)⟩,⟨(R u79 Z793 79),(R Z4778 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1809,Z6034,Z1809,Z1809⟩,⟨(R Z2801 u86 86),Z6906,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z262,Z3817,Z262,Z262⟩,⟨(R u88 Z1165 88),(R (R Z5077 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2104 u42 42),Z6162,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3008 106),Z7074,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z481 u42 42),Z4072,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1356,(R (R Z5273 u84 84) u100 100),Z1356,Z1356⟩,⟨Z2368,Z6316,Z2368,Z2368⟩,⟨Z3214,(R Z7223 u110 110),Z3214,Z3214⟩⟩,⟨⟨Z678,(R (R Z4301 u22 22) u86 86),Z678,Z678⟩,⟨Z1519,Z5509,Z1519,Z1519⟩,⟨(R u113 Z2575 113),Z6538,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,(R Z7464 u110 110),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R Z7813 u110 110),(R u65 Z69 65)⟩,⟨(R Z889 u22 22),Z4894,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1887,Z6067,Z1887,Z1887⟩,⟨(R u127 Z2841 127),Z6970,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1257,Z5137,Z1257,Z1257⟩,⟨Z2189,Z6194,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z7110 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4136,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1392,(R (R Z5332 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2470,Z6414,Z2470,Z2470⟩,⟨(R u127 Z3249 127),(R Z7253 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z705,Z4408,Z705,Z705⟩,⟨Z1549,(R (R Z5608 u100 100) u102 102),Z1549,Z1549⟩,⟨(R u113 Z2635 113),Z6579,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,Z7595,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z965 u84 84),(R (R Z4940 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1934,Z6103,Z1934,Z1934⟩,⟨(R u49 Z2917 49),Z6999,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u4 Z354 4),Z3885,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1298,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6225,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3140 63),Z7136,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4208 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1445 u84 84),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2521 49),(R Z6456 u28 28),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3269 63),Z7296,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4576 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1629 u28 28),(R (R Z5760 u100 100) u102 102),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u52 Z2670 52),Z6627,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3517,(R Z7642 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7701 u110 110),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R (R Z4735 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1734 u42 42),Z5886,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2753,Z6888,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3769,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1141,Z1141⟩,⟨(R u104 Z2065 104),Z6135,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2978,(R Z7049 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z437 65),Z4028,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,(R Z5232 u84 84),Z1330,Z1330⟩,⟨(R Z2344 u110 110),Z6272,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3191,Z7186,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4274 u22 22) u86 86) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1497,(R (R Z5405 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6517 u110 110),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3325,(R Z7433 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,Z7746,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4788 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1815 u100 100),Z6040,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6913 u110 110),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z271 u22 22),Z3830,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u88 Z1218 88),(R (R Z5083 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2110 106),Z6167,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,(R Z7095 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z485 u42 42),(R Z4088 u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1369,(R (R Z5284 u84 84) u102 102),Z1369,Z1369⟩,⟨(R Z2373 u42 42),(R Z6334 u110 110),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R Z3224 u110 110),(R Z7228 u28 28),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z684,(R (R Z4306 u22 22) u86 86),Z684,Z684⟩,⟨Z1527,(R (R Z5542 u100 100) u102 102),Z1527,Z1527⟩,⟨Z2594,Z6547,Z2594,Z2594⟩,⟨Z3412,(R Z7484 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R Z7839 u110 110),Z88⟩,⟨(R Z914 u84 84),Z4910,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1896,Z6079,Z1896,Z1896⟩,⟨Z2855,(R Z6976 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R (R Z5148 u100 100) u102 102),Z1274,Z1274⟩,⟨(R Z2210 u44 44),Z6199,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u52 Z3073 52),(R Z7117 u28 28),(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4156 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1424,(R (R Z5337 u22 22) u86 86),Z1424,Z1424⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6434 u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),Z7263,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,Z4452,Z718,Z718⟩,⟨Z1553,Z5701,Z1553,Z1553⟩,⟨(R u52 Z2654 52),Z6595,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3464,(R Z7608 u110 110),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3735,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z973 4),(R (R Z4948 u22 22) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1944,Z6108,Z1944,Z1944⟩,⟨(R u49 Z2927 49),Z7014,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3976,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1308,(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6230,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3154 127),Z7146,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u4 Z567 4),(R Z4231 u84 84),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1456,(R (R Z5371 u22 22) u86 86),Z1456,Z1456⟩,⟨(R u113 Z2527 113),(R Z6463 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),Z7321,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4616 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1646 88),(R Z5782 u100 100),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2706 49),(R Z6660 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,(R Z7650 u28 28),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7710,(R u65 Z23 65)⟩,⟨(R u15 Z768 15),Z4756,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5915,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2775 u22 22),Z6893,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),(R Z5067 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6140,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z2990 u42 42),(R Z7056 u28 28),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z4044,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,(R (R Z5258 u84 84) u100 100),Z1335,Z1335⟩,⟨Z2351,Z6288,Z2351,Z2351⟩,⟨Z3197,Z7196,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4282 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1503,(R (R Z5412 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2547 49),Z6525,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,Z7442,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7783 u110 110),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4796 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z6054 u28 28),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u63 Z2814 63),Z6921,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,Z3843,Z284,Z284⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5102,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6174,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3030 63),Z7099,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4104,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1376,(R Z5310 u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6346,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u110 110),(R Z7237 u28 28),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z689,Z4316,Z689,Z689⟩,⟨Z1533,(R Z5554 u102 102),Z1533,Z1533⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z6556 u110 110),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3420,Z7578,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3699,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z934,(R Z4926 u84 84),Z934,Z934⟩,⟨(R Z1920 u102 102),(R Z6087 u110 110),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6982,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1286,(R Z5155 u100 100),Z1286,Z1286⟩,⟨(R u108 Z2217 108),Z6204,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3113 108),Z7122,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4176,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1432,(R (R Z5346 u22 22) u86 86),Z1432,Z1432⟩,⟨(R u49 Z2510 49),Z6445,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7270,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z722 u110 110),Z4470,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5714 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 Z2658 52),Z6605,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3489,Z7621,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3742,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1023,(R Z4981 u100 100),Z1023,Z1023⟩,⟨Z1990,Z6119,Z1990,Z1990⟩,⟨(R u113 Z2940 113),Z7026,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z3984 u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1318,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1318,Z1318⟩,⟨Z2302,Z6236,Z2302,Z2302⟩,⟨(R u127 Z3165 127),(R Z7159 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4248 u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1470,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1470,Z1470⟩,⟨(R u113 Z2531 113),(R (R Z6478 u28 28) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),(R (R Z7339 u28 28) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4680,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,(R Z5802 u102 102),Z1655,Z1655⟩,⟨(R u49 Z2717 49),Z6672,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3557,(R Z7665 u28 28),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R Z7687 u28 28),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4708,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5813 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6699 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨Z1049,Z5011,Z1049,Z1049⟩,⟨(R u104 Z2006 104),Z6125,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2953 113),Z7040,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3996,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1323,(R Z5222 u84 84),Z1323,Z1323⟩,⟨Z2318,Z6250,Z2318,Z2318⟩,⟨Z3183,Z7172,Z3183,Z3183⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4260 u22 22) u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1481,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1481,Z1481⟩,⟨(R u113 Z2536 113),Z6494,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R Z7373 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7728 u110 110),(R u65 Z29 65)⟩,⟨(R u79 Z789 79),(R (R Z4774 u84 84) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1787,Z6030,Z1787,Z1787⟩,⟨Z2781,Z6901,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),(R Z5072 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,(R Z6155 u110 110),Z2083,Z2083⟩,⟨Z3004,(R Z7070 u28 28),Z3004,Z3004⟩⟩,⟨⟨Z460,(R (R Z4060 u22 22) u86 86),Z460,Z460⟩,⟨Z1340,(R (R (R Z5268 u84 84) u100 100) u102 102),Z1340,Z1340⟩,⟨Z2362,Z6310,Z2362,Z2362⟩,⟨Z3208,Z7217,Z3208,Z3208⟩⟩,⟨⟨Z669,(R (R Z4296 u22 22) u86 86),Z669,Z669⟩,⟨Z1512,(R (R Z5417 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u113 Z2572 113),Z6534,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,Z7453,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R Z7804 u110 110),(R u65 Z66 65)⟩,⟨(R Z886 u22 22),(R Z4849 u100 100),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1880,Z6062,Z1880,Z1880⟩,⟨(R u127 Z2834 127),Z6965,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3854,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1236,Z5111,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6188 u28 28),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3051 127),(R Z7107 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4126 u22 22) u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1388,(R (R Z5329 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6408,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),Z7247,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,(R Z4384 u100 100),Z695,Z695⟩,⟨Z1545,Z5565,Z1545,Z1545⟩,⟨(R u113 Z2632 113),Z6567,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,Z7588,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,(R Z4935 u84 84),Z960,Z960⟩,⟨Z1931,Z6099,Z1931,Z1931⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6992,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1295,Z5187,Z1295,Z1295⟩,⟨Z2241,(R Z6218 u110 110),Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z7129,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4192 u22 22) u84 84) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1442 u84 84),(R (R Z5360 u22 22) u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2517 49),(R Z6452 u28 28),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3266 63),(R Z7288 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4560 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,(R (R Z5756 u100 100) u102 102),Z1606,Z1606⟩,⟨(R u52 Z2667 52),Z6623,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3498,(R Z7633 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7693 u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4728,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5853,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z6712,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3763,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1074 u86 86),(R Z5028 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2013 104),Z6130,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2965,Z7044,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z424 1),(R Z4012 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1327,(R (R Z5226 u84 84) u102 102),Z1327,Z1327⟩,⟨Z2341,Z6260,Z2341,Z2341⟩,⟨Z3188,Z7177,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4268 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2540 113),Z6504,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7415,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,Z7739,(R u65 Z34 65)⟩,⟨(R u79 Z794 79),(R Z4779 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1812 u100 100),Z6035,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6907,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z268 u22 22),Z3820,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1181,(R (R (R Z5078 u22 22) u86 86) u100 100),Z1181,Z1181⟩,⟨(R Z2105 u42 42),Z6163,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3009,(R Z7078 u110 110),Z3009,Z3009⟩⟩,⟨⟨(R Z482 u42 42),Z4076,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1363 u28 28),(R (R Z5276 u84 84) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2369 u42 42),Z6317,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3216,Z7225,Z3216,Z3216⟩⟩,⟨⟨Z679,(R (R Z4302 u22 22) u86 86),Z679,Z679⟩,⟨(R Z1521 u22 22),Z5510,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2576 113),Z6539,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3394,Z7466,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7814 u110 110),(R u65 Z70 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4904 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1892,Z6068,Z1892,Z1892⟩,⟨(R u127 Z2847 127),(R Z6971 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,(R Z5138 u100 100),Z1259,Z1259⟩,⟨Z2203,Z6195,Z2203,Z2203⟩,⟨(R u127 Z3063 127),(R Z7112 u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4140,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1393,(R (R Z5334 u22 22) u86 86),Z1393,Z1393⟩,⟨(R (R Z2476 u40 40) u44 44),Z6416,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),Z7255,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z708,Z4412,Z708,Z708⟩,⟨(R Z1550 u86 86),(R Z5611 u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2636 113),Z6580,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z7596,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z966 u84 84),(R (R Z4941 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1941,Z6104,Z1941,Z1941⟩,⟨(R u49 Z2920 49),(R Z7005 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u4 Z364 4),Z3886,(R u4 Z364 4),(R u4 Z364 4)⟩,⟨Z1305,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1305,Z1305⟩,⟨(R u108 Z2274 108),Z6226,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3151 127),(R Z7141 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4214 u84 84) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1446 u84 84),(R (R Z5365 u22 22) u86 86),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2524 49),(R Z6458 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),Z7299,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4584 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R Z5763 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u52 Z2671 52),Z6628,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3521,(R Z7643 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7704,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4742 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1735,Z5887,Z1735,Z1735⟩,⟨Z2761,(R Z6889 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z221 65),Z3771,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1142,(R Z5061 u84 84),Z1142,Z1142⟩,⟨(R u104 Z2066 104),Z6136,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2986 u42 42),Z7051,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1331,(R (R Z5237 u84 84) u100 100),Z1331,Z1331⟩,⟨(R Z2345 u110 110),(R Z6278 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3194,Z7187,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4276 u22 22) u86 86) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,(R (R Z5408 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z6518 u110 110),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3326,Z7434,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,(R Z7764 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,Z6043,Z1817,Z1817⟩,⟨Z2806,Z6915,Z2806,Z2806⟩⟩,⟨⟨(R Z272 u22 22),Z3831,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u88 Z1228 88),(R (R Z5084 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2115 106),Z6168,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3019 63),Z7096,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z486,Z4092,Z486,Z486⟩,⟨Z1370,(R Z5300 u84 84),Z1370,Z1370⟩,⟨(R Z2374 u42 42),(R Z6336 u110 110),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3225,(R Z7230 u28 28),Z3225,Z3225⟩⟩,⟨⟨Z685,(R (R Z4308 u22 22) u86 86),Z685,Z685⟩,⟨Z1529,(R Z5546 u100 100),Z1529,Z1529⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6548,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3413,(R Z7567 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3686,Z7842,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z915 u86 86),Z4917,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1897,Z6080,Z1897,Z1897⟩,⟨Z2859,(R (R Z6978 u28 28) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1282,(R Z5152 u100 100),Z1282,Z1282⟩,⟨(R Z2211 u44 44),Z6200,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u52 Z3082 52),Z7118,(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R u15 Z519 15),Z4160,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1426,(R (R Z5338 u22 22) u86 86),Z1426,Z1426⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6436 u110 110),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3254 127),Z7264,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4456,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5704,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 Z2655 52),Z6596,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3465,Z7610,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3737,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u52 Z974 52),(R (R Z4949 u22 22) u86 86),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z1946 u40 40),Z6110,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2929 49),Z7015,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3978,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1315,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1315,Z1315⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6231,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3162 127),(R Z7148 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u4 Z576 4),(R Z4236 u84 84),(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1464,(R (R Z5372 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u113 Z2528 113),(R Z6464 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),Z7322,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4617 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u88 Z1647 88),(R Z5784 u100 100),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2707 49),Z6667,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,(R Z7651 u28 28),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z7711,(R u65 Z24 65)⟩,⟨(R u79 Z785 79),Z4757,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1765,Z5918,Z1765,Z1765⟩,⟨(R Z2776 u22 22),Z6895,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R Z5068 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6147,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R Z2991 u42 42),Z7057,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1336,(R (R Z5259 u84 84) u102 102),Z1336,Z1336⟩,⟨Z2352,Z6290,Z2352,Z2352⟩,⟨Z3198,(R Z7198 u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4284 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,(R (R Z5413 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2548 49),Z6527,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,Z7443,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7785,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4797 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z6056 u28 28),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u63 Z2815 63),(R Z6928 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3845,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5104,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6176,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3037 63),Z7101,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z496,Z4112,Z496,Z496⟩,⟨Z1377,(R Z5311 u84 84),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6347,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u110 110),Z7238,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z690,Z4320,Z690,Z690⟩,⟨Z1536,(R Z5555 u102 102),Z1536,Z1536⟩,⟨(R u49 Z2606 49),Z6562,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3432,Z7580,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z935,(R (R Z4927 u84 84) u100 100),Z935,Z935⟩,⟨(R Z1922 u102 102),(R Z6088 u110 110),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2888 104),Z6986,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R Z5156 u100 100),Z1287,Z1287⟩,⟨(R u108 Z2223 108),Z6210,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3116 108),(R Z7124 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4180,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1433,(R (R Z5352 u22 22) u86 86),Z1433,Z1433⟩,⟨(R u49 Z2511 49),Z6446,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z7271,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z723 u110 110),Z4492,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5715 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 Z2661 52),Z6607,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3491,Z7622,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z163 4),Z3745,(R u4 Z163 4),(R u4 Z163 4)⟩,⟨(R Z1044 u22 22),Z4991,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1999 u40 40),Z6120,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2943 113),(R Z7032 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,(R (R Z3986 u22 22) u86 86),Z406,Z406⟩,⟨Z1319,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1319,Z1319⟩,⟨Z2303,Z6242,Z2303,Z2303⟩,⟨(R u127 Z3166 127),Z7161,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4252 u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1471,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2532 113),(R (R Z6480 u28 28) u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),Z7343,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4684,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1659,(R Z5803 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2718 49),(R Z6695 u110 110),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3559,(R (R Z7674 u28 28) u110 110),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,Z7688,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z4716,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5816 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6700 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),(R (R Z5012 u100 100) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2007 104),Z6126,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2955 113),(R Z7041 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4000,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1324,(R Z5223 u84 84),Z1324,Z1324⟩,⟨Z2319,Z6252,Z2319,Z2319⟩,⟨Z3184,Z7173,Z3184,Z3184⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4262 u22 22) u86 86),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1482,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1482,Z1482⟩,⟨(R u113 Z2537 113),Z6495,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),Z7386,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7729 u110 110),(R u65 Z30 65)⟩,⟨(R u79 Z790 79),(R (R Z4775 u84 84) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1788,Z6031,Z1788,Z1788⟩,⟨Z2790,Z6904,Z2790,Z2790⟩⟩,⟨⟨Z247,Z3814,Z247,Z247⟩,⟨(R u88 Z1161 88),(R (R Z5074 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,(R Z6156 u110 110),Z2095,Z2095⟩,⟨Z3006,Z7071,Z3006,Z3006⟩⟩,⟨⟨Z470,Z4064,Z470,Z470⟩,⟨Z1341,(R (R Z5269 u84 84) u100 100),Z1341,Z1341⟩,⟨Z2363,Z6311,Z2363,Z2363⟩,⟨Z3210,Z7218,Z3210,Z3210⟩⟩,⟨⟨Z671,(R (R Z4298 u22 22) u86 86),Z671,Z671⟩,⟨Z1513,Z5419,Z1513,Z1513⟩,⟨(R u113 Z2573 113),Z6535,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,Z7459,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,Z7806,(R u65 Z67 65)⟩,⟨(R Z887 u22 22),Z4858,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1881,Z6063,Z1881,Z1881⟩,⟨(R u127 Z2837 127),(R Z6967 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3858,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1251,Z5114,Z1251,Z1251⟩,⟨(R u106 Z2182 106),Z6190,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3056 127),(R Z7108 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z502,(R (R Z4128 u22 22) u86 86),Z502,Z502⟩,⟨Z1389,(R (R (R Z5330 u22 22) u86 86) u100 100),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6410,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z7248,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,Z4392,Z702,Z702⟩,⟨(R Z1547 u86 86),Z5580,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2633 113),Z6568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z7589,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z961,(R Z4936 u84 84),Z961,Z961⟩,⟨Z1932,Z6100,Z1932,Z1932⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6993,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z349,Z3883,Z349,Z349⟩,⟨Z1296,Z5190,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6219 u110 110),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3128 63),(R Z7133 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4196 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1443,(R (R Z5362 u22 22) u86 86),Z1443,Z1443⟩,⟨(R u49 Z2518 49),(R Z6454 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R Z7289 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4568 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5757 u100 100) u102 102),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u52 Z2668 52),Z6624,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3503,(R (R Z7639 u28 28) u110 110),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z7695,(R u1 Z15 1)⟩,⟨(R u15 Z761 15),Z4732,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,Z5863,Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z6884,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3764,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1075,Z5052,Z1075,Z1075⟩,⟨Z2029,Z6131,Z2029,Z2029⟩,⟨Z2966,Z7045,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z426 1),(R Z4016 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1328,(R Z5230 u84 84),Z1328,Z1328⟩,⟨(R Z2342 u110 110),Z6264,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3189,Z7180,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4270 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1495,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1495,Z1495⟩,⟨Z2541,Z6510,Z2541,Z2541⟩,⟨Z3323,Z7422,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z7740,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4780 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1813 u100 100),Z6036,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6909,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z269,Z3823,Z269,Z269⟩,⟨(R u88 Z1216 88),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2107 u42 42),Z6164,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3010 106),Z7080,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4084 u100 100),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1364 u28 28),(R (R Z5280 u84 84) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2370 u42 42),Z6319,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3218,Z7226,Z3218,Z3218⟩⟩,⟨⟨Z680,(R (R Z4303 u22 22) u86 86),Z680,Z680⟩,⟨(R Z1524 u22 22),(R Z5522 u100 100),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2577 113),Z6540,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3395,Z7467,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,Z7817,(R u65 Z71 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4905 u22 22) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1893,Z6071,Z1893,Z1893⟩,⟨(R u127 Z2850 127),(R Z6972 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3863,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1260,(R Z5139 u102 102),Z1260,Z1260⟩,⟨Z2204,Z6196,Z2204,Z2204⟩,⟨Z3068,(R (R Z7114 u28 28) u110 110),Z3068,Z3068⟩⟩,⟨⟨Z506,Z4144,Z506,Z506⟩,⟨Z1421,(R (R Z5335 u22 22) u86 86),Z1421,Z1421⟩,⟨(R Z2477 u44 44),Z6420,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),Z7256,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z711,Z4424,Z711,Z711⟩,⟨(R Z1551 u86 86),(R (R Z5663 u100 100) u102 102),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2645 u116 116),(R Z6587 u110 110),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3462,(R Z7601 u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3724,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z967 u84 84),(R (R (R Z4942 u22 22) u86 86) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1942,Z6106,Z1942,Z1942⟩,⟨(R u49 Z2921 49),Z7010,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3934 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1306,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1306,Z1306⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6227,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3152 127),Z7143,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z562,(R (R Z4216 u84 84) u100 100),Z562,Z562⟩,⟨Z1447,(R (R Z5369 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6460 u28 28),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),Z7305,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4588 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5774 u100 100),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2700,(R Z6658 u110 110),Z2700,Z2700⟩,⟨Z3536,(R Z7644 u28 28),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,Z7706,(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z4751 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1736 u42 42),Z5890,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2767,Z6890,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1145,(R Z5062 u84 84),Z1145,Z1145⟩,⟨(R u104 Z2076 104),Z6138,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2988 u42 42),Z7052,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4036,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1332,(R Z5247 u84 84),Z1332,Z1332⟩,⟨Z2347,(R Z6280 u110 110),Z2347,Z2347⟩,⟨Z3195,Z7191,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R (R Z5409 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6519 u110 110),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3327,Z7436,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,Z7768,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u52 Z1821 52),Z6050,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u63 Z2808 63),Z6916,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3832,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5085 u22 22) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2135,Z6170,Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z7097,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z491,Z4098,Z491,Z491⟩,⟨Z1371,(R Z5304 u84 84),Z1371,Z1371⟩,⟨Z2401,Z6343,Z2401,Z2401⟩,⟨(R Z3226 u110 110),(R (R Z7234 u28 28) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z686,(R (R Z4310 u22 22) u86 86),Z686,Z686⟩,⟨Z1530,(R Z5548 u100 100),Z1530,Z1530⟩,⟨(R u52 (R u49 Z2596 49) 52),(R Z6554 u110 110),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3417,(R Z7576 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3688,(R Z7851 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,Z4920,Z917,Z917⟩,⟨(R Z1918 u102 102),(R Z6085 u110 110),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u52 Z2860 52),(R Z6980 u28 28),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1283,(R Z5153 u100 100),Z1283,Z1283⟩,⟨(R Z2212 u44 44),Z6202,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3094 u28 28) u44 44),Z7119,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z524 15),Z4168,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1427,(R (R Z5339 u22 22) u86 86),Z1427,Z1427⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6442,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3255 127),Z7266,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4460,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5708 u100 100) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 Z2656 52),Z6599,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3467,Z7611,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3739,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z4950 u22 22) u86 86),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1977,Z6112,Z1977,Z1977⟩,⟨(R u49 Z2930 49),(R Z7023 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3980,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1316,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1316,Z1316⟩,⟨Z2295,Z6232,Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z7150,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4240 u84 84),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1465,(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2529 113),(R Z6470 u28 28),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),Z7331,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4632,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u88 Z1649 88),(R Z5785 u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2712 49),Z6668,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3543,(R (R Z7656 u28 28) u110 110),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7719 u110 110),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4767,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1770,Z5922,Z1770,Z1770⟩,⟨(R Z2777 u22 22),(R Z6897 u110 110),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z5069 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6148,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2995,(R Z7064 u110 110),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z450 65),Z4052,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1337,(R Z5265 u84 84),Z1337,Z1337⟩,⟨Z2356,Z6292,Z2356,Z2356⟩,⟨Z3200,Z7200,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4290 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1506,(R (R Z5414 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u49 Z2549 49),Z6528,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,Z7444,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7792 u110 110),(R u1 Z43 1)⟩,⟨Z864,(R (R Z4798 u22 22) u86 86),Z864,Z864⟩,⟨Z1871,Z6058,Z1871,Z1871⟩,⟨(R u63 Z2820 63),Z6938,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3847,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5105 u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2170 106),Z6182,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3045 127),(R Z7103 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,⟨Z1381,(R Z5312 u84 84),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6348,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z7240,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,Z4324,Z691,Z691⟩,⟨Z1538,(R Z5556 u102 102),Z1538,Z1538⟩,⟨(R u49 Z2608 49),Z6563,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3434,(R Z7584 u110 110),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3703,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z939,(R (R Z4928 u84 84) u102 102),Z939,Z939⟩,⟨Z1923,Z6095,Z1923,Z1923⟩,⟨(R u88 Z2889 88),(R Z6988 u110 110),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1288,(R Z5164 u102 102),Z1288,Z1288⟩,⟨(R u108 Z2224 108),Z6211,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3119 u116 116),Z7126,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z543 79),Z4184,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1436,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1436,Z1436⟩,⟨(R u49 Z2514 49),Z6447,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),(R Z7279 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4496,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5724 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 Z2664 52),Z6608,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3493,(R Z7628 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),Z3746,(R u4 Z164 4),(R u4 Z164 4)⟩,⟨(R Z1045 u22 22),Z5001,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2001 u40 40),(R Z6121 u28 28),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2946 113),(R Z7033 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3988 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1320,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1320,Z1320⟩,⟨Z2304,Z6244,Z2304,Z2304⟩,⟨Z3175,Z7162,Z3175,Z3175⟩⟩,⟨⟨Z603,(R (R Z4254 u22 22) u86 86),Z603,Z603⟩,⟨Z1478,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1478,Z1478⟩,⟨(R u113 Z2533 113),(R Z6486 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z7349 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4692,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5806 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6696 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,(R Z7676 u28 28),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,Z7689,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z4720,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5824,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z6710,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3761,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),(R Z5015 u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2009 104),Z6127,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2956 113),Z7042,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4002,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1325,(R Z5224 u84 84),Z1325,Z1325⟩,⟨Z2338,Z6254,Z2338,Z2338⟩,⟨Z3185,Z7175,Z3185,Z3185⟩⟩,⟨⟨Z618,(R (R Z4264 u22 22) u86 86),Z618,Z618⟩,⟨Z1491,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6496,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R Z7393 u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z7732,(R u65 Z31 65)⟩,⟨(R u79 Z792 79),(R Z4776 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1789,Z6032,Z1789,Z1789⟩,⟨(R Z2800 u102 102),(R Z6905 u28 28),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z256,Z3816,Z256,Z256⟩,⟨(R u88 Z1162 88),(R (R Z5076 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,Z6161,Z2096,Z2096⟩,⟨(R u106 Z3007 106),Z7072,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z471,Z4068,Z471,Z471⟩,⟨Z1355,(R (R Z5272 u84 84) u100 100),Z1355,Z1355⟩,⟨Z2364,Z6312,Z2364,Z2364⟩,⟨Z3212,Z7219,Z3212,Z3212⟩⟩,⟨⟨Z677,(R (R Z4300 u22 22) u86 86),Z677,Z677⟩,⟨Z1516,Z5463,Z1516,Z1516⟩,⟨(R u113 Z2574 113),Z6536,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3380,Z7462,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,Z7807,(R u65 Z68 65)⟩,⟨Z888,(R Z4875 u102 102),Z888,Z888⟩,⟨Z1885,Z6064,Z1885,Z1885⟩,⟨(R u127 Z2840 127),Z6969,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1254,(R Z5128 u100 100),Z1254,Z1254⟩,⟨(R (R u106 Z2187 106) u110 110),Z6192,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3057 127),(R Z7109 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4132,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1390,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1390,Z1390⟩,⟨Z2454,Z6412,Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z7249,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z703,Z4404,Z703,Z703⟩,⟨(R Z1548 u86 86),(R Z5589 u102 102),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2634 113),Z6572,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R Z7593 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z964 u84 84),(R (R Z4938 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1933,Z6102,Z1933,Z1933⟩,⟨Z2912,(R Z6997 u110 110),Z2912,Z2912⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨Z1297,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6220 u110 110),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3138 63),Z7135,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4200 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1444 u84 84),(R (R (R Z5363 u22 22) u86 86) u100 100),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2520 49),(R Z6455 u28 28),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3268 63),Z7292,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4572 u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5758 u100 100) u102 102),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u52 Z2669 52),Z6626,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3506,(R Z7641 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7696,(R u1 Z18 1)⟩,⟨(R u15 Z762 15),(R Z4734 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1733 u42 42),Z5882,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2745 113),Z6886,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3765,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨(R u104 Z2064 104),Z6132,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2976,Z7047,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),Z4020,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R Z5231 u84 84),Z1329,Z1329⟩,⟨(R Z2343 u110 110),Z6270,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3190,(R Z7184 u110 110),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4272 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1496,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1496,Z1496⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6512,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3324,(R Z7426 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3639,(R Z7744 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4785 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1814 u100 100),Z6038,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6911,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z270 u22 22),Z3826,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u88 Z1217 88),(R (R Z5080 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2108 u42 42),Z6166,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3013,Z7081,Z3013,Z3013⟩⟩,⟨⟨(R Z484 u42 42),(R Z4086 u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1366 u28 28),(R (R Z5281 u84 84) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2371 u42 42),Z6328,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3221,(R Z7227 u28 28),Z3221,Z3221⟩⟩,⟨⟨Z683,(R (R Z4304 u22 22) u86 86),Z683,Z683⟩,⟨(R Z1526 u22 22),(R Z5533 u102 102),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2593 u116 116),Z6546,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3399,(R Z7475 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3683,(R Z7838 u110 110),(R Z87 u68 68)⟩,⟨(R (R Z913 u84 84) u86 86),Z4909,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1894,Z6072,Z1894,Z1894⟩,⟨(R u127 Z2852 127),(R Z6974 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3864,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1262,Z5144,Z1262,Z1262⟩,⟨Z2205,Z6198,Z2205,Z2205⟩,⟨Z3071,(R Z7116 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z512,(R Z4152 u100 100),Z512,Z512⟩,⟨Z1423,(R (R Z5336 u22 22) u86 86),Z1423,Z1423⟩,⟨(R Z2478 u40 40),Z6426,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),(R Z7261 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z714,(R Z4432 u100 100),Z714,Z714⟩,⟨(R Z1552 u86 86),(R Z5671 u100 100),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u52 Z2652 52),(R Z6588 u110 110),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3463,Z7604,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3733,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z969,(R (R (R Z4943 u22 22) u86 86) u102 102),Z969,Z969⟩,⟨Z1943,Z6107,Z1943,Z1943⟩,⟨(R u49 Z2926 49),(R Z7012 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3974,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1307,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6228,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3153 127),Z7144,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z565,(R (R Z4220 u84 84) u102 102),Z565,Z565⟩,⟨Z1452,(R (R Z5370 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z6462 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R Z7320 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4604 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1643 88),(R Z5779 u100 100),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2701 49),(R Z6659 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3539,(R (R Z7648 u28 28) u110 110),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3604,(R Z7708 u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R (R Z4752 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1737 u42 42),Z5914,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2774,Z6891,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,(R (R Z5063 u84 84) u100 100),Z1148,Z1148⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6139,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z2989 u42 42),Z7055,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z4040,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1334,(R Z5257 u84 84),Z1334,Z1334⟩,⟨Z2350,Z6286,Z2350,Z2350⟩,⟨Z3196,Z7194,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1501,(R (R Z5411 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u49 Z2546 49),(R Z6520 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R Z7440 u110 110),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R Z7772 u110 110),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4795 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u4 Z1822 4),Z6052,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u63 Z2811 63),(R Z6920 u28 28),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z275,Z3842,Z275,Z275⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5087 u22 22) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6172,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3025 63),Z7098,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4100,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1375,(R Z5309 u84 84),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6344,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3227 u110 110),(R Z7236 u28 28),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z688,(R (R Z4312 u22 22) u86 86),Z688,Z688⟩,⟨Z1532,(R Z5550 u100 100),Z1532,Z1532⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6555 u110 110),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3418,(R Z7577 u28 28),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3697,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z922,(R (R (R Z4921 u22 22) u84 84) u86 86),Z922,Z922⟩,⟨(R Z1919 u102 102),(R Z6086 u110 110),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u52 Z2870 52),(R Z6981 u28 28),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1285,(R Z5154 u100 100),Z1285,Z1285⟩,⟨(R Z2214 u44 44),Z6203,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3107 108),Z7120,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z525 15),Z4172,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1430,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1430,Z1430⟩,⟨(R u49 Z2509 49),Z6444,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z7268 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4468,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5713 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 Z2657 52),Z6600,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3488,(R Z7619 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3741,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z4951 u22 22) u86 86),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1989,Z6118,Z1989,Z1989⟩,⟨(R u49 Z2932 49),Z7025,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z3982 u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1317,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1317,Z1317⟩,⟨Z2300,Z6234,Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z7151,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z594,(R Z4244 u84 84),Z594,Z594⟩,⟨Z1466,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1466,Z1466⟩,⟨(R u113 Z2530 113),(R Z6472 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R Z7333 u28 28),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4676,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1650 88),(R Z5791 u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2713 49),Z6670,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3553,(R (R Z7663 u28 28) u110 110),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7721,(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1783,Z5930,Z1783,Z1783⟩,⟨(R Z2778 u22 22),Z6899,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),(R Z5070 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6153 u110 110),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u106 Z2997 106),Z7066,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4056 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1338,(R Z5266 u84 84),Z1338,Z1338⟩,⟨Z2357,(R Z6302 u28 28),Z2357,Z2357⟩,⟨Z3201,(R Z7215 u28 28),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4292 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,(R (R Z5415 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u49 Z2550 49),Z6530,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,Z7445,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7793 u110 110),(R u1 Z44 1)⟩,⟨Z879,Z4838,Z879,Z879⟩,⟨Z1873,Z6059,Z1873,Z1873⟩,⟨(R u63 Z2826 63),Z6960,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3848,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5106 u102 102),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6184,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3049 127),Z7105,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4120,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1382,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6402 u28 28),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7244 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,Z4352,Z693,Z693⟩,⟨Z1539,(R Z5558 u102 102),Z1539,Z1539⟩,⟨(R u49 Z2609 49),Z6564,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3437,Z7586,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3704,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z940,(R Z4932 u84 84),Z940,Z940⟩,⟨Z1929,Z6096,Z1929,Z1929⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6990,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1293,Z5166,Z1293,Z1293⟩,⟨(R u108 Z2225 108),Z6212,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3124,Z7127,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z544 79),Z4188,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1439,(R (R Z5355 u22 22) u86 86),Z1439,Z1439⟩,⟨(R u49 Z2515 49),Z6448,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z7281,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4508,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5750,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 Z2665 52),(R Z6615 u110 110),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3495,(R Z7629 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3756,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R Z1046 u22 22),(R Z5002 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2002 u40 40),(R Z6122 u28 28),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2947 113),Z7036,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3992,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1321,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1321,Z1321⟩,⟨Z2312,(R Z6246 u28 28),Z2312,Z2312⟩,⟨Z3177,(R Z7168 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4256 u22 22) u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1479,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1479,Z1479⟩,⟨(R u113 Z2534 113),(R Z6487 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),Z7352,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4696,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5807 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6697 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3561,(R (R Z7683 u28 28) u110 110),Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28709 ok28709)
