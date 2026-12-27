import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s20695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116553870311448) (lf 57349) (lf 57349)) (node (lf 11544100996) (lf 1117015860944044108) (lf 11544100996) (lf 11544100996)) (node (lf 62127843418129) (lf 936830093601931284) (lf 62127843418129) (lf 62127843418129)) (lf 1056865)) (node (node (lf 9597722763) (lf 1134992876326453276) (lf 9597722763) (lf 9597722763)) (node (lf 102816619585683) (lf 122607492825138) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439131) (lf 891813885987291192) (lf 121510733439131) (lf 121510733439131)) (lf 3375425)) (node (node (lf 936836693155233928) (lf 1116985074618597416) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 846779546229620890) (lf 666607519426314248) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 942183) (lf 14093533252) (lf 942183) (lf 942183)) (lf 3252619)) (node (node (lf 1286173) (lf 123151745384500) (lf 1286173) (lf 1286173)) (node (lf 12101532530700077023300) (lf 801717706734059532) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 66528306077753) (lf 1008885487811264528))) (node (node (node (lf 872488965) (lf 756690502795198492) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 9298276022413756923988) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 7453331373773036159014) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 81000834017453136398098442) (lf 6862963506918730334248) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11363716799950966136882) (lf 122609103093828) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398229021) (lf 936849884542795832) (lf 51133398229021) (lf 51133398229021)) (lf 3424585)) (node (node (lf 1220629) (lf 9150404810258172526636) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 828737106011947016) (lf 4094009373) (lf 4094009373)) (node (lf 13282196226605859799080) (lf 13556842570) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 94565516541987)) (node (node (lf 121506840682637) (lf 1135043453861691444) (lf 121506840682637) (lf 121506840682637)) (node (lf 119860593516682) (lf 909804095509397516) (lf 119860593516682) (lf 119860593516682)) (lf 8255135803) (lf 85769423388696))) (node (node (node (lf 4765048839) (lf 7600833263271384809500) (lf 4765048839) (lf 4765048839)) (node (lf 7315234859) (lf 1004406080392364044) (lf 7315234859) (lf 7315234859)) (node (lf 51132995624981) (lf 828755797172748330) (lf 51132995624981) (lf 51132995624981)) (lf 3391773)) (node (node (lf 1171471) (lf 9150404808059149271080) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 13959422032) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 12617023548) (lf 121510733455517) (lf 121510733455517)) (lf 3359067)) (node (node (lf 116558702747780) (lf 7822347323339725979692) (lf 116558702747780) (lf 116558702747780)) (node (lf 581699) (lf 7453376393276635529224) (lf 581699) (lf 581699)) (node (lf 7584211051) (lf 120954064568412) (lf 7584211051) (lf 7584211051)) (lf 6346382602065745772560)) (node (node (lf 10551960966120767406094) (lf 1008916274136842312) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 51132458639373) (lf 9396191244) (lf 51132458639373) (lf 51132458639373)) (lf 1153060609606779068) (lf 837764092583575576))) (node (node (node (lf 79791760605869319544422404) (lf 837755297698627612) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11409866894) (lf 1004423673115541524) (lf 11409866894) (lf 11409866894)) (node (lf 12617996332616565440534) (lf 103366038880306) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3309867)) (node (node (lf 1140957193) (lf 1116985074618302504) (lf 1140957193) (lf 1140957193)) (node (lf 12416630952) (lf 122610311331932) (lf 12416630952) (lf 12416630952)) (node (lf 778319) (lf 12617416764) (lf 778319) (lf 778319)) (lf 3309923)) (node (node (lf 10330428900450345598984) (lf 100063074762804) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 117661570236615) (lf 74774576168968) (lf 117661570236615) (lf 117661570236615)) (lf 66528305913909) (lf 7379472327789397770256)) (node (node (lf 6509830173) (lf 981897974504865868) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092566125265038) (lf 103364025614356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056431) (lf 119852807651352)))) (node (node (node (node (lf 548869) (lf 136347495530520) (lf 548869) (lf 548869)) (node (lf 12282306727) (lf 1135043453861691468) (lf 12282306727) (lf 12282306727)) (node (lf 62128917192721) (lf 9932963860) (lf 62128917192721) (lf 62128917192721)) (lf 3162371)) (node (node (lf 11476787339) (lf 954848890426392604) (lf 11476787339) (lf 11476787339)) (node (lf 12483715218) (lf 122607895412792) (lf 12483715218) (lf 12483715218)) (node (lf 9224371956933029675210) (lf 990893079265837112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3506497)) (node (node (lf 5570256915) (lf 837764092583641132) (lf 5570256915) (lf 5570256915)) (node (lf 1126002723126591642) (lf 747672312719130632) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13060808272824844697634) (lf 852036) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 3506553)) (node (node (lf 85837127537679366701088780) (lf 1117005965339246644) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13960290440) (lf 7674674273965792755724) (lf 13960290440) (lf 13960290440)) (lf 13872528070710125199416) (lf 927820695592353808))) (node (node (node (lf 4630618117) (lf 756690504405811228) (lf 4630618117) (lf 4630618117)) (node (lf 12416524425) (lf 9298167939321234718810) (lf 12416524425) (lf 12416524425)) (node (lf 102158438020455122562727954) (lf 846767996659007526) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3244301)) (node (node (lf 95117487743115) (lf 774711502401011752) (lf 95117487743115) (lf 95117487743115)) (node (lf 11437512781245968597014) (lf 14966161476) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332555767837) (lf 120958627840056) (lf 53332555767837) (lf 53332555767837)) (lf 3490127)) (node (node (lf 46732801155093) (lf 9297996777246626889772) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570810909) (lf 103363220307976) (lf 68723570810909) (lf 68723570810909)) (node (lf 68726792478797) (lf 111058459918410) (lf 68726792478797) (lf 68726792478797)) (lf 7516815395)) (node (node (lf 121508719730837) (lf 9150539923744552026166) (lf 121508719730837) (lf 121508719730837)) (node (lf 51132458688581) (lf 76973062258700) (lf 51132458688581) (lf 51132458688581)) (lf 2072701) (lf 92362466721816))) (node (node (node (lf 13355786375) (lf 774704905331245084) (lf 13355786375) (lf 13355786375)) (node (lf 7315365933) (lf 76973062479884) (lf 7315365933) (lf 7315365933)) (node (lf 64327672045637) (lf 846770195413827626) (lf 64327672045637) (lf 64327672045637)) (lf 3359007)) (node (node (lf 9731956875) (lf 837761897184313384) (lf 9731956875) (lf 9731956875)) (node (lf 3825655849) (lf 115455969452114) (lf 3825655849) (lf 3825655849)) (node (lf 139103322218653) (lf 103361878196284) (lf 139103322218653) (lf 139103322218653)) (lf 3539291)) (node (node (lf 5838659603) (lf 954857686519414828) (lf 5838659603) (lf 5838659603)) (node (lf 42336097181701) (lf 111059801817096) (lf 42336097181701) (lf 42336097181701)) (lf 62129722695761) (lf 6346436645261274316816)) (node (node (lf 1826977) (lf 8265069196502723313736) (lf 1826977) (lf 1826977)) (node (lf 44535523139655) (lf 76973599457292) (lf 44535523139655) (lf 44535523139655)) (lf 1056891) (lf 963864884028997656))) (node (node (node (lf 110512261177481) (lf 900805692481929244) (lf 110512261177481) (lf 110512261177481)) (node (lf 368681) (lf 122606687125542) (lf 368681) (lf 368681)) (node (lf 118211661586583) (lf 909824988512075826) (lf 118211661586583) (lf 118211661586583)) (lf 3391797)) (node (node (lf 82209907356971112272592904) (lf 8265096200508301541416) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16644513960) (lf 6936606350433440595976) (lf 16644513960) (lf 16644513960)) (node (lf 1827023) (lf 103361878523964) (lf 1827023) (lf 1827023)) (lf 3228009)) (node (node (lf 6107144219) (lf 954865381221548084) (lf 6107144219) (lf 6107144219)) (node (lf 117661570228358) (lf 7453151215494289850380) (lf 117661570228358) (lf 117661570228358)) (lf 13724936101522781667380) (lf 8043555114444149587984)) (node (node (lf 270353) (lf 963886874261880908) (lf 270353) (lf 270353)) (node (lf 53331750412365) (lf 891794094777991188) (lf 53331750412365) (lf 53331750412365)) (lf 1958111) (lf 138546787024920)))) (node (node (node (node (lf 1106053) (lf 1008922871206674456) (lf 1106053) (lf 1106053)) (node (lf 100066833784966) (lf 1008919573745631310) (lf 100066833784966) (lf 100066833784966)) (node (lf 114912858284177) (lf 990873289667346452) (lf 114912858284177) (lf 114912858284177)) (lf 3285391)) (node (node (lf 13624500363) (lf 8265123215508996046876) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834773) (lf 1004413780195098684) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810525) (lf 891813888269008952) (lf 1810525) (lf 1810525)) (lf 3195205)) (node (node (lf 12013707411) (lf 1008900880973856812) (lf 12013707411) (lf 12013707411)) (node (lf 4094124061) (lf 6936777487219280986120) (lf 4094124061) (lf 4094124061)) (node (lf 66528037642313) (lf 120954064437316) (lf 66528037642313) (lf 66528037642313)) (lf 3391869)) (node (node (lf 86322065875085) (lf 1135023662652096564) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385855918146) (lf 828739304498331660) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16712122552) (lf 1134986279256981520))) (node (node (node (lf 1122437) (lf 8264898035527627112476) (lf 1122437) (lf 1122437)) (node (lf 90068884532266470469812234) (lf 1004400582565707784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119861130461395) (lf 936839989206581286) (lf 119861130461395) (lf 119861130461395)) (lf 3277077)) (node (node (lf 95118293082253) (lf 837761893560385576) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802102669479) (lf 14966898758) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556749) (lf 990893080071340088) (lf 68725718556749) (lf 68725718556749)) (lf 3195219)) (node (node (lf 83418980840616371454885892) (lf 900814490990870572) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139100905906333) (lf 891787497708224520) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129722466349) (lf 114356994801744) (lf 62129722466349) (lf 62129722466349)) (lf 702640708586242064)) (node (node (lf 8117414157133615939732) (lf 7822320309438543102010) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 51132458688525) (lf 8117477196528920117260) (lf 51132458688525) (lf 51132458688525)) (lf 68726792364093) (lf 954855485616750616))) (node (node (node (lf 13355901063) (lf 900805692213329948) (lf 13355901063) (lf 13355901063)) (node (lf 11611234445) (lf 1004400583371014164) (lf 11611234445) (lf 11611234445)) (node (lf 12544308438262509764628) (lf 93465736970282) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3162407)) (node (node (lf 1171595) (lf 7600959370658021179432) (lf 1171595) (lf 1171595)) (node (lf 3825639465) (lf 14967079004) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811344028) (lf 909830485801779260) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3440993)) (node (node (lf 12282159239) (lf 963864885774172204) (lf 12282159239) (lf 12282159239)) (node (lf 11953868501719538221060) (lf 8117504215927661133832) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8657969257) (lf 7822176171160722800656)) (node (node (lf 1237135) (lf 8265105225299742343240) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929432590) (lf 6936777493816350752788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1007727) (lf 1116987273641295896))) (node (node (node (lf 900812293645844612) (lf 8265042150715703230492) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 335889) (lf 1004406082405629994) (lf 335889) (lf 335889)) (node (lf 1108007568553853078) (lf 7453331383668640809016) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3424567)) (node (node (lf 88520417976457) (lf 963862686750916648) (lf 88520417976457) (lf 88520417976457)) (node (lf 11584825526706189451290) (lf 6936642379230459625480) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12987084341976450596896) (lf 936859778536783940) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3244397)) (node (node (lf 12550643867) (lf 1135009369000722484) (lf 12550643867) (lf 12550643867)) (node (lf 40136939708425) (lf 6936723446222775697420) (lf 40136939708425) (lf 40136939708425)) (lf 7986667575) (lf 9297933711458680799248)) (node (node (lf 15100813469) (lf 1135023662652096588) (lf 15100813469) (lf 15100813469)) (node (lf 62127843434569) (lf 9932668948) (lf 62127843434569) (lf 62127843434569)) (lf 8658067569) (lf 1116992771199516696)))) (node (node (node (node (lf 1204359) (lf 1117015860944044056) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 1008922872280514644) (lf 57727112241161) (lf 57727112241161)) (node (lf 1008921229322158224) (lf 6936804525309719674918) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3350935)) (node (node (lf 42334217805837) (lf 9298167905236374257692) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524332597) (lf 103361341546556) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555816989) (lf 909828286778523704) (lf 53332555816989) (lf 53332555816989)) (lf 3342661)) (node (node (lf 12013756563) (lf 819749695282135084) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 7305739390291907379208) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044872) (lf 936857581124190278) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3383707)) (node (node (lf 88521223348365) (lf 123152819290164) (lf 88521223348365) (lf 88521223348365)) (node (lf 14631420107) (lf 7453331359479384997900) (lf 14631420107) (lf 14631420107)) (lf 8389615707) (lf 900805692213133336))) (node (node (node (lf 1105927) (lf 774704901304713244) (lf 1105927) (lf 1105927)) (node (lf 102266125508746) (lf 74774039224328) (lf 102266125508746) (lf 102266125508746)) (node (lf 119861130453138) (lf 801734199408476202) (lf 119861130453138) (lf 119861130453138)) (lf 3408153)) (node (node (lf 774698310208405636) (lf 92366493351976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107986675685277862) (lf 14966931530) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709890978005) (lf 101162855235640) (lf 123709890978005) (lf 123709890978005)) (lf 3359063)) (node (node (lf 954848892909928580) (lf 1008900880974053420) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138551150084252) (lf 9127362568) (lf 138551150084252) (lf 138551150084252)) (node (lf 13429734148749316948012) (lf 14764834908) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 954842291477086224)) (node (node (lf 270359) (lf 1135009369001164858) (lf 270359) (lf 270359)) (node (lf 44535388872717) (lf 936825695555420172) (lf 44535388872717) (lf 44535388872717)) (lf 139105067049149) (lf 1116985074618007576))) (node (node (node (lf 40133852274697) (lf 85769423585308) (lf 40133852274697) (lf 40133852274697)) (node (lf 11476983951) (lf 945837291984273428) (lf 11476983951) (lf 11476983951)) (node (lf 120960574963860) (lf 101167015591986) (lf 120960574963860) (lf 120960574963860)) (lf 3326247)) (node (node (lf 1187857) (lf 927833887450169384) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 1826924) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 936852083834486844) (lf 1826911) (lf 1826911)) (lf 3539297)) (node (node (lf 31337759285257) (lf 1135001672419770412) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821735768226848834) (lf 9127657480) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7852679219) (lf 9150341744470226436112)) (node (node (lf 1318945) (lf 1008916275210747976) (lf 1318945) (lf 1318945)) (node (lf 131405666967751) (lf 101165002326036) (lf 131405666967751) (lf 131405666967751)) (lf 2105591) (lf 109955995041816))) (node (node (node (lf 2885787659) (lf 954848888547278876) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 1004406082942500914) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 8117414170323392626744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440955)) (node (node (lf 720655664502898824) (lf 9298140890235679752232) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001394393267) (lf 7748299118475156291592) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564941984) (lf 111058459639876) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3457393)) (node (node (lf 12550627467) (lf 1117002666804314164) (lf 12550627467) (lf 12550627467)) (node (lf 57729796874309) (lf 6789167508031340363788) (lf 57729796874309) (lf 57729796874309)) (lf 136356019486902) (lf 819734304535265296)) (node (node (lf 417827) (lf 1008926169741606988) (lf 417827) (lf 417827)) (node (lf 53331750395977) (lf 81371645640724) (lf 53331750395977) (lf 53331750395977)) (lf 8658034785) (lf 954873077803057176))))) (node (node (node (node (node (lf 90117) (lf 119852807847960) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 1135030259721961548) (lf 1368103) (lf 1368103)) (node (lf 62128917192777) (lf 115458653700116) (lf 62128917192777) (lf 62128917192777)) (lf 17249050873)) (node (node (lf 10403029131) (lf 927827292662120476) (lf 10403029131) (lf 10403029131)) (node (lf 102266796662930) (lf 12348809272) (lf 102266796662930) (lf 102266796662930)) (node (lf 138003542139083) (lf 909828284765208632) (lf 138003542139083) (lf 138003542139083)) (lf 3408193)) (node (node (lf 1204243) (lf 1134999473396514856) (lf 1204243) (lf 1204243)) (node (lf 1126003273486450858) (lf 6936723444023752441864) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 942187) (lf 990907372917112900) (lf 942187) (lf 942187)) (lf 3375481)) (node (node (lf 33537050976269) (lf 7516815412) (lf 33537050976269) (lf 33537050976269)) (node (lf 114912455614601) (lf 6936804511016068513804) (lf 114912455614601) (lf 114912455614601)) (lf 13872528070710259515448) (lf 79172354015248))) (node (node (node (lf 1409359877) (lf 6715371533333206204444) (lf 1409359877) (lf 1409359877)) (node (lf 12416524455) (lf 8265123247394833252438) (lf 12416524455) (lf 12416524455)) (node (lf 50033618231379) (lf 7674692302657953431590) (lf 50033618231379) (lf 50033618231379)) (lf 3293449)) (node (node (lf 81000834017453136196747268) (lf 7379472340983537303592) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11363716799950966136852) (lf 122609640030276) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 68725718605853) (lf 936849884811231288) (lf 68725718605853) (lf 68725718605853)) (lf 3162443)) (node (node (lf 15944596496389) (lf 837764093791649836) (lf 15944596496389) (lf 15944596496389)) (node (lf 8389107757) (lf 846751501300236296) (lf 8389107757) (lf 8389107757)) (node (lf 7315742795) (lf 13556875338) (lf 7315742795) (lf 7315742795)) (lf 94565516730412)) (node (node (lf 121508719763613) (lf 900819988549009462) (lf 121508719763613) (lf 121508719763613)) (node (lf 44535388921925) (lf 936825693676273676) (lf 44535388921925) (lf 44535388921925)) (lf 16980599003) (lf 1116978477548142616))) (node (node (node (lf 9597689991) (lf 7822194192156302082076) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723179) (lf 9396019212) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 846770192997908522) (lf 64327135158341) (lf 64327135158341)) (lf 3440925)) (node (node (lf 5301739535) (lf 837761894768394280) (lf 5301739535) (lf 5301739535)) (node (lf 3825655861) (lf 14966980688) (lf 3825655861) (lf 3825655861)) (node (lf 139103053766813) (lf 990895278289092668) (lf 139103053766813) (lf 139103053766813)) (lf 3391835)) (node (node (lf 1237015) (lf 927836088755142700) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 7674737322161552801800) (lf 614467) (lf 614467)) (lf 7584211047) (lf 702640710196887568)) (node (node (lf 1319067) (lf 109958679593032) (lf 1319067) (lf 1319067)) (node (lf 59928551661581) (lf 990868891083964428) (lf 59928551661581) (lf 59928551661581)) (lf 1153060609606779068) (lf 900814488306286616))) (node (node (node (lf 92918464454791) (lf 8264979100320919928860) (lf 92918464454791) (lf 92918464454791)) (node (lf 15973302438) (lf 81371108990996) (lf 15973302438) (lf 15973302438)) (node (lf 12618104422856248672278) (lf 846774593728774194) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211569)) (node (node (lf 44531361882121) (lf 1134999473396219944) (lf 44531361882121) (lf 44531361882121)) (node (lf 16644513974) (lf 122610311397468) (lf 16644513974) (lf 16644513974)) (node (lf 1843423) (lf 990895279363031100) (lf 1843423) (lf 1843423)) (lf 3342691)) (node (node (lf 10330428900450345582600) (lf 1116992771199516724) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 963883583378350214) (lf 74774576201736) (lf 963883583378350214) (lf 963883583378350214)) (lf 68727329169461) (lf 774698305845559312)) (node (node (lf 2214797329) (lf 1008919572671742028) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 846758100785922068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056415) (lf 123151745187864)))) (node (node (node (node (lf 90119) (lf 138546787221528) (lf 90119) (lf 90119)) (node (lf 11342766215) (lf 8265096221399022469198) (lf 11342766215) (lf 11342766215)) (node (lf 101553901350691461298487368) (lf 9932996628) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 3187075)) (node (node (lf 13624270987) (lf 9150539909450900865052) (lf 13624270987) (lf 13624270987)) (node (lf 102266796662930) (lf 122607895478328) (lf 102266796662930) (lf 102266796662930)) (node (lf 9224371956933029675162) (lf 101162049634360) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522881)) (node (node (lf 5570453523) (lf 900814488306352172) (lf 5570453523) (lf 5570453523)) (node (lf 1548349) (lf 6936741458422261956616) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 884804) (lf 7047274567) (lf 7047274567)) (lf 3539321)) (node (node (lf 85837127663781805736280084) (lf 1008922871206674484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663051) (lf 101164465455116) (lf 1663051) (lf 1663051)) (lf 17181909238) (lf 954842293356625936))) (node (node (node (lf 4630683653) (lf 7822176177757792567324) (lf 4630683653) (lf 4630683653)) (node (lf 101166412513416) (lf 1135026961187209306) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410953392339) (lf 91266713419814) (lf 120410953392339) (lf 120410953392339)) (lf 3293453)) (node (node (lf 95118293049483) (lf 9150359772062875484200) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107957927) (lf 14966227012) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057741) (lf 12348883000) (lf 68725987057741) (lf 68725987057741)) (lf 3178833)) (node (node (lf 46732801187861) (lf 900814488574951468) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399599773) (lf 846751503716155400) (lf 103916399599773) (lf 103916399599773)) (node (lf 68726792478765) (lf 13959495760) (lf 68726792478765) (lf 68726792478765)) (lf 7516815427)) (node (node (lf 121508719730829) (lf 1008906379606097974) (lf 121508719730829) (lf 121508719730829)) (node (lf 59928551710789) (lf 76973599129612) (lf 59928551710789) (lf 59928551710789)) (lf 68727329366109) (lf 819747494782369816))) (node (node (node (lf 11208351879) (lf 9150359765465805717532) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 122604942622732) (lf 7315234829) (lf 7315234829)) (node (lf 51132995510293) (lf 846770195682263082) (lf 51132995510293) (lf 51132995510293)) (lf 3440927)) (node (node (lf 9731956871) (lf 9150422822457658785832) (lf 9731956871) (lf 9731956871)) (node (lf 3825655833) (lf 122609640243282) (lf 3825655833) (lf 3825655833)) (node (lf 139103053717661) (lf 891816087560699964) (lf 139103053717661) (lf 139103053717661)) (lf 3318163)) (node (node (lf 5838921751) (lf 9150539918246993887276) (lf 5838921751) (lf 5838921751)) (node (lf 11953868503918762827842) (lf 909801898499457032) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 7584194665) (lf 756683905725431824)) (node (node (lf 1269911) (lf 927851481917931592) (lf 1269911) (lf 1269911)) (node (lf 44535523106831) (lf 747678909252026388) (lf 44535523106831) (lf 44535523106831)) (lf 1056887) (lf 981879282806915096))) (node (node (node (lf 756683911430455428) (lf 7600959364060951412764) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 368657) (lf 1004413778718703654) (lf 368657) (lf 368657)) (node (lf 1108007568553951430) (lf 936846586276347954) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3424565)) (node (node (lf 79724190736521) (lf 954855487496159272) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 630578721601978376) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 936857579513495620) (lf 1843297) (lf 1843297)) (lf 3309929)) (node (node (lf 6107389979) (lf 1008908577555300404) (lf 6107389979) (lf 6107389979)) (node (lf 1646665) (lf 81373255860236) (lf 1646665) (lf 1646665)) (lf 2023543) (lf 8264916043329066860560)) (node (node (lf 6509830161) (lf 981901273039798348) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434573) (lf 909808493555908628) (lf 62127843434573) (lf 62127843434573)) (lf 1153058960071049438) (lf 900819985864507416)))) (node (node (node (node (lf 1138821) (lf 116555749425176) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 1117005965339525198) (lf 1384489) (lf 1384489)) (node (lf 123709085573265) (lf 6936741474914936373286) (lf 123709085573265) (lf 123709085573265)) (lf 3293443)) (node (node (lf 7453250302387237781643) (lf 981870488190664732) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 1004418178241675324) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555817045) (lf 891813888537444408) (lf 53332555817045) (lf 53332555817045)) (lf 3227973)) (node (node (lf 14161191059) (lf 94565516607532) (lf 14161191059) (lf 14161191059)) (node (lf 8389107771) (lf 801715507710803976) (lf 8389107771) (lf 8389107771)) (node (lf 66528037642281) (lf 7248609348) (lf 66528037642281) (lf 66528037642281)) (lf 3416479)) (node (node (lf 103914386186381) (lf 117655261069364) (lf 103914386186381) (lf 103914386186381)) (node (lf 99739700883462732043010058) (lf 828739305035202572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140754200477880) (lf 756690501989793816))) (node (node (node (lf 10000375941) (lf 756690506821730332) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 1004406080123928584) (lf 12550774955) (lf 12550774955)) (node (lf 981902380739747986) (lf 11140923430) (lf 981902380739747986) (lf 981902380739747986)) (lf 3293461)) (node (node (lf 95118293049477) (lf 900812289283096616) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669463) (lf 108858899685446) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995575837) (lf 990893080339775544) (lf 51132995575837) (lf 51132995575837)) (lf 3277139)) (node (node (lf 117108525670547) (lf 9150485875051465343020) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916332482716) (lf 909801896486141960) (lf 103916332482716) (lf 103916332482716)) (node (lf 68726792233005) (lf 120960372670546) (lf 68726792233005) (lf 68726792233005)) (lf 756683904919994384)) (node (node (lf 8117414157133615939724) (lf 1008908577555447866) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 59928551710733) (lf 909804097791148044) (lf 59928551710733) (lf 59928551710733)) (lf 114852675792889672658419772) (lf 963862685005709336))) (node (node (node (lf 13356032135) (lf 85767007666204) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059277) (lf 1004411578487455764) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330785941) (lf 93466273873962) (lf 121510330785941) (lf 121510330785941)) (lf 3211559)) (node (node (lf 13892706443) (lf 8265042157312772997160) (lf 13892706443) (lf 13892706443)) (node (lf 3825639449) (lf 852063) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232520860) (lf 909830486070214716) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3473761)) (node (node (lf 14429642887) (lf 981879284283686956) (lf 14429642887) (lf 14429642887)) (node (lf 11953868503918561476612) (lf 936823496263729160) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7584161873) (lf 8043537100045640073232)) (node (node (lf 1826967) (lf 963880278936961096) (lf 1826967) (lf 1826967)) (node (lf 114912858300615) (lf 97866467393556) (lf 114912858300615) (lf 114912858300615)) (lf 974959) (lf 1135001672419213336))) (node (node (node (lf 900812294115631238) (lf 900805694897848348) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 925737) (lf 1004413778987139114) (lf 925737) (lf 925737)) (node (lf 9076798001593970114710) (lf 7674692312553558081592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506487)) (node (node (lf 114908697043081) (lf 9298122875837170237480) (lf 114908697043081) (lf 114908697043081)) (node (lf 11585104750433446281242) (lf 666607516205088776) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 141302345474257) (lf 13556596804) (lf 141302345474257) (lf 141302345474257)) (lf 3309933)) (node (node (lf 14698127515) (lf 109956263641140) (lf 14698127515) (lf 14698127515)) (node (lf 57729796874311) (lf 747674510937079820) (lf 57729796874311) (lf 57729796874311)) (lf 16712130775) (lf 954842291477315600)) (node (node (lf 15100813457) (lf 981902372551442508) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192783) (lf 990873288056537108) (lf 62128917192783) (lf 62128917192783)) (lf 8658067553) (lf 102259682131992)))) (node (node (node (node (lf 1204363) (lf 136347495825432) (lf 1204363) (lf 1204363)) (node (lf 3825541129) (lf 9150593983432754987092) (lf 3825541129) (lf 3825541129)) (node (lf 114912791167120) (lf 101166210285606) (lf 114912791167120) (lf 114912791167120)) (lf 3449251)) (node (node (lf 80999653353768227677749252) (lf 1116978477548830748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864341) (lf 122608163848252) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605909) (lf 909828287046959160) (lf 68725718605909) (lf 68725718605909)) (lf 3162439)) (node (node (lf 14161240211) (lf 7822239236948668891180) (lf 14161240211) (lf 14161240211)) (node (lf 4094074925) (lf 101164197019656) (lf 4094074925) (lf 4094074925)) (node (lf 13282196226605860044840) (lf 13288407110) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3539327)) (node (node (lf 103914654638229) (lf 1117015860944044084) (lf 103914654638229) (lf 103914654638229)) (node (lf 119860593516682) (lf 7674692288364302270476) (lf 119860593516682) (lf 119860593516682)) (lf 8389615675) (lf 85767007469592))) (node (node (node (lf 2617319431) (lf 6715389547731715719196) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 122604674252808) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 6936804527508742930474) (lf 1744981) (lf 1744981)) (lf 3424537)) (node (node (lf 774704907479523466) (lf 1116985074618105896) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1107986675685277846) (lf 111057922941002) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103322218715) (lf 101162855268408) (lf 139103322218715) (lf 139103322218715)) (lf 3424599)) (node (node (lf 116558702747794) (lf 94565516804140) (lf 116558702747794) (lf 116558702747794)) (node (lf 499769) (lf 74773770567688) (lf 499769) (lf 499769)) (node (lf 13429788191944845393964) (lf 14764900444) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 79172353589264)) (node (node (lf 221207) (lf 927851479636213832) (lf 221207) (lf 221207)) (node (lf 59929625501773) (lf 120955675049996) (lf 59929625501773) (lf 59929625501773)) (lf 141304224522429) (lf 1134999473395925016))) (node (node (node (lf 40134926082057) (lf 1116978477548339228) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040419495) (lf 1004418175557320724) (lf 16040419495) (lf 16040419495)) (node (lf 14765695124) (lf 828760194950823986) (lf 14765695124) (lf 14765695124)) (lf 3162411)) (node (node (lf 1140973581) (lf 954855485617045544) (lf 1140973581) (lf 1140973581)) (node (lf 8120639529) (lf 950367) (lf 8120639529) (lf 8120639529)) (node (lf 794719) (lf 936852084371357756) (lf 794719) (lf 794719)) (lf 3162467)) (node (node (lf 84626873552489231146975240) (lf 9298276000423524368428) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 98530627489893313900199942) (lf 9127690248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8255332403) (lf 9297915697060171284496)) (node (node (lf 2214830105) (lf 1117002666804641864) (lf 2214830105) (lf 2214830105)) (node (lf 114912858267791) (lf 828743702276407316) (lf 114912858267791) (lf 114912858267791)) (lf 2105583) (lf 5100699672))) (node (node (node (lf 5033271307) (lf 981870486714155036) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 1004418177570586674) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 846777891995222072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3506491)) (node (node (lf 7674566190327676371080) (lf 1008898683024703528) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103916399583387) (lf 8117233999950018412552) (lf 103916399583387) (lf 103916399583387)) (node (lf 9445746397716005126304) (lf 13959299140) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3482023)) (node (node (lf 14698111115) (lf 1135017065582231604) (lf 14698111115) (lf 14698111115)) (node (lf 44535120437257) (lf 6936741460621285212172) (lf 44535120437257) (lf 44535120437257)) (lf 2039929) (lf 900799097828081680)) (node (node (lf 11611218053) (lf 119854284357708) (lf 11611218053) (lf 11611218053)) (node (lf 62127843418185) (lf 108861583835156) (lf 62127843418185) (lf 62127843418185)) (lf 1056889) (lf 1008916274136809496))))) (node (node (node (node (node (lf 155653) (lf 123151745384472) (lf 155653) (lf 155653)) (node (lf 10847144904496058220550) (lf 136347495825484) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750363153) (lf 8117513229723985657876) (lf 53331750363153) (lf 53331750363153)) (lf 17249050849)) (node (node (lf 11476770955) (lf 8043735265026314502172) (lf 11476770955) (lf 11476770955)) (node (lf 12483739827) (lf 14966784056) (lf 12483739827) (lf 12483739827)) (node (lf 121510733373595) (lf 936849882932084792) (lf 121510733373595) (lf 121510733373595)) (lf 3440961)) (node (node (lf 3422724115) (lf 9298275998224501112872) (lf 3422724115) (lf 3422724115)) (node (lf 1126003273486450842) (lf 91268592222216) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942147) (lf 115456506216516) (lf 942147) (lf 942147)) (lf 3424633)) (node (node (lf 51131384569877) (lf 136347495530548) (lf 51131384569877) (lf 51131384569877)) (node (lf 13960290502) (lf 828739301813977100) (lf 13960290502) (lf 13960290502)) (lf 13872496543863466164280) (lf 1134986279256686608))) (node (node (node (lf 4630585349) (lf 6862945485923151052828) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 1135024762163953750) (lf 11342766217) (lf 11342766217)) (node (lf 102158438020456222141603906) (lf 103365233573926) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3326217)) (node (node (lf 81000834017453136398098436) (lf 774711499985092648) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1499191) (lf 778308) (lf 1499191) (lf 1499191)) (node (lf 53332555767885) (lf 936849885348102200) (lf 53332555767885) (lf 53332555767885)) (lf 3293515)) (node (node (lf 29139004497941) (lf 7822257251347178405932) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107741) (lf 7453331357280361742344) (lf 8389107741) (lf 8389107741)) (node (lf 7315742763) (lf 990902975944425546) (lf 7315742763) (lf 7315742763)) (lf 136347495333923)) (node (node (lf 103914386137229) (lf 100063074943030) (lf 103914386137229) (lf 103914386137229)) (node (lf 59928820162635) (lf 9395798028) (lf 59928820162635) (lf 59928820162635)) (lf 16980598971) (lf 1134992876326060056))) (node (node (node (lf 10134560903) (lf 7895981168451274506268) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 14966423564) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 7453331375972059414570) (lf 46734814781461) (lf 46734814781461)) (lf 3490077)) (node (node (lf 5301723147) (lf 7822257249148155150376) (lf 5301723147) (lf 5301723147)) (node (lf 31339772813337) (lf 14093639762) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218709) (lf 103361072889916) (lf 139103322218709) (lf 139103322218709)) (lf 3440987)) (node (node (lf 3691192343) (lf 7896161321232462676012) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 108860778528776) (lf 680003) (lf 680003)) (lf 7584211023) (lf 7822122127965194256400)) (node (node (lf 1319063) (lf 1135017065582264392) (lf 1319063) (lf 1319063)) (node (lf 59929625468941) (lf 76973062553612) (lf 59929625468941) (lf 59929625468941)) (lf 139104999932092) (lf 94563100622872))) (node (node (node (lf 110510650499207) (lf 837755300114546716) (lf 110510650499207) (lf 110510650499207)) (node (lf 15973302414) (lf 122605479493652) (lf 15973302414) (lf 15973302414)) (node (lf 12618104422856248573974) (lf 846774594265645106) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244337)) (node (node (lf 5435957261) (lf 8265069178910537269288) (lf 5435957261) (lf 5435957261)) (node (lf 136351858475176) (lf 14966227052) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 103361341620284) (lf 1827035) (lf 1827035)) (lf 3178857)) (node (node (lf 1269787) (lf 900822184887795764) (lf 1269787) (lf 1269787)) (node (lf 113263121064070) (lf 6789068428839538032652) (lf 113263121064070) (lf 113263121064070)) (lf 13724936103172250681428) (lf 7822194185559232315408)) (node (node (lf 270361) (lf 113257214492748) (lf 270361) (lf 270361)) (node (lf 1712209) (lf 846758101054357524) (lf 1712209) (lf 1712209)) (lf 2023663) (lf 7516618776)))) (node (node (node (node (lf 155655) (lf 113257214492696) (lf 155655) (lf 155655)) (node (lf 100616656707719) (lf 954876378217087054) (lf 100616656707719) (lf 100616656707719)) (node (lf 101553901283135817486237712) (lf 9933062164) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3219847)) (node (node (lf 11476885643) (lf 9298113862040845713436) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 122608163520572) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029609626) (lf 101162318069816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3547567)) (node (node (lf 10134659219) (lf 94563100688428) (lf 10134659219) (lf 10134659219)) (node (lf 4094124085) (lf 93467615510536) (lf 4094124085) (lf 4094124085)) (node (lf 7047274535) (lf 950340) (lf 7047274535) (lf 7047274535)) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 116555749425204) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081294923) (lf 8117396131735627300876) (lf 50033081294923) (lf 50033081294923)) (lf 140754200477880) (lf 1008885488885170192))) (node (node (node (lf 9463472261) (lf 7895963154052764991516) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1135030259722092640) (lf 1400875) (lf 1400875)) (node (lf 118211795902611) (lf 91267250290726) (lf 118211795902611) (lf 118211795902611)) (lf 3326221)) (node (node (lf 86321394720901) (lf 9297933724652820332584) (lf 86321394720901) (lf 86321394720901)) (node (lf 101717107957911) (lf 1004413780866187334) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555702301) (lf 12348915768) (lf 53332555702301) (lf 53332555702301)) (lf 3211601)) (node (node (lf 83418980732527781374738436) (lf 7822320301741961707564) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139100906021037) (lf 846751503984590856) (lf 139100906021037) (lf 139100906021037)) (node (lf 68727060930637) (lf 13959528528) (lf 68727060930637) (lf 68727060930637)) (lf 138546787221539)) (node (node (lf 6936696433977169445004) (lf 1116992771199991862) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 42336231399437) (lf 7674755338759085572108) (lf 42336231399437) (lf 42336231399437)) (lf 68727329366077) (lf 900812289282998296))) (node (node (node (lf 13355835527) (lf 9297933718055750565916) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723149) (lf 122604942688268) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045589) (lf 93465736675370) (lf 64327672045589) (lf 64327672045589)) (lf 3490079)) (node (node (lf 1187983) (lf 9297996775047603634216) (lf 1187983) (lf 1187983)) (node (lf 8120639543) (lf 122609640308818) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232520916) (lf 7674755365147364638780) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3375457)) (node (node (lf 12282159251) (lf 9298113870836938735660) (lf 12282159251) (lf 12282159251)) (node (lf 97926090784102505085681668) (lf 909801898767892488) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8657969261) (lf 7379454313390888255504)) (node (node (lf 1269903) (lf 954873079682203720) (lf 1269903) (lf 1269903)) (node (lf 100948774286038799349235726) (lf 765693307761541140) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1056879) (lf 1008900880973791256))) (node (node (node (lf 900799099506311300) (lf 7822320292945868685340) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 925741) (lf 14966636582) (lf 925741) (lf 925741)) (node (lf 999917328870719638) (lf 11946328114) (lf 999917328870719638) (lf 999917328870719638)) (lf 3359031)) (node (node (lf 114908697059469) (lf 9298113868637915480104) (lf 114908697059469) (lf 114908697059469)) (node (lf 33539064487979) (lf 630578721870413832) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 13288128580) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178861)) (node (node (lf 10537361555) (lf 102262098051124) (lf 10537361555) (lf 10537361555)) (node (lf 44535120453701) (lf 666609717912698892) (lf 44535120453701) (lf 44535120453701)) (lf 8121147479) (lf 774698308261478416)) (node (node (lf 794657) (lf 1008922871206674508) (lf 794657) (lf 794657)) (node (lf 44535523155985) (lf 936830091722784788) (lf 44535523155985) (lf 44535523155985)) (lf 2105473) (lf 100060658843672)))) (node (node (node (node (lf 1204357) (lf 1117009263874179096) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 1135020364117442638) (lf 2751782921) (lf 2751782921)) (node (lf 123709085524113) (lf 765703203366191142) (lf 123709085524113) (lf 123709085524113)) (lf 3318163)) (node (node (lf 1155085) (lf 9298140883638609985564) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 14966816828) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555817037) (lf 111063023042616) (lf 53332555817037) (lf 53332555817037)) (lf 3260741)) (node (node (lf 12013723795) (lf 1116987273641361452) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504349) (lf 6936804508817045258248) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129453998121) (lf 7785513028) (lf 62129453998121) (lf 62129453998121)) (lf 3506557)) (node (node (lf 121506572230797) (lf 1008926169741606964) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291179273090748661770) (lf 846753700323491852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17181909176) (lf 774704900767711256))) (node (node (node (lf 1155205) (lf 9150341751067296202780) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 9127583752) (lf 11611234443) (lf 11611234443)) (node (lf 117661972979858) (lf 990883184735125542) (lf 117661972979858) (lf 117661972979858)) (lf 3326229)) (node (node (lf 6346382602072256233604) (lf 92364077432872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968418983) (lf 1004418179181199434) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 990893080876646456) (lf 68725718556701) (lf 68725718556701)) (lf 3391829)) (node (node (lf 117108525670533) (lf 963864884029259820) (lf 117108525670533) (lf 117108525670533)) (node (lf 138551150198956) (lf 936823494653018120) (lf 138551150198956) (lf 138551150198956)) (node (lf 13429788193594314408012) (lf 14093811794) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 774698303697911824)) (node (node (lf 8117414155484147122316) (lf 1135009369000869946) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 51132727140421) (lf 909804098328018956) (lf 51132727140421) (lf 51132727140421)) (lf 114852675792889672658288700) (lf 1008898681950502936))) (node (node (node (lf 1122313) (lf 954848888547082268) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 909808494965243924) (lf 12684992653) (lf 12684992653)) (node (lf 14765695186) (lf 6936804531906789441586) (lf 14765695186) (lf 14765695186)) (lf 3227943)) (node (node (lf 1171591) (lf 900812291967615016) (lf 1171591) (lf 1171591)) (node (lf 8120639541) (lf 1826920) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 909830486607085628) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3490145)) (node (node (lf 14429905047) (lf 1008900882047959084) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 936823496532164616) (lf 1630279) (lf 1630279)) (lf 111225898279995991999184976) (lf 8264898028930557345808)) (node (node (lf 1826959) (lf 9150548940839411433544) (lf 1826959) (lf 1826959)) (node (lf 131405666967755) (lf 6936804515414115024916) (lf 131405666967755) (lf 131405666967755)) (lf 14093889000144529899614) (lf 100059182432280))) (node (node (node (lf 900812294115631236) (lf 9298059818845317169180) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 925713) (lf 14966669354) (lf 925713) (lf 925713)) (node (lf 1794139) (lf 7748479288848530505784) (lf 1794139) (lf 1794139)) (lf 3522871)) (node (node (lf 114909770817677) (lf 8265123222106065813544) (lf 114909770817677) (lf 114909770817677)) (node (lf 11585104750433446215706) (lf 7305577260705321746440) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123709890896033) (lf 990902974870536260) (lf 123709890896033) (lf 123709890896033)) (lf 3342701)) (node (node (lf 12550627475) (lf 954873077803057204) (lf 12550627475) (lf 12550627475)) (node (lf 44535120453641) (lf 747674511205515276) (lf 44535120453641) (lf 44535120453641)) (lf 16712130743) (lf 79172353818640)) (node (node (lf 319523) (lf 1008923970718318668) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 81370840334356) (lf 53331750412305) (lf 53331750412305)) (lf 1056893) (lf 102262098051096)))) (node (node (node (node (lf 80273610948740) (lf 138546787516440) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046897705) (lf 9298167936022699835476) (lf 7046897705) (lf 7046897705)) (node (lf 123159329751184) (lf 828753598149492774) (lf 123159329751184) (lf 123159329751184)) (lf 3383707)) (node (node (lf 81000833945388945089052676) (lf 1134992876326748188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325524299797) (lf 122608163913788) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398294557) (lf 114361557975096) (lf 51133398294557) (lf 51133398294557)) (lf 3211591)) (node (node (lf 14161436819) (lf 8264961094718503436332) (lf 14161436819) (lf 14161436819)) (node (lf 4094074909) (lf 828737105206640648) (lf 4094074909) (lf 4094074909)) (node (lf 13282160193960348811304) (lf 936859780415881290) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 756690501989851164)) (node (node (lf 121506840682645) (lf 136347495825460) (lf 121506840682645) (lf 121506840682645)) (node (lf 13826089098) (lf 846753702739410956) (lf 13826089098) (lf 13826089098)) (lf 8255332411) (lf 954848888546885656))) (node (node (node (lf 4764803079) (lf 7379472334386467536924) (lf 4764803079) (lf 4764803079)) (node (lf 4094009387) (lf 1004384090159480844) (lf 4094009387) (lf 4094009387)) (node (lf 51132995625029) (lf 101166478721066) (lf 51132995625029) (lf 51132995625029)) (lf 3490073)) (node (node (lf 774704907278172292) (lf 819747496258879528) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1107986675685179542) (lf 122609103372362) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709890977949) (lf 909830483788464188) (lf 123709890977949) (lf 123709890977949)) (lf 3490135)) (node (node (lf 116558232961156) (lf 1116987273641558060) (lf 116558232961156) (lf 116558232961156)) (node (lf 1441222253529727008) (lf 74774039003144) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 13429788193594314162220) (lf 884840) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 1116971880478343184)) (node (node (lf 221199) (lf 954873077803089992) (lf 221199) (lf 221199)) (node (lf 59928820162573) (lf 9396092940) (lf 59928820162573) (lf 59928820162573)) (lf 140754468946140) (lf 94561490010136))) (node (node (node (lf 79791760533807327459983364) (lf 1134992876326256668) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040419471) (lf 9932890132) (lf 16040419471) (lf 16040419471)) (node (lf 1761367) (lf 828760195219259442) (lf 1761367) (lf 1761367)) (lf 3195179)) (node (node (lf 1140973577) (lf 1008898681950797864) (lf 1140973577) (lf 1140973577)) (node (lf 8120639513) (lf 1826932) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 12617318460) (lf 778331) (lf 778331)) (lf 3195235)) (node (node (lf 10330428900450345598996) (lf 900819985864507444) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 98531217785703672605851654) (lf 990866691792273416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68727329415221) (lf 774698304234946576)) (node (node (lf 2214830097) (lf 1135017065582559304) (lf 2214830097) (lf 2214830097)) (node (lf 113813078204559) (lf 828743702544842772) (lf 113813078204559) (lf 113813078204559)) (lf 2105567) (lf 113254932578328))) (node (node (node (lf 2885804043) (lf 1008892084881031196) (lf 2885804043) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 14966734898) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439179) (lf 846777892263657528) (lf 121510733439179) (lf 121510733439179)) (lf 3522875)) (node (node (lf 936828446616682632) (lf 9150593959243499175976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 138001394393259) (lf 666607518621007880) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564843680) (lf 114356189265988) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277173)) (node (node (lf 14698373275) (lf 116553870311476) (lf 14698373275) (lf 14698373275)) (node (lf 57729259970569) (lf 765688909715030028) (lf 57729259970569) (lf 57729259970569)) (lf 66528440393833) (lf 927820693310636048)) (node (node (lf 1417385) (lf 1135026961187029068) (lf 1417385) (lf 1417385)) (node (lf 62128917192781) (lf 891794097059708948) (lf 62128917192781) (lf 62128917192781)) (lf 8657969249) (lf 109958679560216))))) (node (node (node (node (node (lf 286725) (lf 7516815384) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 138546787516492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843385361) (lf 945837293393559572) (lf 62127843385361) (lf 62127843385361)) (lf 17249018081)) (node (node (lf 13624254603) (lf 8265096193911231774748) (lf 13624254603) (lf 13624254603)) (node (lf 12215279762) (lf 1004423675531460664) (lf 12215279762) (lf 12215279762)) (node (lf 120410684874907) (lf 12348588088) (lf 120410684874907) (lf 120410684874907)) (lf 3473729)) (node (node (lf 5570207763) (lf 819749693805723692) (lf 5570207763) (lf 5570207763)) (node (lf 1126003273486385306) (lf 747672312182259720) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942115) (lf 14764703812) (lf 942115) (lf 942115)) (lf 3449251)) (node (node (lf 85835946946058649289785356) (lf 138546787221556) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13490503816) (lf 7453313345080875483148) (lf 13490503816) (lf 13490503816)) (lf 13872528070710259417144) (lf 8265069165716397735952))) (node (node (node (lf 1409392645) (lf 7379454319987958022172) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 1008926170815397978) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438002440724053245970) (lf 846767996390572070) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3178765)) (node (node (lf 86321394720907) (lf 7822194198753371848744) (lf 86321394720907) (lf 86321394720907)) (node (lf 11437512781245968695318) (lf 1826884) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057749) (lf 115461069619256) (lf 68725987057749) (lf 68725987057749)) (lf 3359055)) (node (node (lf 46731190542357) (lf 837764096207568940) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570810925) (lf 7674692286165279014920) (lf 68723570810925) (lf 68723570810925)) (node (lf 7181262891) (lf 111057923014730) (lf 7181262891) (lf 7181262891)) (lf 136347495456820)) (node (node (lf 121506572181645) (lf 1135007169977614390) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535388921869) (lf 990868890010025996) (lf 44535388921869) (lf 44535388921869)) (lf 16846119099) (lf 774711497837576216))) (node (node (node (lf 11208302727) (lf 8264916049926136627228) (lf 11208302727) (lf 11208302727)) (node (lf 4094009357) (lf 1004423672578670604) (lf 4094009357) (lf 4094009357)) (node (lf 64327135158293) (lf 7674692304856976687146) (lf 64327135158293) (lf 64327135158293)) (lf 3522845)) (node (node (lf 5301723143) (lf 8264979106917989695528) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136309) (lf 14966997074) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890928797) (lf 103361341325372) (lf 123709890928797) (lf 123709890928797)) (lf 3490139)) (node (node (lf 5838675991) (lf 8265096202707324796972) (lf 5838675991) (lf 5838675991)) (node (lf 46734412161093) (lf 891787499989942280) (lf 46734412161093) (lf 46734412161093)) (lf 1958095) (lf 702640714223419408)) (node (node (lf 1319055) (lf 7896134315027861192776) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 76973599424524) (lf 1695823) (lf 1695823)) (lf 140754468700348) (lf 954857684640038936))) (node (node (node (lf 92918464454789) (lf 9297996768450533867548) (lf 92918464454789) (lf 92918464454789)) (node (lf 15973269646) (lf 122605479559188) (lf 15973269646) (lf 15973269646)) (node (lf 135804116164807) (lf 97863783186482) (lf 135804116164807) (lf 135804116164807)) (lf 3162419)) (node (node (lf 5435957257) (lf 927833889731887144) (lf 5435957257) (lf 5435957257)) (node (lf 136351858475176) (lf 6789032397843495747592) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827031) (lf 103361878491196) (lf 1827031) (lf 1827031)) (lf 3211625)) (node (node (lf 3959660571) (lf 102259682132020) (lf 3959660571) (lf 3959660571)) (node (lf 117661167575174) (lf 666609715228344332) (lf 117661167575174) (lf 117661167575174)) (lf 13724918087124272185396) (lf 7895981161854204739600)) (node (node (lf 6509830169) (lf 1135020364117164108) (lf 6509830169) (lf 6509830169)) (node (lf 44535523156041) (lf 846758101591228436) (lf 44535523156041) (lf 44535523156041)) (lf 2023647) (lf 136347495333912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117005965339246616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 963883577471844430) (lf 12282290311) (lf 12282290311)) (node (lf 123709085573321) (lf 990873288862040084) (lf 123709085573321) (lf 123709085573321)) (lf 3252619)) (node (node (lf 13624369291) (lf 963856089681149980) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 1004411581171810364) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 108863999754296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178821)) (node (node (lf 10403094675) (lf 954857684640104492) (lf 10403094675) (lf 10403094675)) (node (lf 4094124077) (lf 765686710691774472) (lf 4094124077) (lf 4094124077)) (node (lf 62129454243913) (lf 120953527566404) (lf 62129454243913) (lf 62129454243913)) (lf 3219847)) (node (node (lf 85837127663781805736230924) (lf 1117009263874179124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 58829979639883) (lf 828739304229896204) (lf 58829979639883) (lf 58829979639883)) (lf 140754200477880) (lf 1116971880479064080))) (node (node (node (lf 10000343173) (lf 8043537106642709839900) (lf 10000343173) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 1135043453861691504) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 120410953375891) (lf 909818391442309158) (lf 120410953375891) (lf 120410953375891)) (lf 3490065)) (node (node (lf 95117487743109) (lf 819747494782468136) (lf 95117487743109) (lf 95117487743109)) (node (lf 101717107859607) (lf 13288333382) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 12348981304) (lf 68725987057693) (lf 68725987057693)) (lf 3162451)) (node (node (lf 83418980840614172431630340) (lf 8265042159511796252716) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139100906021021) (lf 846751504521461768) (lf 139100906021021) (lf 139100906021021)) (node (lf 68727060930605) (lf 114356994768976) (lf 68727060930605) (lf 68727060930605)) (lf 116555749425187)) (node (node (lf 8117288054694580748428) (lf 900822185156345914) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59929625469003) (lf 111060070252556) (lf 59929625469003) (lf 59929625469003)) (lf 68727329235005) (lf 92364077334552))) (node (node (node (lf 11208417415) (lf 837755296490618908) (lf 11208417415) (lf 11208417415)) (node (lf 12684992683) (lf 1004393986301149204) (lf 12684992683) (lf 12684992683)) (node (lf 64327135043605) (lf 936842188229836842) (lf 64327135043605) (lf 64327135043605)) (lf 3522847)) (node (node (lf 13892722831) (lf 900812289551695912) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136281) (lf 14764728412) (lf 66524279136281) (lf 66524279136281)) (node (lf 1008927827197329564) (lf 8117477222917199183932) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3408225)) (node (node (lf 14429642899) (lf 8265105209906579554348) (lf 14429642899) (lf 14429642899)) (node (lf 11953832472922519257092) (lf 114358336749576) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584194641) (lf 756683907336044560)) (node (node (lf 1826971) (lf 8043744296414825070664) (lf 1826971) (lf 1826971)) (node (lf 100949364644900102929465358) (lf 6789203541226405904404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1007735) (lf 94565516541976))) (node (node (node (lf 7379454313395251101828) (lf 7896107269240841109532) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583670289) (lf 122606687518758) (lf 7583670289) (lf 7583670289)) (node (lf 1108007568553951382) (lf 846777889579302968) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3408183)) (node (node (lf 114908697059465) (lf 8265105207707556298792) (lf 114908697059465) (lf 114908697059465)) (node (lf 67623924949035) (lf 630578722407284744) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 108858631045188) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3195245)) (node (node (lf 10537361547) (lf 1116994970222805044) (lf 10537361547) (lf 10537361547)) (node (lf 57729259987013) (lf 6789149493632830849036) (lf 57729259987013) (lf 57729259987013)) (lf 8121147447) (lf 9150359758868735950864)) (node (node (lf 10805813393) (lf 116555749425228) (lf 10805813393) (lf 10805813393)) (node (lf 53331750412361) (lf 945837291111743508) (lf 53331750412361) (lf 53331750412361)) (lf 8658067577) (lf 100063074762776)))) (node (node (node (node (lf 1138823) (lf 123152819290136) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 9150566961834990714964) (lf 7046766631) (lf 7046766631)) (node (lf 123159329751240) (lf 801732000385220646) (lf 123159329751240) (lf 123159329751240)) (lf 3326211)) (node (node (lf 42333143965709) (lf 1008892085954936860) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286613) (lf 1004423675799896124) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057755) (lf 8117477220718175928376) (lf 68725987057755) (lf 68725987057755)) (lf 3293509)) (node (node (lf 14161207443) (lf 1135001672419278892) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 828737102790721544) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500509225) (lf 114362497499206) (lf 66527500509225) (lf 66527500509225)) (lf 3539325)) (node (node (lf 121508719730843) (lf 1117012562409111604) (lf 121508719730843) (lf 121508719730843)) (node (lf 99740291233316286277107722) (lf 7305757406889440149516) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 2056315) (lf 85765396856856))) (node (node (node (lf 1220741) (lf 9297915703657241051164) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 14966390792) (lf 12550758539) (lf 12550758539)) (node (lf 119860996235410) (lf 91267250618406) (lf 119860996235410) (lf 119860996235410)) (lf 3375385)) (node (node (lf 702640716170477700) (lf 954855485616848936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 828762948696850582) (lf 13556768842) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718491165) (lf 101162318364728) (lf 68725718491165) (lf 68725718491165)) (lf 3424597)) (node (node (lf 85771907383428) (lf 981879282807177260) (lf 85771907383428) (lf 85771907383428)) (node (lf 138551150198940) (lf 945830694041976840) (lf 138551150198940) (lf 138551150198940)) (node (lf 13429788193594314407980) (lf 990907374527807570) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 79168327057424)) (node (node (lf 8117414157133615890572) (lf 1008908578629353530) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59928820162629) (lf 114358605185036) (lf 59928820162629) (lf 59928820162629)) (lf 114852675792889672121417788) (lf 92366493253656))) (node (node (node (lf 22541666230281) (lf 1008892084880834588) (lf 22541666230281) (lf 22541666230281)) (node (lf 103365704237196) (lf 1004413777510744084) (lf 103365704237196) (lf 103365704237196)) (node (lf 14295908500) (lf 7674674294856513683506) (lf 14295908500) (lf 14295908500)) (lf 3309863)) (node (node (lf 1695887) (lf 9298059825442386935848) (lf 1695887) (lf 1695887)) (node (lf 66524279119897) (lf 884831) (lf 66524279119897) (lf 66524279119897)) (node (lf 1135030266232471708) (lf 936852083566051388) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3514795)) (node (node (lf 963870385950048390) (lf 1116987273641852972) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 47834058006599) (lf 945830696323792904) (lf 47834058006599) (lf 47834058006599)) (lf 7852679251) (lf 756683909751963664)) (node (node (lf 999887088542466190) (lf 981894677446475848) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 114912858300559) (lf 7674674278363839266836) (lf 114912858300559) (lf 114912858300559)) (lf 2105595) (lf 102258474123288))) (node (node (node (lf 1138699) (lf 927827290380402716) (lf 1138699) (lf 1138699)) (node (lf 1369155862324903952) (lf 122606955954218) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 51133398278219) (lf 103366441533496) (lf 51133398278219) (lf 51133398278219)) (lf 3359035)) (node (node (lf 114909770817673) (lf 981877085260431400) (lf 114909770817673) (lf 114909770817673)) (node (lf 103916399648939) (lf 7453151213295266594824) (lf 103916399648939) (lf 103916399648939)) (node (lf 1013431976714698912) (lf 111057922768964) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3285391)) (node (node (lf 14698111123) (lf 1008916274136809524) (lf 14698111123) (lf 14698111123)) (node (lf 57729259986953) (lf 747674511742386188) (lf 57729259986953) (lf 57729259986953)) (lf 16577650871) (lf 1116971880478572560)) (node (node (lf 352291) (lf 1135024762163740748) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 81371108769812) (lf 62127843434513) (lf 62127843434513)) (lf 8658034801) (lf 109956263641112)))) (node (node (node (node (lf 1089541) (lf 6346436651858344083484) (lf 1089541) (lf 1089541)) (node (lf 7046766601) (lf 1135023662652325972) (lf 7046766601) (lf 7046766601)) (node (lf 123159329702032) (lf 846767993974652966) (lf 123159329702032) (lf 123159329702032)) (lf 3178761)) (node (node (lf 81000834017446539126980612) (lf 774711498374479912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363464596172608782356) (lf 122608834625604) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 68725718605901) (lf 8117504242315940200504) (lf 68725718605901) (lf 68725718605901)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 819749697698054188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 828737105475076104) (lf 8389107765) (lf 8389107765)) (node (lf 13282196222757367775272) (lf 120959835799626) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 756690503801831452)) (node (node (lf 103914654638221) (lf 138546787516468) (lf 103914654638221) (lf 103914654638221)) (node (lf 14631395466) (lf 846753703007846412) (lf 14631395466) (lf 14631395466)) (lf 8255266875) (lf 1008892084880637976))) (node (node (node (lf 2617368583) (lf 774704902915325980) (lf 2617368583) (lf 2617368583)) (node (lf 3020251149) (lf 1004400582834143244) (lf 3020251149) (lf 3020251149)) (node (lf 64327672045651) (lf 828755796904312874) (lf 64327672045651) (lf 64327672045651)) (lf 3375389)) (node (node (lf 774704907479523460) (lf 819747498674798632) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1107986125593821334) (lf 122609103437898) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766869) (lf 936852081955340348) (lf 139103053766869) (lf 139103053766869)) (lf 3539287)) (node (node (lf 954848892909928580) (lf 1135001672419475500) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 565315) (lf 74774575874056) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 950380) (lf 1957999) (lf 1957999)) (lf 6198808649475800924176)) (node (node (lf 188431) (lf 963880277192048712) (lf 188431) (lf 188431)) (node (lf 59929625468997) (lf 9396125708) (lf 59929625468997) (lf 59929625468997)) (lf 140754468946108) (lf 819749693805658136))) (node (node (node (lf 79791760605864921497911300) (lf 7379535384781250838556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040386703) (lf 14966489108) (lf 16040386703) (lf 16040386703)) (node (lf 47834326425623) (lf 828760195756130354) (lf 47834326425623) (lf 47834326425623)) (lf 3244331)) (node (node (lf 44531361898505) (lf 92366493548584) (lf 44531361898505) (lf 44531361898505)) (node (lf 136901614297257) (lf 120953527591004) (lf 136901614297257) (lf 136901614297257)) (node (lf 778327) (lf 12617351228) (lf 778327) (lf 778327)) (lf 3228003)) (node (node (lf 10330428896601853558792) (lf 954863182198259764) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 118211393167559) (lf 74774039298056) (lf 118211393167559) (lf 118211393167559)) (lf 68727597867061) (lf 6715389541134645952528)) (node (node (lf 270365) (lf 954876376337989708) (lf 270365) (lf 270365)) (node (lf 8781650092566125297806) (lf 828743703081713684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056439) (lf 116553870114840))) (node (node (node (lf 5033517067) (lf 85769423781916) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 122607492759602) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139091) (lf 846777892800528440) (lf 138003542139091) (lf 138003542139091)) (lf 3350935)) (node (node (lf 936836693155233932) (lf 9298167911833444024360) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001260109995) (lf 666607518889443336) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 114356457701444) (lf 876647) (lf 876647)) (lf 3309941)) (node (node (lf 8043618171440365453450) (lf 119852807847988) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729796874249) (lf 6789203536828359393292) (lf 57729796874249) (lf 57729796874249)) (lf 70926621122665) (lf 981863889644388368)) (node (node (lf 1384581) (lf 123152819290188) (lf 1384581) (lf 1384581)) (node (lf 53331750395921) (lf 909808495837659156) (lf 53331750395921) (lf 53331750395921)) (lf 1056881) (lf 1117002666804314136))))))
set_option maxRecDepth 524288 in
private def p20695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31dc61e85ad0a4a14dc37686f10c16183c33386af0d2600141d583bf192a32a41cf847508fa329c22185570851001619f8d871b562f64002811118b1090e11d83c3005236ac349860f0de214f429c85ad0a4a31dc1278c3c81d7064c018801d195a321c65780eb17160f0c014824309fe03646d586910c1a08043318213049609da6d5c33f1b0e0d4c5ec84430226329a6d2c525048a14e227fcc87005232b41e18103067e00c465784ff17b204440898c59194e156422183530d1e1a44305860d0d5e1b9c213845d0c620dac1b786ef86ce323a27fcc87195a0f0c19f8031195e361c348860d0dce18446d884fe8c2300c410042438a9632b2075c031195a321c0758c77048618446d2854b195a32bc2d686ef0a79369663b824919591bbe01886ef1b131834373863189fe0802308c3b71b5d090e0c98031190e0dac1bc8d89193903ae0c98031003a040c643833f195a32bc5428da504862f64015844f1b5606040b681ab19520efc6c386910d2a183430886e70c6204c414a820118b2084c11281151836075c286854b01d614746d8c36b00d936ae01880bc89ff084c112851d0a1a306a121cda5034a35bc07580b48327004400c8193195a090c63b8c87005200ac5c58bd904aa069405a8d5d0401090e0238c1b042e32bc01c804718360124647850b0032064c27f8c3d190e00a45c58db106de0044121860b0dca14742a48dae8487090c292800303ea194432d8667040e08c400282a505d60a2c62c44ff8326011c60d8049191e01140218011195e2a146438cad06de00a40158b8b17b2094427f80b5032206640eb4193808e306c0248c8f008a010c0088caf150a321c1b78cad032630f46d58b8b04a208e46d98c771b6a075c0b8807509ff036410b84fe9b6b004407880b89b67011402180111b4a0bec0eb4dab832630f40238c1b190e32b40248c8f06de142c1a0803900320f0c1a7868f0c161a6c1ae83c7049632b41e181f5195e35f4291839d192935f61a7868f0c161b6c65685091b5615642d68c5908d231da0c9c0471836321c6568049191e0dbc0fa850b068200e46578525032608ec6be8db1847614940fa825518ee16b42a582170a6e08146b386ec8327321c65685250092323c1b78341002232bc0c98c77048616b46d583c3076e2e2c6d7cc9d1b5b03cc05c4dab869e14ec6d4c6931b4f1c043784193808e306c6438cad0a4a0124647836f03ea0d0412081931afb2e2c1e18079069e35f43474193808e306c0228043003200445428da503ae064c05a8d5d00ca085c4514da5833e03c405a4da3850e31626d0c54b0a39034e1b580d29b3f0eac1e18d9d992a021c5c54d9b878e0f4c647850b007a0d726cbcca908fa329a6c5c27903f21564284850b0a1a323c60d805306d2362c1088d958aee055415d4d8b844a2c6c070824b013d11a617b8288833b091465640d381a6365c64a40d399560674069868f0c161a8c19f8077002e0dbc6478365078e0e542918cac833b00a40128b8b1636362c6ca40d3995e0cfc1a9843b1b0e11242218bd91952329c6cd801b086e05ec21a801700262a141b2846901a6075c0ce813e9b2f365c6cdcc8f06de32aa6cccca708fa10da6cbc01706ca0f4c6cacc9d06f232aa049c077190e32ac656833f0a4a024c5c58087192a365c1a7868f0c161a8c6ca4d9786f20df464e8d8b16350f6e351870d0d1d024e6558c87002e36641bc836f193a323c1b283d3002e004c6558c871b320de464e836f191e0d941ed8095067e32bc116801b192a365c1a98d87012610ec5ec816f027d36666568525190e0cfc655834f0d26183c3788d8c9b2f1a3c30586a300ee149c6cac395078e364c20d8c9c9b27005c1e383c906ca323a6c8c437194d363e2918d8d8a9614e26c5c01700263626079806c82730cfc6c38bd90036004c1a5834f089200a46548b8b034e04e26c3c02b089e0d4a6c2c447020e04c26c1c57702aa11ba6c0c1e1038213b432487190d9935fe23a847d194e0d142ab8107085135f6305865b045d1c2631e86d70e1135ee0e381c504ce179415e4d79828a15bc15485870cda1c6438141418b46122a09dc141002a04ea03ac085016901ce03a801100e513f627184fc9aef0abc02782109aeb35bc09b4d738a460ebc29d4d7181220e72374cc7d044630a227fc54b049216b413b86630cca183430786ef0dd214dc27f851c9adf043c08681d69adb088c1004d699ad219421efc54707bd351e274854707c5171e0c881990156075c0868d468b8b17142eb85c69a8f02dc00e81910332351a32cc4e907bd186630c86589ad71c3435142ed8c161a6a000c007000214341024005800e001414982ec9ad31c3437246b38e1a196a352c6110d651a76285835c8cc3183437342ed85da156413f465d8c1a1a7230ac6610c2a1a92329c6530e1e19726b3c70d0ca1197e380865e9acb053c0a9801c9ac705440a6801c9ac3014c1084d5f82220a1a6aec06300ce00726adc23504c9356616a82c305a61fc26abc24b047e312a6aac5530a9e32da6a9cd5319360f0c6414d5387660eb46464d51878632f26a7c1c7039a06ca5a2c36f06fa2d126a6c5d702e20c126a5c54f0aa633926a4c40307e2278a4e4c3fb07fa0fac4e44d47809e075a6a2c033027d2eee5dd8bbf078234e25ddc3c3077e2eea6a1c1ed0679) (ReplayFast.packedGroup 6 0x18ea6c5c113027d362613080d5019a01aa6bfc02b06a11af636b86bc8ce31c1c3384d7d84660c026abc56706a218d437f4d37820a04ba319c6330dfd34760238053070d097e2f5825f03ad344602983689a1f0354068801c86a30cfc1a84d0389b618042764cf1898a13e227fc3fd09fd300e601844708862fc2601cc03089e3402655c1df0622059c0c54ca9888e340a323c68d0c8d13c626d84f0993b1b44382c7070e09323e26d81e1095213b262cc2db05ba0b343d54c1b808e00bc0354bb587560f0c5da4bc3982234442228d36918317642ef85bc825f0cfc015812f0c520d423f8c8c10fe12ede5338acd088a2aaa5d8c031008e01aa460c2d9059623023f8c7f105921ee25d6c113086d2e9e00c806a9747007411b8179060d2df6023821096f708cc181427d83f209f25b9c11308692d7e2d283048c471bac3658622963716941834a83812208e24dfc5ef0abe16d23bec1ef016203fa378c6f116f609045cf46f1849208f45be46ef848e355a1a6c33f06991b5636a8d0906ee33b236ac37d06e2346a351c6a30daa2e9c1d58bc28dab1a8c36a83a917511b9e1be83508dab0ebc351cbb317620efc5d0469d9ab21a7416582dd12c51a766ac87e7059a1f5234dc037026d1a5e2ef85d70b25199e4fd8a07092e27fa331c21f042a2dca32dcb07042e2d7a1d8c3b1075a343a328c02906a518d636586968c671b2c3194631806a0802314c6990c4319fc31a461d819a03fa30dc5f50679171e05880ab0b8e012c00e460f89d2139c1b4460d83e602fa305c70d0ccd165608e843881bf037c3484591804a0d3a290c04d01ae0da2283c2ab1ac1141667d83c3176d140e043839a8a03139c6b2801d02da075a27fc40907e61df2260c4db09de062422ec6cf07bf1c4c32040bf819a040205dc0bb002602fa1cac087073909361ca8cff049a33c21cac395075a0eac5dc43959a3a0f0c5d642eb82d211ea126c3b307562e8a121c4e901ae0f7a118c087073d06de26183310b8903f606680fc836b1a240cec6d70da9064e0198d6f0039052627184c709f104e608e8286821706d40e181b682130a5422781050261037e3878620800b001465540d3806604da049c60b0ca200360fa850d043200ec1024005800a2c6c10f800c80ef16542ec8590801b32b465780051636321c1be8077001a32541d5852306860d3c348860d0dce1a4c30786f10a96148429a855f130501de0128c86801b003419f8c86801b321c03b800d073d017635c87190c6d00360068ca9195e034c03b800516360df4049868f0c161a6c1ce8d9b193a0e241da89bd08aa116c2108487085604844df805d007200f4377405d800a32bc03b8b1b06fa024c347860b0d36366c1c483c70d221834310869d191e01741b3814700a6018410c8c1a80bb001458d8a851506323c230836707ba1ae402880530c3a075c60d863703b208640ae8060801b32bc0698077000a2c6c1be80930d221834310868f0c161abc34d8a83021611d423e8d7f194e155c2148425001a0524084839d1b3632741c4805d076e32b202ec491137a130425f84b910d227144e081e10be613b46c086d101be186c02e863b02b9042e03b839e81a7113c224844317b232a465381130215024e1a884490886365c1cf4077800a2c6c657801b010e2e2c0108c87067e0df403b813906a2064c0858ca880ef32b4349860f0c521a3c30586db0d36196c0028b1b190e0df419f8087171600840488c3d033a07dc03b801b195e367c29280930462327462c8d9b1b15024e01083bd01c6027a002cc87195e024c282800505d632a4224819301a60d2c347860b0cb6090c5c58085049a30f2121c0930a0a32bc1758ca9089200140c980d306961a3c305865b04863254126809118790bae65780930aae329c2828503000a006c1758c950122021c085847d187a2e2c21c819d005211741ca8c9d07720de41a58cad0d26152430786f10a710e566578557194e11f4282850107320f1c1e98c8f06de0d441ac82ed0d1d0bae17583ab19590bae00282431716021461e8caf01a604e4347860b0cb6093665780930ab231642838503000a01dc00d8cad048208c2121ccaf0126156462c85070a0a140c280800500ee006c1d680d3027232b4347860b0cb6090c61e8245046308c41758288848700a46be8469049a31da0c9c3c107523672085c43b08863662049ccad000a01dc6578c87067e367c06981390d1e1a4c305860f0db6042c31486f1192a02440438c3d171607dc2928029048a027c284853901b2142c2a48093191e0e0c64e4139867e0d2c21d81388217042c2918005190e367c19f80770036005c65786a30db60e541e38427191e142c1b78509032607dc1218c3d18ee16b4042853b049a2e2a213c38306c9090e0fb81f9187a11a462c410b8a4600146438d9f067e01dc6578c9d06f215240c985390476090c30586a302160e541c28d928487001400986e50c61042e65785230a9200146438d9f06f2064c29c823b067e01dc00d801700261a8c3578397072a11d41e38369021610dc21d834b1b121a42085c45d190e0cfc5428ca71b06110c213810b1b45064e19f807700361bb4378860b0c1e1a8c3498397069611d421d84431b2103ae03f822e800b064c6578031195a0074075854b0476040c643833f195a090c5c5825504a2)) (q (ReplayFast.packedGroup 6 0x95c119822912de0c4463d49638c0a36aa0b7c16d02de3572380c99d0be2266c2fe898503da09cc13688bb122a03346f2885b03de02c407c87011b96015403483410fce105c36885470c76058413381450412258a6f2c99d04da245413988bb133607b44c285fd0be207c425683410d9e1b641ef868b1baa372c6f28d4303860c44192896f134208cc58d4dd5819a07c404a8dd51bcf25bc6e082330bc20984183820b02ea37126f2c0cd133a266c2fe80f91b9601a46a184170622151c6e0896e8a0302b4280477782ce1dda6f1c16d02de0072380c1f109221254380477786321dda309c14502c1143e28786129bc305b409981b09b2336440b14ddf8a76377631686f49ba705c46e94ddb846625ba6ecc02901451c0638081b29baf08cc38a81cd163537560b383110319374e11987151ba317841834db382ce1dde2cd82f48e2f07b430084f088d71b8434141f1930a11ac38b81f109c626746d9830b1ba21ddc2ff826d122a0cc419580b1019a26844b780f90a5a166c3f38dcb00aa079430d86850d0618ec37085b70922127c4cb817303ae06bc0a1812102b5374613a899c9b6b03040de8db48e2f2674235899b1b8e374419887169ba326844cd899d130a12ac13a877703da17f46d9830b068209b436c89150d16372c30d4dcf89e236440b04d9f89f235e60b38491097606344cb863f0d8211ea235c99d08d61c5e13689148e0f08e4130447b8b420e3423d446b861617c442d8d9f133611ac30281f31b661c1c27d84910c1a372c02a8d790fcd1c1e2f88d9f133611ac30281f30e0e1c5a6e5c0cd1b951c5e6cf899b0be2104c4c4898510b611ac30281f3065a25bc3f3871709f1372e0fd8dca9b9b0cf43f881609b970b0434e820904c2099c11a85e51b93358c15e471782ce131425d898f132e049c1c685a119561c5c23d4d9f933a367c6e3c3fd1309367e2f8899d08d60cb44b7885b1b3e17fc0b381df1b660c2c1a086cd0db219dc3458d43019a0b0434e820904c2099c11685e505e209e415c45f18be22672235c46b0671123e2d3848e88d711ac4ce4dc5815e02a400e4dc386ae15c40a5846488d7216c4d0846b1336261425785f303c236cc18583fd0a5a0d0436786d90dc21a2c2db859b12de186c13a87770466033413082090d3911ae4ce846b0bb60ce419b85f11b83033438ac23304c911ae4ce833908d631642f8446b9342216c19b846b0be309d43bb446b930a138c6d9830b03e6105420989890be2265c0be85a7019a08cc13281d704c20c242f2804f041204e408a836508d6055a2f8c52d0be212dc0b48599071a16dc38a847a9b7f18ec0ae47178d8218fa323c6470e2d36f61f2840107d60fec3bb898912f201a40f980cf020136ee0b585a105e90ade14082b68efb03343be470d8e1a0d026dcc14702c11c5633f87149b6f0d7c1f085e508e136d617a822d04c936ce4ce8273117536c6344819d09e136be06682649b57132438d4da3836a0d026cfc4ad1309367604380bc9b37063422e8340891b168c2464d998c121a3a6c0c1f309f135e60ed84c50976263c4cb812702d2058c0c583df0c7133c620a8c5983e613f23f8c63d0d111c6e0f884f88847108c23c47198a8e0992389c273133901be066806e8e230954318470f8d4a1a52386c5b70dc21b3a383c49109f1193631a864c8e0305cc4cb46138c26193237ec01700d51bee2cc82ea8df3034413046f78022006409f46e7812a03f22e3c0330b8d1b5e26d8d808983078426046cb859e35e2363c4e319e10ec61d983b08ca30f0c328468d804a1b9a2c8cc590fe113be19f859081d7149c07542eb89ba0baa084c02b02110d6630185c0845f07dc117434189b613ba13fc34106b1081e0fa8206840b07d410241f983f209fa1a7c33f069d0d2e19f834a86a70cfc1a9435b86820d6a1aec34106b910961a2842488f7137423d43cf89c20f3a325c68d0c951a2e346868a8cfb1a3433e46758d1a19d20e0c6d70381191636b86448d531b5c354467f8dae1b1a317c6d70c5d18f636b863c801f19fc007462d8cfe18b2312c67f0c49184e36586128c571b2c31546e38df61be235bc7070d6d19ae383866a8d771c1c35d46a18e0e1a82370c7130e211b0e38986c28d6b1c4c35a46698e2619a230bc7190c2d1b0638c86c08d731c6435c46a78e321a9a33bc7190ced19b638c866c8dbf1bdc37e46658e021992356c70f0d591b6e38686da8c131c3430446af8e1a1aba2eac71b0ba9142636f85088dbb1b7428446db8db61422327c6e30a1119363708508838319340e0464b8c9e0702324c64b0381185e32481c0801f185c00746138c26003a304c609001d19060f084db09de1b3c389864102ce062c388859b0b6a1b3438c8677052a0bca23cc4dd08f1118e26f846288c3137c230446589be11921e6c4e107990f4627083d09a930fec6a4439386860e4a1cbc343072d0e461a1839088530d1421444ed89b613b2681c1ed1a05365e1128b7c828313940a04bb1844a2ec26c3c33f1b0d05260f88148884f01242134d6d806e35b21f1c4e907c51226272848887c313a41f0447389ce11ca238c4e708e111be273846e88d7139c235446d89ce11b227cc4e309f1123e272848e89171394245448d89ca123227bc4e309ed13ee27184fa9b07139c6c14d9382ba3646368863b8e0e) (q (ReplayFast.packedGroup 6 0x106456149d3946e0dac4e9838894f700bc1148201047635cc56c4a1b957201ec0148ad509ce13a45368d1114360e1c1138c1b01b2027c11d8d6c943728845368ab9143628dc1ae83c91586087c01e836f09c613a420c80d91bf9288627384e914da34445584a1b805e089c50bc04700e117062248adc8acb2b7401485e30bba138c272844913ee1a5436f8c9d08aa285c50d849709321594510888b0ab2155c2e0832f0d9229ea64ec4e709ca38fa4e9c4e309d237f406c841c8e27152c70b46c982220a22362ce030e260d4a33ec4e509d2140a325c4e309ce27441f989d28ab7155c3198d8488f332742c3403f8ab2188419f8295021204142b4856703b605a42ad81f904fa128c23c8319028a1b1436486710cfa192c6f4803f1b6539460a381e70be6364c2764e4f8092183a726c98110a612644bf4e4b875a0d4a724c4e509d2031e04883a0818b031406386089c8f139c27285949c8b0bdc19949f787820d4a319c6330ad127ce27384e513e6125c4fb412d8c5204b2721c46b0b69390656a8a3706fa2a9a71fc113087138ee27384e51c7538f6088869a9c77044c2194e3980920d8a71bc46506ee161a71ac5a702fa0c1a70bc5231c2d156e2ad859b03f138ce02983669b43087c6d044898b461222718c47713d538be03d83b3013d0d762858377007a0d72716c2ab0421081e28682068c3318643274e2b85560a1a332c08f01220c1a239c57708e509de10282770cca19525d6c47d175938a62fd833d1c4f38842c14e25803602e2711c3ab0a4614ea710c68b0e1500fe0fa807d007e003a70fc3510c321a6270ec6351b0d386e6b382048a73149429c4e09805a382270cc015003602da70bc3531c2b36a429c462380be188c28e4e138aa61472708c6e50a3935ce2d58d728ebf0b2c3af4dfd804a0d4406f805e8e131c240ae48af9bfa22ba69bc44f1a6d383e2c081028c4f038430486270135383601e815900c1382e03c809e9c03198428e451f9c02147a704c06d002e02da703c3d31ae109fe285827e8a4f11f4118439780fe149c1cb4e05859624824b8c31112e1380e03c80a2909f213c189885c9c0315ec1714dff822604f24aec95d05961f626fec2c905961ea26fdc31f0c3537e633686809ab700746878d5a9bef176c27e4df587862fc26f9c56d028e11926f8c17d0b4e122a065c6030b1d032606480cb003937be2638ded8c0e1c6a58dc32d1635052e2b8814b05511b8e257818c88c7051c2b684628da714b43d745558da21b4c38286e30b0e174c2aa467589e237a433a86d8832702140c94deb810a02f2692c2cf1a4937a616781450ade0aa26f3c1670632166c3244de58a222412239c15508e5373e2b685829a4b05146e74cf58d460ec467a83c31a49045e08d811703ad376e6918bbf075a342a44ac4ab095a125444a4dd58fa614b43e745319baa14c440e4dd58a6614bc4034bbb9776341a446c4ab095a12944464dcf8bf2372e0f38dce9b8f14bc296893c9b7b079418f85f505a60cf26d5c17103ad367e0b883068c2701643094d918a8e035c1f04989829626220cdc19b1add192633b82f48c8705c45af461781aa083c13340dd885611ba06dc16703ba03740c380db01c2192431d815a81bb190c31f863b0c2e03740ad42078076081a4c7c547131d35e602c8160991f04940ed818a8cf719ec0c54b738bbe15dc5b9848a97db00bc03649a184c208dc6b142818502343a0b6c16d026606ba4cdc14b133526760aa84709337137c2b8827b054e175633a85d48e1b17cc38649979a1e099a4c7c0d704cd26262b882a6930b090c541871892f3006409b496f8ac604ac60849158bb2176c45d467b8c8a19ea05ac0330169190625786408dbb198436e485b8412098c13085e510b522ee104826710b7074415e47e78856360a38cc0d70e311c9e1a78725813e1c4e31686988be319843484103933a040c13988bb0be2266c6de89848be3371c081445d839a04020f8c1e1024e364464741038be207c408180b108b9040e08181f10be207bc30e4687822204f20f8c1f108bb2454136899c83e326742f8898503e2216c0818273117611744cd81f30c0a13ec30684c500d2263c09d89790fce0d1c0938bec88bb17c413988bb0bfe1a1c4c2885b03be12b41a0845d1ba91a1e2f8885b03be040c07e8985133a17fc30e81f3133612b41a082730d0e22ec18880cd1bb63792380c1f30c0a13f20f8c85b13420c944d08985133a040c0f8852d19b11a1e0ef86d90d160cf41398dcb117516de35d86d08b3f1914344459d8bc21c52287c6b90d9a13c20dfc20f05020072091c19d0681040e380899d0be207c4389826d11762454091885b03be040a091c0cd03e6138c05880f91bca08d46ae816d1ade06b2081c5f1133a033413689150e021c4c45d89850826262420a897903e6138c0f8885b0206379c04a885b133a09b448a85ff03e60c4409181bf134218146cf41bf8622166c25b85b70c8e3752091c99d03e214b44d08d790b89040e066826d122a17fc2a287270e4a03e46e587e700aa36ac6f2822d046608d44b78d5d02ce0c444cb8103067a06fc06280c70d0a1a04343863b0cee1b8c0ad82f50aaa048c2ce859f0a1d37961128260932f13840b38311067a1a2435481c1079e050c1c681d7132e05ec0bb8d5c9b5709b448a81f10a96) (ReplayFast.packedGroup 6 0xbbc2eac26d17350bbe5a18cd9198e33a45f2857d0056113c1a8868f1ace2cd417781f9998e2d0c5f2802b19d2113c1a886950dbe1a3c3058a990a7e080c554828b18c6156414a810503f104be2f085db0b7e2d0c0978551042e1754450c927155230dc5e5829d1225175609785e10bb616fc1398551915a0c7c44f412f99b22cd44548cc70afa33a45a18be50056113c1a8868f166a359c2a8812f05df2d4c614412f96862f946748cc7153214fc101825b1552312c14588a118c60bbc097457d86fa0dbc5a38b2c825f0a542ac844f0056355c2be85d5025d1bae2a980008dcb0f9460f8379071224c22bfc04906c90006286800084fb158c489400186f2147437286eb1ace18d4000834e83f3355c0fc827d0ad215fc2b7812f0b361752554c5e104b62aa418382ab02320a1a59ac21f1669306e5ca8b7115c62ba25cdc3230636267a5bec213198e1ba45718b2c966317842ed85bf149d2b8e2868ae2949f2cc44ac4093949e024c3474b53801a08145968041168f332c213c3d9084d2d0e01b8200967707bc07c4b358c222cb24eac10513a92cc618f8912924f2564189892695c7293c570c03b1c361a3a55eccd9044608a465f8c23164e14341be85f189de17c46d04ab5955a09241238bb8955b2e6c1258cd89553178412d830285170aac716801905152a8e5518249047a313a551ccd90482311a051c0290145156e223855a8daf00ac36b4aa18756385a371c1e10dc5184e0f1861292df12d44b74641862e190254fc32b1ba511ee0b5847a952f17e4365420d82a20832103c219040d194630286c6867f0cfc328468d867e1a32075c1f701d52a263008d42800f04840034a878386073407f4a7b88fa0e7a4cec577133929ce2b782a694d708cc71a4a69810a0204132417382e6122a532c40508060fbc3c444718bca139c0a98471009b01340eb420d841a0af21e6c0c307ea0f321baca6b14ca29a41bb837494cb29ac5328b3506e62cea535ca7314d229ac1ba4a7394ca2cc2535ca6906fe33aa1bac37519f929a61bd8a68840b14341024a6986fa0dc468c437586fe0dd46774a6594ca2d4c1b78b4294cb0de41b68b4694c313a406781d694b707940ae4a5794ae0efc1d58cce94af330c1d78cbc91171e8c094888a94a70c34188885694970244261839e948f021411c4a3d8bb617842de4a2b8c06162a4ebcabf1c9229da4eac55904f9143e2fc81e70a1e118a4e9c36f1afd27462818ab8939f105c56149c7845201c24dcc233163523962228ac690df0fac47247f1954e113c56e472f80463832389c29b1c1d1b5e2228e4a825f00ac1a8868f0c16041413e8de9025d1a7e1138b7c8c97359c30f450983ee08f407544c18bd20754133445f8c4a1a7a1e5c43d075238c21a1ca5f000f0d0c4fb8ac70686142422f80070795117e0d380350bc6177427184e50e26134c2df8255017a005c30743cb89ce13a41b08ab0800f179c1a185dd0b1614240d3849115aa0d543898727000e117c56e8ad909822b0c1e585490afe276a260c4e309d2105a1e5cad915aa138c27284e91586152443989cb13b2275c0b483cb0dad001e00384e309ce139427489d510de271c4e789d10bf205a432584c08e4f0dbc5534713834e0e141c380f30a6b386434d4509800e29121a1c5e30bba16f41a180070a121cbc29a87130e4d1cbe5238a4b0b562932396c24f04c91c9e5728ae30b622a72389c7130b5616bc525853515351c4e5238ae10b5a2a5c29ac255034a0ce228dc287061114261a1800715aa178c0e785350a3614245238ae104aa09442a58a97060e26e4186899e8a3717a40ea84e51456152c525825104c9142628d854b149619f464e85088a37138c272851a8de70b4c2e0c15d0a7b1fc419e45358bba2b542f385350b1a14f42a58ae515121604136895a8a7b14f427184e51456146e28d8a2c8a7b2b845718a870a96160451745358bd207546b682668a3712543334509957a11dc5654343800e2b542f185dd09ce13942748a3d0b8229945308a670b7a16ac2818a570686148c1d7872d13fa11dc52d859514a215642848da70a69106636e851a827f14342858a2081c7006c09f409d803604da003c0071c9200262f481d504c9001e0718a5f013a2b5401489f715522a8c0148009000e2a8420c85230766092c6c686ed0db6155c555409d813a2b62051c0e106fa1c9a04eca5f15aa0274051843b157e2aac1d9854b0496385a051cabf0766148c03d824b1b1a1bcc31589d30145027656a80e314be27dc389824b14a62ad404e83450aae152c55083c3088625241a9872f0d1e1a4c36d8da70a4a14f453985ad049e2a42529cad50a460ecc529862d0dea3632529c3b300f6138c27280a30302133a389ca5304961c4a529c52315711c4e0718a5f08762b544fb8713156a2a841a2854b07863854328471388762b5455383b30e2513460c085a909a1293e1be84ee94370d3c1bc8ac293ef114c71d49d3830204ea29ac54b0a69038e0718a5e8b83139c274850d0a16293c6888a528acb2b742c08a84813b139c274850d0a1629ac6888aac80af015c04e441989ce13a4286850b14d2344454f40e3954e179c2ee858b15a22b5427184e900520f042e089f70d1e1a6434982ed0c5a369c56e85650b022ae45428a1b14f628dc10c803b13a639046fe80d901c6)))) (q (q (ReplayFast.packedGroup 6 0x97413a831d0ee20a9442642078a9e192c2a881ff045234bc103825d922e09dc13a831d0ee2213406681ef04ba03e2103c5510452192c0ff827704ea0c7c3ae80cd040d192e67385db0bca192c4ac89130abe162c4ab464b998a154411181ff0a9e335c13a864b0ee214ac31a8b9d078624fa325cce70bb61794296890d0abe162c6e3463584ba291a2a8c551049609243188b9c8aa32d0c31a855104e6293a31acce7198a2f8c015844f0c6a2a846688547072a2e741e1893a8c6b09cc456852d114915f60498d3c8a5703341304207863e0c943ae8b03107207bc12e81008127081c049852b0bc2176c2df85e50bb616342a5857d0c5718ac16a82d3103518ae08182dd0fc915f62be82130bca176c2c682410492092c2a58c7f18de2e0c61d825b183208ac135862b0c6a1e4403480f313ba0de463946358a66157c502462b933e1dd429980f3000231ca2bec5e50bb616342a5857d043a186648085d585ba1eda2bec2410492152c61d825b1832085c578455d863e2562295c54b0bb617842f285bf0b1a25644ab8b310a961066489828b8abe0b5463f4207840e024c2ed85e10b7e17542f285db0b1a17846748c7d0b02087413e81ff02060a3c14d8c6317ca04443648287041a2e8a13ec26d1201081e04985db0bca1634103833b195909de332831f061a24a2103cce918fa1604097c10305a61f42049c093025e09dc124824b04261784111822903fe081c13e841905160974294cb9907562e5220cc2490496106455a83b7172910664938085017202f4152c0cd03de040213ec12f0426024c13b8223045207fc10385e10bb616fc124824b183609f412e8abc840f17842ed85bf0482092412582a50832081c329852907562e645238c448a530a9460d8a4716162b8c6094419876e09f2152cc43148e2e5213ec2490a96281c394872b130614ac61286eb054909de2a587210e4624ec10985e10bb6088c1148b310b7e244c4ac8529054a09f420c828b04ed10662a5893b0e461c842f085db0b7e256429482a504fa194c13b42a59992307c2ae855f0a1a106213ec529075630845928cd50a1a0df42ae86dd1b4109de294854b0e421c8c13e83b70dca2c8c286803b01ce09da13ecb271846336c01d850d0aba18641024093812604bc2f085db0b7e084c1608223045207fc13e82a5051609742be824717362dd45d48aed04de0bba2beccc70cbe2df2284c3ad173d0a9610985e1054a2e6c2a9826f19fe2d541778c30854b07fc1098cc70dd22df45968cd907721be45cf427d8452088c10982c104fa081c1528247047a2e6c1378509148e2dd45d482ef15d9142660a8c4d05de2c3a152c213198e1ba4596857d0a1a192c5a9427d8452084c16085531736331c3748b2d01ce0bba103caa3148e2ad204dc0850171024e09782130bc2176c111822903fe16fc13e8b310aa6242428488a1051609740498b3d169a2bb41d68654812707fc111822904fa2cc42a989090a12178410985db0b7e228412e828b1622024c68a8ba919ee0a4c14e802101c201ec6338bf71abe044415282070d36195c0c0862b0135024e01d809306fa0ab4149829d165e0eb45c08b6d1abe04441528207027a195c21d86350d192cbe1098bb318d22ffc0708d5f1bfa0b7c2b1856112b52c4648b82750eba2c0e06680f9064a07bc41c49238386073407c42ad9a2a34a41d68bc884bb17842f48927010a02f405c825d02e203d415648a19a622d5467f803b06fa1be45dc80fd01c21dc43ae85631bf91be645089268a1317842ed85bf0cca248c581865316221be42848b2f075a3454149829d18ce1b245fb4b2f97920a4c14e8b810d922db237ccb6305260a7458986c915fd194e1ea8a830df20e72284ca4715322c442848c5305260a7461c86c917991426284865300192c466948293053a31a43648bfe960734c4149829d18d61b246004923927e0c5c49149098bc2176c2df85e9186230dc615865512120a2c61783ad07522dd461a8927010a02f412e817103420ab61828dab055a2aa608a8286924f0c1c6cf8179017924263328293053a305c3648bca8ccb245c18989088cab24fc18f890c84fb17842ed85bf03fe08a410982c1198e1ba46748b7d165a0df401d865519b2154c073895904fa37f232ac655189619941458cd3075a2e7c450c085017203641774665948e2a0c32fcb9f075a334a32acb5305de195406c80e10cbe2e7c07580b9010e334a325c2ef1ace09bc70842ef804a0df401d800d0c96017a145c5e107aa19941ce41f983de06b2097c5e10bb616fc097855303f20a2c10b88a1076e0bbc1248959124e16b45548c2c914309a449d42ef876e0ef41d28b9505de32f2145caf1115107e609785530bc2176c2df81f90516085c5cd85e10bb616fc5a188a08517175445441f98aa62d0c6638ce917ca0de4015844f03f20d4461486910a1a085c700412f8bc2176c2df812f0a960a2c12485511276256449382170b5a2aa461683c30c622dda145c12f0a9617842ed85bf0516092c1208af1042e087c5888c2316062dc46098031010a36b2588c25b0c621bc2578c8df0a66240a145c54b127622a410b821f0516307c61183ab0786308454c8b7085172d0c554828b0402244c0188b2f15e20a545884b3586de2e5a54cc3d507290bbe2a38394825f17842ed85bf025e) (ReplayFast.packedGroup 6 0x39c5b0865f15d508063b6830b0bf6079419e86850e0a244c100820712aa0a845e380e116c10a862f085db0c5d081e0f281e88403244c32f85888147028c020854f0002024c185820701b2199410081ff05421ef428d82d51972322c6508b8f0ac2195228dc2d50a350a8606c854f05420b5c65c8c8b194215842a68b8f0cab00a41e1833f0d3218b47178e0b1932195461f454d85ae153c28dc51b19410a862f285db0b1a153c3758c8b1942146c5c783c3121908061008631006e00c415080cd01f207642a682d717b604940f4875c8ccb17942ed858d0a9e22840ff87d10bca176c2c6810305a6322c650851b171e0f0c49e451b81e6146a2a6c2730f4d081e2f285db0b1a1ca437286651916081c2a68b8e8ccb0b5c35442078bca176c2c68729040e32e22a6c27507861d8a074c1a90275028e07480930146088c11481ff0df215ec3b740e98126010400080a3044608a40ff86f90af603a42a6854f0cca1aa244fc08504c119962a3857b05820c2c2f282e304ea079419e86850c7619ac332829f04f20afc0a1815c8ccb048409481250cca34ac3a0872108b503a62f280e90dc91be605181ff0452088c2ed85e50df2162c3b7c5e501d11d760f781f3108d1d266c984f08e470d5c23246f98bb617942c587288d5309d439a40a3840200c400a80110c6217942a882e11246194c0e281ef0666028c15f84690a550a86139889e80030104049830b0a96000435487cf0a9617942ed858d12ae244c39186f90bb6152c39185e10bca17ec0f2833d0d0a18ec33587050eba2c84150822504f20ae448f856f0b051be602a822b0406152c3e785e10bb617ec0f2833d0d0a1a2433586710e0a06746f4891f0df215842af894912b216f424884c509da255237cc2a104f2373c6ca89508d5322a410e80048c5f15842af8949084e2562000c0410a9600043e7453f83da07a2000c04101261064114863503fe088c2f2800101d31ba437c400185820c2c2a58913083208a431a89570bf6079419e86890d5218bc342866b0c76088c10985e10bb614fc3b6854712861d2400080e90ebb15842af81631292256409285bd09962122074c0c315de2cfc151802901ca04a455083ce80031db42a389430186025432f80e916122cfc1f680008e93030c2a580e700b20f444988355070d01060208d3c8e470b5c3e746eb82060b743de465f8bc2176c2af865f12b11b9613a875c840f17842ed85610abe199410386568ccb09d43b240a38bc2096c71683088083010405185e50bb616343a48956840f16f426580ba840b087410f8b1e81470104049830b0bc2176c16082050452028c10380fd07ca194c0ec81ef03e60ce44aa85bd0c022a242488da28afb074407c420781260104051820503fe088c31a86e9012506d668181b5151107a63008db11511028e31a89570eda081411482230426244c160830b0bc2176c0f485fb067a151c3448943033a028c103857d0abe1584278895912922554213c4c50b79081e31a8957040a08a411182131226196c51e86e50abe2562102c913168622a41008217043e00440188b63160e081c57f40a387da039c59e8001160d010604985db0bca154c332858d0ede028c01882010426089403486eb11561444391842701e60b546498b91191a32ec60e80410052158470f8204915724cc3e882d3191a328c1b784271925028e2f285db0b1a1dbc36e80fd115608ac49185db0bca16342f08547019a096c10480f90d3a07bc6468b1f1722310419980790612028c1438d5300360e72455c2011142004c2898511113e228c16a8411172209741ce8d528dbb00d4388851b845617842ed820904b61b742de81ab0666146c05e48a184e622aa3b8c54708391dbe2f285db0b1a1ca43a4c0050e57160469f472984ea1dba391cca30b0234c228dc01b0106146a36ec25b0bc217a42ed85e5066a0ce40b8819f0dba097a390c4c708391bae08185111215199604984190452088c2f286650c6a1bac37cc52b019a03e417181c503de391415f46eb8aa617842ed85470afa09d43ae876f0abe158432b87650b7a131425f8763073210741264665812610640ff82230c6a1994374c5e90a5603345238085017a067c6d58d6305c5199620c82290446084c2a986650b520ce40d586e504ea1d742af876e8dcb345461b8d3116c6350457183a9153234a236ecaa9061119962f085db0cae197e2de865b835602ea32bc2750ee118d62ed85e50b1518ae10f865a8afb345461b8bc916c6085c07082ee8833176c2f282778b160ba2103c2951c5a2c4a049c0930afa081c13b82490bb617942c68c7b04da18aa13bc0930afa081c13b428b88f213c213bc5db0bc217942df858d04ee25644ab8657083109de2f285db0b1a1784145865f0c6a0cec13a891704ee32e43b8831d053a0a4c4268bdb18b6367c088825b046e3574115465f8bb617942c6828b0caf16b419d8cb8851731ec145895b05aa245a145c52d1b8e0a2c486465587aa35c2329c0cd01f1192e13a8762814b15bc2c340a1814a000c05040df804a037a31ac2731159154613a82730e91097613988a4840f17842ed85bf0aa2084c111822903fe081c125824904822e746628c2716563124012803b04d618d466b83b706f6037e02f80df09dd081e2f085db0b7e15440ff82290c962cc410385ad122e)) (q (ReplayFast.packedGroup 6 0x2dde16e82d50fb12dbe18e8b55031f167c0c74865896e128c4fc418783be0c745aa859f030d21664328859062225b2432c31d061a2192184c309066d020e06784168103020c04081d696d712b446d445d8f3e04ac3f141c383861172363c1f30d8d2d3616e8b4c8c8f166425181690c8d25fe255849712fd2d8e2568d9a8e1315b40a387090b0d2d8609388b68de300d403a46ef8dde1bc2493c1450ade249a276c4a909d911e6551856d08f12d560ef831d06792d4e0f583f509e12af62538abc967b049408149bf83ca17ec6fd84b1063e2cf434185cf0dc226fa140c125063a0a025a6c1470ada07942fd83250c361e2434286bb0e0a38da140c1db067a1a14344863b0c8a0a02323c18b0c8e26fa5a3c05d08c52d16255893a8d9f17cc09286ce968712b449d4b3d85ba36f42af8e269663072c0a04b2f82762f82367c4af09db076c27686d10d9e18ec1ef828185020572284ccd30a12331a592c2d30b812c8620a80690c192c7e6568c8707862e2a2e0c1e50b812c4e10482df0db91706092831d0b812c4610482df04552c3616e8e04814b0b34052428b851624c22e5c369070d16266058df516d516162c485cb0b09250e0f6831d12852c262e789be960f0b4c0814b03865e16fa578c3c517492bbe6958cfb06de345a575c12910552b8e0a387888b671c1437085b2840f0b7410345b38abe16ca35ac4b1068e04a42b186b502b92af618f81b48f7b17cc6e546b785ba0b543de44518d0a1adc22846b588a21ad431c4ab585a60c6c1034aa98c0207942558da31b792a8e2fc84f09513055415f445f9512117c42c4a89824a049c4c6445f8252222202fc45f00bd16ce2d985cf0b052996092888a949f070c24549dd84d61cea4d6c4af064a06d24d0cbf117f60dbc604496f828a29ca4a1c4ad1285256e30089439b462a2233ac5f903ce19d236ac5fd09e10a8636a82a08cc71444331493384da1ff2483c41318b122a62b782cf0b0d228e3008dca8a7b0794092831d0a7a057a3bcc2d30596241a2d8cd5317222e141d58b868b5b16c42d68cb48e170eac1a946dd82aa0af2361c4030ed5198e2fb86ca8c83349c5e283ad1a2518be0ef83250c3518ae69e8bbd078634222a8c0f90e1603f215cc6c30d0506e608b843682b704940ad416383e637da0afc1630372057a140c1bb0315028e38d8551115209c43b640998be61902049c36501aa0982000c62b0002026404985db0bca00c4112858d000a1a7405185e51af60af4140862f05711436136850d08d118ae3088000840b17ec3c440018132000404986dd040908fe16e8900840b081411585db0bca1634104825b0d3a08fa286c26b05861de211fc933172208fc620427d9726092c65d42058e36036418588a30bb617942c6827d04da1434102825b0c56092c5738b6f171e2e1433182ee840b1c6c32981f307ca0814499c24b04822de2451c0fd0e3608ac1c488a29217242c0818961059e1f92485c90b05ae0b1c3f7490b935a0b1440d46dd81321b7404948ad9aaa328c2a58ca091471dbc1ba80530a8e0d922eac2d3117111c6473847111f5143613485d4840b32dc102850c8c5732dc58f8c8d0c560bbc60e489f8daa2c3213ec26904f91e3665b8b1f06fa323204cc56101311e260f28dcc8edf09b44514747810e02e238dc26d1265158611486108a6709b413488d48a3b05f4184450d8bc2176c47d88df151218040f68689033a0d0424884ab0b7a240a238c3e911bd109e05c820181a2227a006c50d001a35a428e41e98bf6079410041498f121e341f4878281d30cf471085868133024c2ed85e50132162c3b782e8813322b404980010bb617940f4858b04d61dd43c7878301d205243a380bb013217842ed842681d31e2c3ba873b08e204ec074871a81331e4404c85330abe2f22238c561025230320f4c47103d20e1c1ec841c88e30e240f442a196b22d1459c40a3839a028c13041e983d222b404980010bb6179415081f30ca61c442c5876e854324cc111854711460a843ae4281850207444d042818bd217940eb8281057d11a613587748543151c2ed85e508e20d940e281c70032098423482bf0541228e135877a9143266444b8a1912de28b20f4c90b012600044568419044607a40ff80fd0a8e14ac4508085114524a60f3892883d30c2c0f449298ade05142fc892883d30b04135877b0f1a07b40f4854714c924ce13582690ead24a627886d1124f18ec338870514e6057414a85828c3f187c02f490b8a8e105a484cd2b0a9634b2238c54708e122b613680009157104c306476f83fe088c3b748a3882e02f407e48a1819a151c3d3c1ef082e04023aec41b06e91c2e0f984168df3176c2f285928dd717bc2af85828dd3004c00b80708ccb011c02282be8cbf17e432ac1e709e118be0a682888a9b194409d447186ca0d8400b80d508e21c1c17d82608a37176c2f282a18b160b8a145c273114508066f48df90679048e16687be81cf105430640e58e061c2c336868b055206e419e40a385f6023438340418bf20a2a000c0a300020104049830b0bc2176c2f2891301ca16344ab82d50bf632e4645855f054225644aa85bd03da2a2449d84910d120edc09140e58146024c000863505d2088c11481ff0f9e255c160830b01ca1ba407e865307ca07cc103895481cb244c3b6820101ca) (q (ReplayFast.packedGroup 6 0x240a0dbc1b711be0e7c186824d1192094458d47ef92c20b4c3f74c2b849e1582605cc0b089e34fa5d6c0690f6d120e241830496df15cc1b4457b8af60ba256fc2511b112b2623e84d2957711f422b4ab394d202e2544ca69017902de05580b694f7181c6154a738c06307c2df4a63819a099a237c57308dd29862bb8a888dd71bac688461b8062285a010c0210c35120e241839e94b30f4c6164a55985e1c641cd4a4981160f5c1cd4a3989060e624e3c20904cd161e2b685868eb709cc13a875a909f219c427498b88b629ec22b415582aa15dc6ca82bf12ef082417448cd83de06c20f5c3ff03d516de1be8dfc862f0c5c2db41b981ae06e2438c837062208cc466481b8aea164a3fdc7fb160e20223fdc2d505ba1f6a282cc87194e11145ec43bd8a0a0ef41db8ba48e4b0b6440d46eb9b063582358cde303591aae6b7802f02791a96292853a8c4721e44f884af13d9186e070862289df1c9427745b38bea0b5430d86850b661a0a32ec7b71066049445c45b7858e09ec2b7859b0b6e1c0c37545b78cda19dc53945398252079c0ae44f783de02c40d9417782f605da26dc1f309ed11ae2da846b1779123e092898a884b21c44bb81250ff5102e1698b6e87c31bb429c43938eaa100447d417782ee007204ec01301390d3e2cf833c869705f4247427f819e0f82071c08f073d02de00980e2810f00c44e3401f8c0e3082001caa515b616dc5698003159e0ed4224834b0d221ab456b84e109b60edc2a4840a80072b4c2db84e109b6000c1dc802907260d3a001cad315b616dc26c8a430006110c3878425003e009401586b10d4a197434a827f06960edc1d18a63156628e455d81a714c2021c1ca801d021a02da001cadb0b6e2b4c521849100060edc1d18a488007138426d80030726361a001c4e109b6000c1a583938d221ab41c9400389c2136c00183938816152456b400389c2137435586ad1ad61a441a7800307262b2452a852714b12b2621d8449159e2b145d68ab694c3138426f803900920d6c559470f88860d44387842494932b7c5248abb0a4e2b22212c4dd09be155c21245b7954a0de456943dd81e2298205bc02d04620f74043848503ae03c405b439189c21374291839084ff138426f827e88cb1b542db8464986b17f41a0495b83da256a618c5750bd515ae2b585e50552080c1334c2f81220e7a616c05306c930ae2b9858c984f00547124c2585fa08e233dc1670cf61dda611cd71073a03441324a85950a075a610c5730b15078e0f18d78983f177c5154c1d8c0616f24cdc2c313351b161e186c48a7b0b4c29e43619c66099c2a38360980b181c27c4bb3803a343c02382668eb31d6413a89008dcb1b9448947658eca09d4135894892d31dbc3b08275126124963c7826b12ad0c3e187890f061a2492187c31b061e25a23b2c78b04da1d922c3c5110b0d2e8618d832312f511a6136846897130c7c2fa8e431b792d5e26585c4967f175c2ef858a89fb181c27e4b37931a09d43b94623807a152c10f850b06ee188a589c1a7180925be2ba8b12859f0b3c4b74b018c0e33c236ec5770db9190e197864287b300ac55043a787b20d92126c24d074e0edc1de83a5174121de58082db10ed236646c8b37076e0ef45c24b3797120f0c64248d9994632341dc8b9089f707cc27d487785b22022437c015003201c2245c26908e10e9e24583a7077233da245cba907462eca1f7c86f1a92122c1f789e490df35244ff848b9a920fe41f38a108397072c2454487811e121c0bf486b90ee21aa238c47111b20ff4437481985b62062435c86b10e60fac43448d991ba0fcc46c4ae795ce0df45c2435388920d4a4ddc9bb1385277e4f789ed07e6277a580c7af05ba2382177c21905dd2be659b8af315f2110c5804b37966e113c2228b56966f2cfc2238b36980b00cc2298d8a8ad3155c2b44b2791920c4441948d1919e23541f588d0939327244e04b2390620c4446343f187e223624e5c3e91395220e4418b2b16460de4593488391060dfc1be8cbe910733141bd8cd6848b00ac2278d56813f149412280791bbe027a43bc88307f60fc443b488390fe0f9c44149d9893227aa091cb0d02461f42219c117086527264e489d897e730142218bf293770fcc4dd4c1b99c2160466e40fb838a074407d4c19846605c41958306982f03742694b6387aa0e62539ca7303760bca351c4bf0b7907ae0f58b6287631a8c67a83b1078a0f0467b45858abe16146de4b63812e2d8a2c2ce210b09302671086ea82bf01640af4c01838a13e25fdcc6f18fa0eac63846478652191a5b7c12516dd063e0ed8125065212dc0c78dbc97ef0fb4508447386aa11ca584cb090dd52a8e0f58aa2928718044a144798bf211e25f8c35f1339047608e843697c712ec2de473d97c60b4c16a873c97c7040c16e873680db00b40364bdb83be0c740744a978aa62a5a5e6cc7d0a9631ea5e5cde70d012f262ff833c978f08a411282bc977b17ec19e4a6599b2152c66b4909875a2fda445ca65111503a62fd80e88a9f24242a9854f1a79224e256849511252e8e66e8cc106fa2ca25cdcb4f19f60df46954b9383de02c407c4b8780360a225c0cd81082d15f60e2857c96fb0a4462f4b7998fe2f5414a8c5494cb2994095881490cf0c3418e831f10cd1e7e0f281df03da1e7a2e0c1470b81) (ReplayFast.packedGroup 6 0xcc4501830d09ca27e40b585a1045a0bd433b88050d0236f2379c4910bc617742de8b5a88ef11dc54844d9864e178c0e78c1904662c6c5ad41c189c62b044c08e470de626cc0e089eb1405070618684e309ca27e40b585a109ce27d42f484d9100a051c0f28dbd0d121a040e086771b691bce19385e3039e0c14196832b16b51266080877e87e707540e981c9039e2a1201dc03b14410c9e24c81211582138c27289eb0cce27c458c8601100625fc56089f3028e13a419389e707e62ad2193c1e7064e1bca4f8c4e304da24e2249cac109c6139424989f91406126c4f649eb892227ea249c9eb094e124c4fe49eb93e2125c4f54937828e1d2224ccac1092207240e78937035e126441f826d10fd126624881cf039224dc0d784e515822e9424c8a5f16622c725d2ca5f0922073c0e48937035e2b04271887d163a04944024b5b9582138c272887b140627e4251887c90f72d24440849710f524de52f8491126e27ec4bf84e309ca2b043338e4715aa152c5aaca7f052a2b92401c80b092e200a5a4c499095e27f24bfcac109c613944bf898693f7178c2ee85bc926f24dc27284e913a124de5638ac109ca11dc4fd826d126d2cc60928802963b2b0427184e51c992c6649b8497127d276658c84a913b12c6643d849310f12b0658c8ac115712c661d48aa695c700ec01e8a2095831394274850315b20f1452241b989d206e22c2c2d70b0913ee25d84fa8dfb004c37e49958bea12dc04b840a833f12ac4ad407584a6067c03a497f92fe260424f89948d73051c379405182d21ae2026c05100990d6660f835892870ff44a14a87815a07e252dc42b01ba12fc5984a57857218ba214c10708511bfe2d185be81cb12d450140a58bf60294166856f01c9159e2b382450dfe0fec70e41c5897213e40e280dc945b0b546048dfa933f0b444a148a3828e228a37dc49f0df5249e1968dd68b0f17dc2c346a38b461a8a2e0c5fb0b811376042899e8007000c560403f89ba00fa163c2c7124d27261f789c88b830b742e0440b83ca102a512c2d517b526fe16b89be85030b4c14046cf86521b3a102c2dd040907a616581e8814b17ec052492985ae24a235cc4a3191d19460148e028ba707cc32843d18aea0b821abc3570d4e1ae41e885d30e451d8e093812910a511862a3839c86a310241fe8762825b00ac083812d06a110be18f8880823f047c13a82730ea101c623080708833106421749c786ee32024cfc2531849264e58c836f163925c61b8837d1921160e2b782cd0b050ab61568bb519f20ecc5d5496d94ae334c66383a919c51d260f387488c9b274c285864c92c307bc0588652924b051c52d48a1819a271a44ec2dd0c5d167e1928c8f0b3e36f237dc38d0df5062e0ef8169031516d62cc85f50b690f8607583ab0d660f821b6caef06da0de468d478f98721e3a442cddb110a33cc1d98ba4911f134c1a58336910b0eac1e18bae90e32ce45a483ab16b511166018d0d181a111469a48678b1a213e2ef85be85630ac4108481d8bca098a3facd331a0e110c69d47ef81ae351a3a5c74b11b91e8614888388f1f213c433897080bb12d443e404980ba0122395c8df04da2292038c72b11bd012602480708f1717d429e4775982e135a324c6810b9e19223a5c829135a238a386c495095a12944424071806201c20f0c4af03c21c3239dc6e9073913f60f984fc8e671d6c481472b84ea1d3a394c0a30dd7000453141f18dd607c220cc273083107c60f887748dd709cc13a874a8cf709c43c8460f88be1e8409587e4885f10bc3db45ed9bc607bc0eb80ff014e358a283c575019511be4c7839c88c309cc1388782885f09c439d44198e6609d43db43a1829e11ba13bc72b1a7901761d0827700ba10645d687e505a2001220cc3a104ee017420c8004885b07cc07f441980d201dc11fc2d9047d0e861c1854e84ef0e0c2a78277044a017402483a10dba263c1b443a18742017448580048743017403b435f8fde0b2c16187e484ef00c44b041f184e222e20ecc75904e609c43c741b7924a09b4394405d809200c4114805d00d5047e3c5827111d5017611484191ac20ac402e82771b5d01761148611083208a412d8383019a35dc30780ff03e607bc6b082b1058200c40248055046a356c02e8d110dd6044c216842f07420ba41268a2b0b16134c2a785ed114227bc43f81f1100d01760188049083208a412d8d5b0a0e0e0c6bb860f150e30ac6be822d019a03fc0f981ef03b235840db82b106aa01541af811f0842044c16082e91456162c2a785ed10b221c402e87e5103a1fd45e58b5480bb01744cc8a2d024a19ec5f285ab17cd017602e8993144a0494257867a80bb051c0b0805d08c121c63d08ae3111d047e11682290582047c09082e9027628ac2c584550bda1244139885910e2227444b87a11ca2223a438c67b133e0a0440e467b8cf625b44db86cf0fe9183e024860f019a00c41c180f10102075c00e811b02ea1bac4c282510e3106de11484191ac20ac4018838300921844174877d160228ac2c585db1ab636bc6e08c2b10e229940db8bac90e321c461cc325109d29966a58a64836f08a416088b9036e23ec48186cf1065106606682290832099a13bc5db04ed30de2b9857705c92586024806a836f08a430883831172006c00a8049063a20cc6f181b7063e))))) (q (q (q (ReplayFast.packedGroup 6 0x87c006425f82220072122c24504be1cdc095873084bf049c0948742848b1ce43b981250e89088608a81568433000413341f7822a00ea0fac01b132d075e0ba801c83ab04a41698601063a13b20bcc23702f2374413241d388ce11fc240803f000e0e9a0e7c04f009600ea0e4c1c9039e301c2248bee839f10f421f8bf883932fcc608415b83be0b4c0ad404d8076378c0304007800e01320cdc0070bd9064e00386aa8307001c2194081800e02020b6c007186104fe003819a825b001c6d54117800e064a084c007022d01fe003825e80f3001c2e34061800e35d202bc0071add00fe00385ea8077001c0eb402783be0c441a78caa801f014c1288035010a026c05e80f501da10442808d108013225443d4007868600fc553802b00120f9456a802714361a6434a86930c421b7c6d380070716392433e803b089e0184007403b80122b9452689d70a923692007c00f0a262b6453a8da51489003e00483e5154e00ac56a802714361a44330813f0076003c28c85670a9215641954007957200241f28aa700562b540138a1b0d221ab401f803b000e154c10b8a2114da0f2420680d9176100fe01f8aa7004e361c56e4027954e00241dc8026807f1a44330803b00122b5409f8e128013002401dc4e909ce001c1b58e3915621c9c56a4009800e00ec561838315622b540048ac706862b74553844313a61a6434a86210dbe0182004c03b000e2b0c56a838315622a9c02a800f00122b4427184e709ca10844fb8e4715ba297c53e802b089e274c02b85590d1e1a6434a82450c16188436f8581007e27540848d25028a076c5118b4702c10186553844f00560484007800915a2138c27284211b0a15a422b84d080af2a9c7238add00c229f201dc4e309d2273a013ca4509ca13a41d189d0800f001c00785dd0bce163c081856515a9001e00381d50bd201fa010c2510c61001e5538ad5004e00ec0038ad503a617742f38e470b160b9415f8203146e291456c80211441001e1a18007001e139c274805714da1fc422b8d11070e25d202bc34300ae28da01dc7110bc617742df800915a2138c27284cd09a6001c27384e50076165422b403b830210ec27284e90a060d0c56a800f14fa28dc5538ad9157204141be83ab0699003e01d800f07c217a40ea82bc80770f84096800f0bba179c56a858b14da2884111871105ca0aac0038a5f007628c45aa8021147d015e56a821904f1009e1be8a36801f00ec00780271c8e2a02013c057152a003c0b68343004e060c0e48ad5000e2b3453b8a3b15562edc1a2810703ee01e45718d990d1907261f080070452184453b8aab176e08ec3628ae482db2b5402b800f09d229345728395064d015e54a800f000e07240e78221035a2b5402b8342825b080c26040578442392411683e1000e275c5268057147608a43088bb704762b942a5816c80af060c013807b159a041c1a283e1000e2b8c02b822314de07d4123862680af2b8c013807b159a041c1a28aab176e0eb4346837d0d1e1a6409686090c5a015c38e400f86860a7419f8a41044229c40fb800e84430f842f481d504a218c403fc22304cd003e27284e7000e08842ca8343053a0cfc5208a93020e155c1a28ad5027e11dc32783f31466008c571800f00fe19f454843f389ca139c00382210b2a0d0c14e8a93088e155c1a28ad5151a19347278a8e867f13942738007044216541a1829d1526111c2ab834515aa04fc1f98a7103ee11dc36d868f151a0cfc54d44778a4a2a6a1f9c343053a2a3427284e707c2001c110859506860a747248a9100f6009c5498ad50dae0eb43498da707e628cc11486110476363c54d43f395aa0df457186910cc21a3c27284e707c2001c110859506860a745498107068a2b5409f860903ea29b4155821f0a3d088601d8a79053a294201dc03b05260a440038a6680772a5401d81d503a607240e7822115090f8601d83f2844317a40ea8221057b30ac132422184420d0a13ccaa7027e2b84472868c84432b5414a827914760884109822314de2d54555854b06fa0032110cad5027e0a5413c8711155629345aa837d078617c2008c01112f100ee2f481d515aa001c1a1829b052e088453687f114422a7439681d30bce2aac1b789d30d32189401d8d97178e184201dc2c107c200ec51d42218582179c0e98203057a17742c98d5880c30a5469b403b8442008c030872f00750f865458a6702b228ea1ecc2d105a61eb21a6c02b026218a41a6432b89ce139453f859515950c9e5558abf14ee152c12083e08383144428a883482db2aac57283d9157d05ae0f286b88013178c0b585dd0922170c0b58009064e2b0424881c9039e1394274887b13e625fc27b81b10242200c0f3814702da057431d86850da236f438b89e707ea1e120b5c009064e2b040ea81c909ca13a418586f3066227cc0f6860102d627840e0833d0d12067440181470f1214fc5a9805507ca12620e0c3270de60cc40b6c97f09ca2b0400482d3100505ae19386f306622b0427284e30cce0c9c379832b06622b040048497136a168427489e70c0225fc4f98493092215144cd89a70bd207540e481cf04ca185c12981af02da04d46ad400980121bcc2718ac1130213644d9830d038213944fc84910392073c27481b31526140c23b40098de6138c56084d913662604193800909c6) (ReplayFast.packedGroup 6 0xafc12d803e848f003c04d80bd85c201da04dc23b001e021400680010136185c05e853306660ba417b8d9506ce0a8205ec00f0476021404d80010e52028c07e81f504d200342088d71076216e42dd8343007d021611d8085006a02f20ffc2691b2235c4126409b8476028c07e826905ce164404d85b10a6610446b841f5801a08ec19c41d18c0605b20acc049070904fe22581c881e307242278bc280eb10ec21b8444801f08ec007811101e201dc234823b000209940688075047600d405c4111800236ba03ac23b00e903c611d800f0446031e0008262813703c4125878c811300d404d4075836e0b54172400f801e022403a80c70446082411d800d065e291c1a240c7847600341978a83131e031c01a81d1075a132420e40c7800207d411c407583fe01d4006823b066a0bf417d8237001e091c044823b0002099c0e38997131e0e0c2348427018e06bc08887650e420f82088c1290ac63032063c00d0352044c0e88173018d01d6006823b066a003c04482230412082c12c834d00ea00d41a24075846e003417b8469003a04fc03a811104f901d6006813f047601d40d581090a0a09e2044c1ff0476003c378800d06660bdc0008159049208a40448344849308ec000815904ce265c00c898f001a0ce4115824905c605542908387054225a2124ca2b16de0e1c3ae896882b3088c1048344822309b414a8c5d04962dfa007c00d04760334088800f02b20cbc5238b3a82b307fc11d800114c6088c104815900ee1a74172415984760004544400f847603340078111844a0862007c0cd001a08ec19c81ef066a08dc59d82a5006a00040d581a50222298c111820b003a042400784591c66092413581c915f2056428243458a1a0b92177c5bb007d0b965c5824b19590af64848bfe84df2d9c5b683ab16d109b65b2824b17b909ae15082bc84930a84499424784d609b43c841e983d22fd457e837117f907a60f4837d06de2bd20f4caf306ee2fa20d0c4ff034107461d882ee83430ffc0a441159816342a088c2391aca0bec01d406f952e19d2006c23b001a04440d0806f022a07441f183a70a65074611d81110c610686088800d0c36045411d8111001a14cc0518883054229641a780f5009d01be0188001132e099c00c806e822b045411d81110e510456088800d0a66186c11d81110c6209241238ba915da0df45e24111822a044411d83f3001a0684112898f000215fc531840d12d20dbc172824b19c9068608881a1068a0e2c11541a1822a044400682230452263c1f183a7034203342a841a1801a1dba08ac111022a0cec1a24115848e0924088822304522ea45e283c906fa2bb2088c23b000200d453480b9047600045318203044608941048111174601dc006837518fa31ec2a589a313b607a43fe4111806a08ec0008a6914c6082c00e8225022208ec0008daf148e05d40668a69006a003415083611aca00ec07a81ef1b3a0742088c23b000236bc523803514d2298c105801d02ea088c1048225019a00345d085a516be16fc08881150c06068401d837504de03d445644278476026a0d8c1b116511036665824b172d0fce663824b172904c6319813085cb0b945ce43e185de11bc12643a7874e092c5ce837d17290e9e672837d198d0dd6136890a8343082c6f1825914d2082415281ef0a0223340d085790f4e08f6279803e83a31964616837481e32b9c5c7400d847603c43188611001903c61d3823d01e208ec11580310dde0d1400081d0874f03c411e823b045601a41cac035084d090660d8c76847b08a4006823b045203c401a8001048208f215bc22907110906531809a801b03c41b583c907c60e541f0824b19ca0034663423d81e20dac11e83a707e60adc0068c490482339211ec23d049230546288b0f001a31321f9cb2d04822c2a15bcc430482331a0e8c34d0113099c4cb81d101120adc11c43e3965a092c57443e1973a00345ca43c98492091c5768bc516ea00345d443ad849a0bbe13582ee874f304c1208c28872b2dc41258c2886bf35c444240f181e20d7c111838b068903c6078871a871708241a64345868a09241238b9086bf00d4078823b06bd0e0e13689dc86bf00045594269847609a439543459706092c63e43438aee08866888386836305645f040f181e208ec110834308221bbc6b8834503620d3e11d834f04962e745ca8b9915d2087c1d5872a869f2cb46728cc7173e334c10f83ad0e550d1611d80f104420d0c20886ef1ae2088c104834518fa0d36136835e868b092c5ce8b9517062e642a583ab100e0b2c4d24343819a03c407e842d044a01246c8848b155906c611d81b084430d0c0798220868718c401a806900020a9454440f1847603c40d8c2250c2103c611d80f1044209241238bbe825b180c2df404f806a03340008a691b5e02f411c81b1009e04b2110c0011b5e003e007838681e3091c12480cd01e22ee421680fd044a01246c8848a81e3033411d80350712365c078800114d22ecc6d78d63148e05d401d41b18422378c6b1803a8343033410581170412096c04280bd1bc6140401d81b11c6608841f18483150506560d0819500750cfe06680ad02e2190c09681bf039e3594110432b888a1d92177c26d0f0509be1908872801b003413782ee864f25dc17142e5966a2e5215ec26d139909e622c8764801b)) (q (ReplayFast.packedGroup 6 0xb36240838a80bb111c02e8a02851f040c166895e851b0a3414d828f17a10a365f3828d18c910be190842e8927205416a87de87670ecc4b88992890700340974435887610d4282444d8f2a0b2c41d444b8ebe1cd221cc5ad197616bc659442f86461e9220cccbf199a0eac66c43f796ee129c081415982b2112a1d9cc8b138e2c5a1c9c39307660f041e18cb287672e441df8b8c87530a4c14e8bce87430ea41d083bf09250ea66468cb30752326a059c0b3015637221d0cc89075e320a1c9cc8d19120f145c242af848e134a155c2ab055e22ba1bfc74d04ea23521bdc39309d10de65cd837b16b20de459c437b86fe0dec68443058756347a13fc27f100d0b2602b8d44855f0b4c1d042ab85a20b6416487d484ff14bc40541d780ee0af20e4c303060a08dc0eb4197861a0c7c4da41739be205ca0acc31f063a21d209fc40117ed03c660f803e817b0fac505406b825604a43cd406580ca214c192898680cb0c74217404d8346065c01d402187f2266200ac021002a18440168a1715bd011e12882608043008400a80f302b1008600a802d00d6011c021802104c100561c2804d002a00bc50b80f1017901361c28077017a019413f838501ee03bc00a802f05c2013415780f18c6a298a05ec015005e13b431a8384810f03c40e4844d027d0126303881a80630ba417086070aea162a00ac015017a0e1200ac015070a01244ce857500ee18d416082ab0cca00c4308808704fe005420880ef04ca308c44284e485570aac53143a185861eaa1c2c2e9057900561c2801500ed0e1600a82bd85f20012137c26f057a0ecc1e18bea802b005417482c1083207c4051811f025200c4273858907410056174801508b6115c1c286070972308421c438584fe1bf4024898b09dd0d0e1688342827b015c09e434385b21f6a0fbc1690b3d046608c81f682e705cc19b427f86860124241850d11b20ba41fb83850c6a09fa1fbc6fd07ee0e721a1c049070a0d0c17244fb8fbe0b6445b44f78ff225d4092886c89332aec22d43f7809236421fac3f507ed0fc61f888de87eb13fc3c183f513c90e4e1c983ff07fa1d5a1ecc3ef09f50cd6227897c85cb0b941ec849880ff35dc03f42f9866a10cc17c421182da0842241c04906860e1412684f684ff09fc241451d87f60f9c47345198c0e107228bc71915061fba289c61905b61c92286c049070a0d0c27b43a1809218d4276850d070a019407b80ef1ab6139408483a08a1b1ba44378bb287ef1e044f183f713fd140649d8351127113961f2805500e2019407b80ef082a08d400e810908ae111427244fb9376270221ec43d1a6913de46784f384e6270a277c7ef083913b637e80151765139e01884e68383070444d8517106513a646f874f08122372273cbb11b11005600a8ba684bb097449d44e593da27a44518800872f03ac30a8396875b0c6c1d644e384a6291a26dc4ad169113662fd858289a30944378408984a202220bcc0d102f1133e30284fa85ef0bdc1278b870471132601284ee891717dc2aa44698f5e0b4c45a43bd888e11a444343b9877a342c5df83b91a590ed61da848a83ff076c0ff44c182ce323a24cc2d90fb111066b182ba87771324260409992e602644e0413f888204fc68243b589320ed41dd8c8c899b21dc3a544c985b22062260c8fd05ba1ed2172c3d911650816172853f040a2012235c5ef08d512a616a82d31029129e16987fe8933328c64283bf193d0c26127830885cf0b9c404449792ba0b0c16987ea892b11a444c84b1110d124e1d58c96891732cc64483b7193d0e2e1c5895b11a5120e39d824c8903209c19288d688ff31ec10f8b1488ef11dc529831d12d511de529886288d312cc25b8a1c88cf171437f84ce813327144d7809910d103c65e180f119520722223c4eb111a111a225c851064a25ea223c623094e12a4440412f8d6e04ba219c2dd160d109e07b80ef00750e9e1d683a687a30f4448b440d863e16ca1d3c3a71221023e047839a87e7029c056801c87c724fc1f0c3250a7d0f46192883887931f4c1928794875b0c7c18e884c874f245c4d688388717235c46984af104d0e0e18d832310b90dd624a84ad105d0d16255834486e70c1c0ba8287060505de6b1801d0076046415f40e382ee038a1b6c3d10b150d9e38689d8869f0d3c41484a510550d3e2548b6a869b23d42508830868b12dc418434395de0db467683731a110cd616882db02050ace02b810908ad055e1598156862f14a41d98d5085fb331c596837d19c90bee5308c2d13390be63d482d50f710bbe2b9815685cf202c3f983170fd90b964048a010f7a2822064c0c9167509f62bb82e2849309244cc427992c60cd2046c08d047109b601d826b9ac60b82134c3a91a45099e37c8a628497029c2804249902e049444b42478b4e14720ffc1250c8d05fe22f860f1025020604d808102fd06be0f781ae83eb16e42d18399076103fe2dc82ee813703d4076803a810b105426d404b8bbe0be415d400f84c609940258210801b003c38d800d04760442027c98f08390036007823b0e5208ec00780a3019a09a400681ef009e2cec04d80fe809f08ec00780a3001a07bc0278728801b003411d800f0146021402481ff04d21ca404dc61b08220d7a006c08503ea003c11d80a3001a15f404d82470c0615d419982f705fa) (q (ReplayFast.packedGroup 6 0x236523808d03590cd606a8d908633160c174430d861a2bac410430d824a2d8210ec42b097237c210dc59d16f5078623f821d04362caa083c10710c20c34429410786220c744b340a1889e35fa04fc59b0632078203dc3310b8a2d5c1e58cad190e32bc04f807b163e069c14e8bd9089e2cda03dccaf190e0cc411d807b1716069c14e833517b101ee2d4818100f632545258107187901ee03d8e231bba376204fcc87195a08ec2d4818101b202c458f8b8b014200a4316809f0dea30f471184ee87530ea45be8bde87970cc41e5869d0c06219a1e5c50707950c161828d38879707f417c43b3892612a416e8102874f07bc0588082827332bc6438ca702722f621c7c3a1076626f21c1c6970b79041e3288ddd0d49031608380230a160bb435785210db60d74214838f018a0f3a1b6c58306da0ba2177c923058f05bc00a4161890238aa09cc02b0ab504c609c8df1050904166388c7518f20f2c63740f182d2108a037c16d05dd01a63ca8001020a04c4425806905be0b3a034c161108e21240348741081201ba034c0f100d204140b0800114c6080c104858a80d30414163883d00d22c44037c44d00de21340b08847107e0e0c0cf42c7858e20e2167c57511750b1e0b0884700de21342f9884908061954103c6d90d1636f2098c1610b420b740b0884700de0e9c103406f80de041640f8273109101be07885391096169c0b088470c0201bc21d85a903ce1c5c36886710e0a140441d81451a4a0b1c26c82cf0e92008c2ac81050261140600088a10a0114e62d38603184221140788539107615d416f858c8a73058442386010e2e14fc49b86d10ce21e844c4406f80de1402078c1610b4101be0b08847108601bc2c48161108e21242fe86550da218ec139881f02c2211c0008a63041220ec22681450a7220e2037c161109200042d08273103e03c45318203041201ba078c5a702c2211c0f388490bfa13c4139881f0c0601a4368867100020334588883b028a15ac07841e3828e078a0b0c50110920584139881e82c307942d68845028e00045908a63041220f4101883b089a15c40a586730d7a18f439181611082015445545ad8b5a212c303857300022cfc01f45ad8b5a20f4424827504e61d04590881e8b5b212428888490bee000413a82730e82207c531820304121b2c41d45a785a620e22d0c847107e0ff4424459f80c600522cac01501f9164e00a81008a9b069c069446992c61532229c4531bfd0d0e1a1846889f30dbc08743c187822eea0b1c16314c50f061e08af11a150f061e083bf177d071625c842b038a13e42ef8a4e8b2324c43b08409125d162e3ca8847107619d442541dd83ba025c0c441cf839e0ac22a0cb3f183914c64a485111295148e298854112550eb629183ac875f0ebc67945898b1220f2010c58b07f600822c5c9810806260a2c4c403109101be0068849109620ec3ca806f108d150649883fd125d14c629883f907f62552298c939080624ea13fc53104fd13762f084dd1b5d0fbe1f788930a81160e11181fd0dd515fe24c8c2e86130c2419c45798822172a2b4c1ef0ca5159e535878e8acb154c5314555844618c22a9c5db0bc216fa1f4ca0d07d22862272c5a50c0a16fa1f5c3eb063a139229dc5fb120217f447e40478446011a242c5a502590f4618e890e83f303540fc43ad8a7636a46c34383875a0e0a145c00d051509a61df826887070e0c1e8408f890a023a2a4c78f062d14262ec884e862f0c5c2844083810603f22a2c027118d020e04180f88a8737142be45418942289a299c25104c50e0e19083828a5f14fc4a342af855e0cda274c96302750d163a9827511ed0a4e1a284e9106d0026149800910fa226424f88908a532ca410f8cdc89d312b447f44db89d2040a21ec43d023d0fbe4498896821f0fbc087429389b60a4a040c0f501010cfe053833e8a4315042a186da84430884115451f8cae2562286cde303650e9e1d3838306420e9a282c64b1275140642482750e810d461a8850088031dac13a895487ff0034487435188020d441ff876c88031dac200895489ff0034372421984120862189c9870626259a277ca4b192913b609b801b088109061208103051b0a345bc429d995e31dc14e8bd889d30b743cb428382320a0a149c8650525116e3ad867b120504ce29a8079826601e222ac23507e9064e0c981ac86df01a400a4227844e00521b1c6051b010d865a08b4b06de2cca049c719012503561b080d501ae0d8a049cc2d01250a4e50184a114510a461498ce1181a0a4463643f59a1e09821ecc20300dd0a4e149829d052a3182149cbd305262f82089c45b08aa044c34d437f83e6194a138c37f04e209cc3bd41f98e3230bc3f740c9924603240fc410f93920f641fe89ca81a7034c086c535021a043c04d43eb92ca0c4442841a1861a209209fc3f5034204fa15fce3d0d36043415f40c9826604d406441498c6a343c132413f827e1e1c1f5814889cf17ec2f985fd145d1396186885e869b0dd41a644a79702106a243c75104ea23aa218c5a30861120600c8e2c88933794481443f887e12d425988e2887f20dc2588828887b1fd421e8449087d10f621e8d0c877b0ef4311411b8236121a143c119050d10fe21f8d00876f040c16e87dc874b22c41888820851f0a3c16a82c313510e2e1db83a51979) (ReplayFast.packedGroup 6 0x30d436c868b067a0b4c45b40d590560c7445b40a5812a1652046c02f001a252413988a6805f07f40f480a501aa00bc07e836f001a1bac4a48947125a0824201808d0a7d00be0fe802f014a160c0838209001a252404688ac820f03341da826081ab0294306822502c502960528107058205c2052c0d503d200bc2c1816d08260034375894900d2077c4968941040608245e480a512361a1435d8dc314f6251206ac1e90b060f9406a810702e3082413383b282db0f941b78b210b0603540b68077051d041e006808d92360b2c3e3402f83d200bc1b78b210b060a941f2808d01ab0034297408d80ee0eca017c6eb041600bc08380cd044a2cec10080d50a2e09e43d3402f820e07bc066802f02e20234130417183de0334017810703d208241418583051a0ffa0b7c1ef02de03cc0c9410783de07a40668171020e082c0b98179005e2a1c00e81191a9a07242ef85830b1e09020b9c107041607bc066832f041e2cec15280a70356137410083f3021205cc1cf82150822160c11042158b06082406a838f0542125a107c225020f07bc0668a6304c217942ed8237078a041c28d858d076600120f4c30b03d2159410a41e9861e07a41858179041e085610a831b0646264210ac94d063e243a107c1ef019a0ad43218b3b023235720f4c1e906420f420f4c069063621520e5c3b100d505de1e1806a820f018c0338176805f04f4017803301f1031618a84c08047079c0a3856d0bee1b542328dcb0da21b3401e87050d4e051c2b681e708ca143c2fb8dcf08f224dc6e585570046031430f405f86ba00f402f40a5923602dc052894a81bb037421581ca81cb1f4428887ce816f14c4496406d8b6201ae07280b701ca0004035820f059e003407287c51232083c000806d03d224ec083806914c6076c10182cb17921a14338814b126a29ec49c82151aaa0f8a107c00d01ca1f14000806b127a07a449d8a630406082448c820f0cc62c84495407186622d5a009c01300e1081616e8bbc832f0cb4539414384f60c540b381db024a05141628143054e173c1798dbf0cf1050e13d83150cde19a414f4107820e02de0358583016d041e185806b001a07a4036810702ea01a418e890c8133216c10483cb14c501b603b81e9019a01ac1028b2112c601b410f8b930efa2a7c02a806702de109c0a1809910b608d46b1409992c6065c3fd87890131087e035800d12761f1449e892b0dd6144410182090d962462102c1e900d6081400088a1041d0816066806b00f62e4c3be8a9f00aa05bc21383e502861fec0cb8204841f0034000893b0f8a246449c893d07b2298a0f4c0e5016d05b6104822a81cb07f4035409985ce1f6a038c01b08a901ae0eb857b07e205b4038801504ba083c035809903d204ec26b80e510fa21e422387630625039626b821f06260ef422380e483d309cc403406b86da05b4038825d041e084c00a80cd03e62c04455834306fe30b416480a905e20e7412d83610f361fdc03581e886c313cc006805b03d2227c1b0839708ea135410f887f110221e428a849b16b90db60b683f504b9083e00a800d12c20db204cc071002a09741fa86351b5e033438a82f1020e10242ca83e50afa084c1278ba305c202642ba820f0af21dd408943f5801a0db6139893a868701c400a80cd03e637bc1a180f884bb01c400a80cd001a22945c9825d06fe0d0e31a82f1876a36ba12ec071002a033400688a517260d0c3a5416d87ea0fc4038800d04ba36bc1168015019a180c4938b930686041c1b688df0f5e20a446185ff03b6059c19e86810cee0bd4178859702da22f413d88b486db249c00a80cd1726041c6d7836d0813093c0f0436d8c060db21fac63507e3281413988e080d7060410f880100d61f6a10fc125024e25f210bc125063a2c9429e853f037601541f286e7030d08563018c208427084c00a8217043e0854619421796b2085c58243e9844605821ebc5910d861db21e4c963082d0c062308dae837f03341198261037e08240578015124505d6066823304ca17840ba421b865a13920fdc2330602073410d4175846605e4183817503f6007410583f486070c0c46840bd817a277a1e2c58304550ed601a82511bd50cfe22488d68627303c10f8afa860714741f8402782ce009c1e2818685d7089400a42e5821a3512166cd210756342215fc2550cb509fe13f8dd4856b07bc19f40f1893a03c2082c6050209092e16f8014840307bc12541dd885e0f220cbc197062504ce0f984b9180904162d18be28187030c0b4838d03ba18fc35386c1079e174417540bd87d20ff405e40df8b060b8205cc2e5059902de006850481670d94236406d8bfe17d4503400b86fa037c00584c8808b00b43a3404380da38240218045032901e603c8631006602e40598223040102ce03c800500ee120a03cc1fd04aa01e429a81a70b8a0b84155840908b501e61288255006604cc1eb82f90166041405b80791c7a13b2082c0330bbe142415a83030a6a069c0c88199015601e42048b73027a37fc52a8105076a065c4c340b38266094440e80b3057d0f5e0998076816f00cc34380b7088104ce1eb813307ae0ba42ba825104aa00cc15f81a7033237841fa43d7806604ec6ff81a708790ed61d083b507ae0e72204c43918fe31e42d58c7c879708d412d85e503f637220d6c0cd0b25)))) (q (q (ReplayFast.packedGroup 6 0x27400885a906720034034836b01b2016405a8bed012e2ba206dc0f9001a0d4407c84ff001a036c18e831f00d2042e009816c81b703e408582c10a7d0346051800105c6086410481550aee034413180db007d045e00686a90f9d042e006840081f3028c00088a1022e0b8c00080a31142045c00681230009039608b80a30002228417180010146228408b800d01ca2c3400240e5822e000453180a31142003407c836f044e1f0c0728123196e09fc03540f9822e00343e980f9012a05dc3e8856f0f9e00046d7822d0146298c1058203019a2284091817904020a943e483e5029619cc336819d0e06161c3e18b210f9a07b408541798fa601a40ee81df0c5e1a1434486810ce2191433b814b05521ddc3e481bb0f82063437184b509461f343e3821d0f9503e606680010146228400680f9167603f409181f300d20f941f087cc822f028c2c1807680af015c08b8d5d01f105de0068001014622845318177124201dc11180a282ef000405188a1001a1efc16e8583000905c613a891e82df1a74002416d801a147a053c0a709ed053618b806a827f0c64002413985320a5c60640fb9b8a03ea012c40f004904de122827502fd04d62628963022500b625c802c823f117c597404183ce17e427886d10d7637cc31d856d1b720ddc02041118c061a8a086c86b07f60f9c5078a13101a2d3450a410b89ce13c2064c0b1019104060a6854281ff1f9429687e881cf1eec36987b681bb26746c181d3023a06e417d40db85fe08e205bc31d17a9025e04b806a8147075c17480a3002a18c407e865303e6075c375811104b22cec2be806b00da02dc1c384111a3a0da41588a2b0ee902de051801501fa1bac14582a114b22212053c0a7016e1e6206ac2c30f7d032e16d82dd0f7502f60f78de107e6042c09a850c816f049c09587d8814f049c0948850814b25b40354043808601aa041c3a5063a068203dc7a305aa1e5a001c00301b501b61e0806a807b097c2204013807a004c03d8000807b00f403680130106230445d403d80da004c01e80758c060e0a01ec0a5002601b434e803d034a029a01ec69d014a0cbc009807b00da00f44b18285016e1c645238074816f107409f8ca518ae2f5c14a84fe814f0e4c03540a58b8a01b603680b7014a029c01e80bd006a309c0448d0f0aa6099205bc4c3149602b638c8398814b004c03d406d802601ec0098083007a258c0528603122a107438c8a4b011201b2052c03d0106029c4b187710026142405288bb083a032c38c8a4b148e01b6006812300d9029e05381a303520cc426584c3007a258c20e81b90655029e0d5832f0662130c4c283990179013e1eb8591080a101c4aa401392c600f400980830446013a009c013056e020a009c083044608a41bc806b007a25a4009846f066209342a98532814b16945814083810600f40514083866201ec53982e8807b020c01e85c5147a0cbc2718dae8107029401e80ed014e02b40f781810356069c26184cb032a35946b181830b52037c28480cb0d3a0a7409c403d807a15a2026c88500d500f601e804d0352132c052801501de05ba026c1ef009a353c0d982c716750136198832f009a1c6403aca830395013603a83c9014900f601e804d00eb0dbc2b4404d8996130c05281ef12c6020c00a806700c603bc3588331009a035400d85b90b760034035800101fe01bc03a80b70c55035620b8d6503f102f6126806a814b07bc30e80cd014e07bc2c981010162357408c864300c602b40cd8d970e0d02860668078808702f4052403d85de06ba016c1c50bb2175c06e4025947208f2001caa500062b5c56783bf00d5000e55280e700062b6c0168a35004a010c52e80d5021a1c3c0508ac50d1e11f41768503007a0f4c5574043946a0094021810d86fa2b4a021cadb0e1e2c4c562402d81ce000c079802d06d6010a06acadb15ae297455b802b089e0352016c0e715b600b4221844f158a2c4c52e402d95ae000c0738adb005a2974015870f01aa2b142938ab6805b00b40d3810d026d035606a83db0e15039e5218ad702ee2a9201ec4e109be00f41b8835a81ab0eac1c840bd84d20ebc68540a5860a341a046c2cd0c81016e08f802f814a0234017801501aa016c2a388ab017a05c40668015172605b416c80e7000905ce139885881cf0ba4170860303a2119c2d1830b06ce256a05ec71907ca09442ca405b814a00bc046801501aa016c07380bd011a00bc00a80d5014a016c07380cd172605c40b98889131a267c4f7417384e603520b8c2731431016e02d83e50c1a043a02dc0cd1726016c20b81c3137205b416c82731432216429f416d90221f7c3ce899f1001016e06685510c1a09cc02d416389220d8a02dc0cd172604ec11d8813139a22244c6845f13de016c18e8af317c20d241298aff04ca2a8454c8af6814b0234066802f002a2e4c06a80a506fe025413988131112287c4c6818f13dd029604680cd005e00545c980d5077a09cc05241079022123c44340a59026222450f8a19131a0b641f085f508160f9405240d5811a00bc47587b1019a17fc00a8b931056041c474837f11b6025406a88ed096e102c45b40d5802a18340668b9306fe0b9404a80d5105623ac2ff87b1061a22dc5f082d3030e0cb40b388c4820f236c06680151726035441587b103ca23ac2ff83fd095a) (ReplayFast.packedGroup 6 0x37400288fb01ba02d407488ea816b028c06e86010f6e079406480d711e202d446f805b12b60d0418586d914e61a2c4818dbd117103c606e80e98f6e22e40ea8abd10660396009890281bb17543db40c1818201da06bc8b901ba181c06b40dd91721edc47d860105a6005410b83a71065035e3db8def0ba604cc6c08833120623dc24881f681a32aa445c40b589d60f9405a8470819303443db80c111f6028c00a82c11a0606d4368830b0c762494064865c8183005416087b703ca2c0445580dd11be239c47880c101ae23aa060c8d50f6e051c46f805b11ce0c0c0728833024e057431b863906ae0f7c06081bd031202542a840e58f6e004c48186b51171037600a88ab11ce237c30381f3058213f425380d701ba0b8206bc6071bde1b1c06b883314ae240a06bc6071bde1b1c09988331206034e37d88f681a3016c46f40cb817a0b3205fcbc10786343205ec54b00d30034000403f836231da000c0bd12aa00fc06580bf12a2000430280d08003244c00080d3025e01a405f89510f9e00fc4ab8959067207fc08f87e712a5034e05f895100021f3c489803f12ae004c4ac8dbd063e157c34186e1127626fc4a487e712a6127c2da40bf8f9e0794489803f12ae15b42e08a2d017d032e489803f12ae0b54002403f814600043e782df12260b4c002400181a6000453982e30195000618580bd12aa034c4b180690c0a032c160800103be244c19985a5007e035c24884c5097625244a9812b031618fc1ef86c10d060cf45de85c912ae03c42b9895081af034c0658c1d05c5034e48980d312b2032c05e895505c61f3c06b876d1bda01a44ca893a81a7256405e895501a612f44a98599098e25243e784911226158c5c440d392b2034c3b6891301af1f3c06580bd12aa013c1718b011261034e034891f01961f3c0a2849112b20b042fa862f0d0a18ec489840b01c2056a065c91f0f9e0b2c00240bd8f9e244c16980bd01962d0c03440cb80262d144ac40bf817e01a205ec913036a02f42ae40bf8026256205ec1b5002604ba055c0fb05190176223849500b9028620c838b19a60e8c663405b8142004c055805b0962116a02dc05b015602f425580d70142010605f8def008102fe6f782f8817b1ccc055c0a1024a028a050c023052602f405580a1093e12dc41788330f2604cc29681e5016e103441040a18922008c14980bd0156021441b89030f7612842ff81db11f2028409980b70ada032c19f80e9030a1c2205ec023087e20ac25b88ec815702ac01184b70e65008e2488023017a12cc05f834d11d2034c06bc75504ea23ea069c0a30f6a076c08880b70776035c072813d028212340918d710d7e2c6c3458b2301a504f647d85ff0f6a05f40bd8b23067a1a1435d8123073a1222072c41101c9048e210842b08c623ba072c7190b2a094c2e240d7877602dc47d85ff0f6a076c46985110a9e105c38c822d0466231c5918167067a192407440bf82c602f42598487017a128405f834501ae00b43d98111016e03942b68a250f51035e05e84a1068a044405b82dd008102fe30284a1096602fc6788344817f02fc20a84ce817f168c2438123070902f601188310c0a12446c080ab906609d439f404185d20012011c491095a0dd4252834f0b461e4c0f38c1d016e17e441983fd0daa1b443508705017a0b7401181c10156010445483bf105a208c1c0842b08e5008e05b87930e3a1c7c011882d14b630dc00240bd84ea20ca055c833016e070416e848a814323e401688f2811b0ab413785b10e260232019c0a1032200cc05580bd04d6026a05ec2e9014206640c881a71bda1074055803301ae09b2050c079034a06640d380a1017a167c05f40ab8156028a050c0330332028409e413984ee0012097c31d063601a2091c4c5183901fe0e7807e822f03e408b40c387da030a07dc1390751034e0f2820480df01bc01f40c38942030a05bc14b11fa24042ff80a303b204bc0f98835024600543298095016e0cb4465810305f203ec0b38186816f07640a588fd03e6028c00a8653035a04bc41a810305f20ba407d80d3016d052e17c8901029620d4081894311c1052e051812f83b2049600a89608247241441a85f502461d643dc801506fe01ac04a84b70816040a091c901106a241447e87b9064a13341fe8433033d039607287b681f71ee459e883481cb1ee428887ac819f1edc3ab805911a902d61b780cf1b6e053c0a980fa80bb01741de400787a6105c04784f5000e0d9204bc2d30f45012e2ef804b0d920aea028c5531b81013e028836b001a013c04b89550a46081c32f409780a214442c2404f809e025c028855f001a04bc0f2831f1c5216142e7856d0a2211ac4a8802d12a6127c0354097809e0144006812f009e0014051800d1b7a161434285110a6218ec094815f0b061db2028c04f0b5203940db404f809e014404b84911bd9025e035809700a2013c6f787650ac604a41a384511b79013e2d480b506d6039400682d3063e013c29f40b58b52028c00682d31b7a1a1431d80e50ed6078c309894f12de2472028c00d00d2014402c878a80a3025c028800d00d21dac16986ce812f16a40724051801a01a409283290b52181c19c8be1013a04ec04b805118b204cc6c089070a9a0e6c0a64051824a0ca4169862f0bea1a2432280510ed207140b58766812f)) (q (ReplayFast.packedGroup 6 0x14c1298d6501c60f743068897136e0c44441401981f201ac054801d019a00243be8023021e07cc30681ad1aba042427e870100320432011c023001203e4066802f01fa10b4175898f004d00be011802f04a203e2017c02301f200246d787190bb63164013c10f0039008e4b481fd04e10076004801d00aa03f400e805500120de400e805504a20954008800900d6070c05480b11b5e0c042f080a1060e0faa00ec01d00d6008c17582510a55008e00483b8803b00245a7401180120dbc1c44009801217942ef85d9004603e400e80d912c2370453183370f1e07f400885750ae6084406f82ab008200e463d8b1518de11fc2db401180461e3c19b801d06320be401f400981f200744b08009009a008c01780311592135c22b802f0012008c07c80311c7a010c00884111ae20abc12b4011806e0274008803d004e001401780430062105c011801d07ca160c03780b90046056407c801d00c60cdc2944043805e00dc22980310012008c021403d8632001401e869c8087134c447806b0696152201fc47f00a100be036800981f20024129802301620cdc07680f50062007401f84d3055e05f404d802f050d00fe07c800904a6008c0588337007e03e400e817d048e026c0178130807f08c4021400981f203b405880f500b602a4011803107ca00240308be100ca01ac01f805d13162fea01fc01d03c200fc5f080f901ea03b4011807101560a6c128811919d238d46e280e7041a0a0a038c0f90162008c01883e50f521f8c3f4807b0f2e027c0ba87d680cb134c11880a480c3002407c80b1004600c403080f90162008c2b3406180ca134c118833b0741002607c80b1015202bc01180df1ac6026c004878f037e07ea004c0f9015e02a406f8d6301360b0407680b101ea016c011803107ca2f8402e80610922002422c817d02360292030c0f9015e02a406f8d63013605942c182c101f203b405880f500b62f84018879f012a0f944ad824917921a24322818d04e620c202ec05d12b60182028c00301062f32011c02300a203e434e82c101320be2028c023004f0b0403b402387ca008c013830b0a7d009e00980270062119c301813e804f03e40388051000a03e42c18319032e009a028c02307ca256c2488112804f05cc041402380d6004c0138023000a03e418c81970222037c44280f9003a03b407a82b3010200be0a881008047008c09080270932008c0098031003a0e6420883d305421092011c005004e0c640888583002603e4011832d00a1008e01884770046225c4db83ef144e32ac31f86770d8236ec23d822d0e322842013c01301f200c404b813b00c2160c18c860308ce0cb40178115004e008c4cc4027802600c403080970b060c643018467061603e4196802f006216a407c823b07ca008c40b8897136e12cc01380c502ce17242e6863f0cee1a9c17a822d0a4a1c6429b8a110dda1acc11780eb00fa0f3a011c5ff04e620c401185448167151c450409782762f64030c061020d01be1b580070541018e2a38dc0809332c42a58cb2803300640a780b2808f28e4047839b16c6292401d8017003601ba018c03103e600743294031808e00c402380a300921be41288dae80930af4023c0f901da011c05880ed03e61054209801d0456094412a8c2d00b60a8404b80490d2e125c1b983eb00c5025e1158c2d0542025a031ccdf007e018c63d409787ee0012048c0f909fd019e16a880e80c7152c3fe4057800a18ac09c8581017d0076077801d05d6098200ec06b002a018c07980ef01ee007402b80911109007603580f3110a0054031806701de03dc048857f005e007402b81090889021627d82d105a61ec203dc0ff00d501ce26d807b05ae025a030c45d024e04a442b405b806e0182020c01908761bdc21a402d827609145ec401f84961a7a001c04111d61edc00188b9003e0b4c2b181291b7a1a1433582a2803f000c18f88b88007028c481805b065a240c00988331192010409d87b711d6049c45c82d317b20ba40ea88fb00b60c2c01687570006051c00f88f080b7240c00988330f6e010445c831d023d0106016804106f623ec02d890311be03443db405b8146010447d8601005a1d5c02d830b06620cb4039883280b702141ac805a810b016c02088fb099612fc41988f702d220cc46f802d0eae18040f5830b090a2c9a02dc05b0f6d01ce464816703d6237a02dc0b7008223ec016875711be0dec02d8aa30da218ec11f808511aa01cc067841f02be2d44265865c810b0104016837b016e23ec45c8929117e1d5c55186cd0d4e237c04288f10fce26745f888f706aa239c1c683cc810b08fc016804111f60dec29d893700261972020c085008220ca042c1351206237c45c802d0eae26543db402d81ae23ac01685d301ba20cc3db88fb0c020322016c0dd10661edc48185f5005a23ec25780c0805b005407280dd1066035c47587b7016a021445580b711be2354473889d169a1a24478867f005a034a072c0dd1066035c475801501ca02d445584c50972144c46f88e7120623dc31782b90df5039624880dd10661edc47d86010181037606e80b5016d037607287b705ba22e418f8dbd0d0a1a0c38286e111be016c58440d78f6e03c447d80b5016e035c4b18903117226fc46f40d78f6e02d405b85fb1066032646f805b01830a0445c40b58182) (q (ReplayFast.packedGroup 5 0x64012808f073609f4009402f80d600a45398001004e04d425d860509ea103c0238963005b0134137402b8052009c00c8509004900a62e2854100520c9c4b18027005600b4302840f0b7a07d4035402b804e263c015402980ea00bc00281350c0a00c401483b28063001401886dd0d3900c6018807502dd00d609a8963009900ce4458102806318146008031057618142de804b026a041408e8209010e021400240318aea082415e402f826a13a2014c5bd0862021a013c96300d60ee4010c01b0061005600a80210ac201ac09c80570086032a010c0150ac201dc01e401583fa005200fcc2f015900661ea8b630976006200ec77901a9005e00b8022803707f4001401780a2045c02780908027005c00d808b02ae00ea008c02700ce0eda007c04d17c1002e01c80108007075c17480a30006093c38c81d7167e18d41318265003e07340e3801d00fe024c02983888007003c0eb803f014618d4001825704c600cc0b082908007075c0078013008a008405180030016007c1094021863e00fa007c0a300422cfc31a802903a2093c00740298c6a2cfc01081d701460cdc127871504c607341f483088043028c014825704662cfc0968015004100a60518251006a00dc0a440218f1e028c19b800b8a52000e001800d04a2093c5328cdd0a96331c5cf8029002a2ca417e80e100160c5c7038d7119960f1c02f400992c6131401b80310976086c21b82890462000401080371a8a1114035800905221f7c017805910e10026004886d12ea0c544d8401d85420072016c25500610046008802c80a7004428c4051802205b2026c011026d012600882be808b004422d404380220112020c011011100fe00881f0807b00440db403980221cf201bc0111c3100c600880ba805f00443b9402b8022106a00cc41d0023004400c402785a60eda010c0211c11002609d80a717c10006004808904aa00042aa80c6800309540048079006a009c5ec800d0002196c3a38049074200dc0188039191a326c01583530d1e1acc01e802f188100f612a80090216134201cc00d017a322c1d68c98806f32ec05e8cb88063002412a8027001a000432d80350e8e0e84024807917b216ac6468c9b00560d4c34786b3005e310417b84ff052a3172017c00d01d5009e01382550c6208940048394804f002412a86310456003427f811704120b140b8844a8013002401080fd04aa03e2010c36f003100761c38022803303e400e8009003203f4066842d09f2165405980630efa008c03583fb07f226ac40b8897136e050c010401981f20074004877d004602a4057806b07f60fe400c898f0e32090c6c8833500c6) (ReplayFast.packedGroup 3 0xc00d800501b6000400b801b01b601a42a78223081e031c035804106bd0016006800700120824002801b0039002600a822a800f006c0484001804e00a427a8469026a00044b18007014e00a40358009110a009c014801500dd001e014802700020024035826f000e26840114001826a258c00080770026003c4b181350016040c0198bd9063a01ca005c963026a002c013840f005212ec01a8bd90ff601cc00880c305aa0b743f040138052000425d806b00ee012400f808c800301ac09a8963000200ac010802c800300bc013840f005212ec27a8001110a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20695 : (runProg 6 (evenMask 217) (s20695,get4 s20695 0) p20695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h76 h82 h87 h88 h90 h96 h102 h108 h114 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2577 82) 113) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s20695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5022 u76 76) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5812 u102 102),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z2046,(R Z7156 u118 118),Z2046,Z2046⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u65 Z221 65),(R Z5164 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1273,(R Z6448 u122 122),Z1273,Z1273⟩,⟨Z2328,(R Z7643 u98 98),Z2328,Z2328⟩,Z3614⟩,⟨⟨(R Z404 u88 88),(R Z5310 u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1494 u95 95),(R Z6747 u122 122),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2515 49),(R (R (R Z7754 u44 44) u98 98) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3854⟩,⟨⟨Z671,(R (R Z5555 u90 90) u102 102),Z671,Z671⟩,⟨(R Z1839 u44 44),(R Z6969 u118 118),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z3086,(R Z4872 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5059 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,Z5852,Z990,Z990⟩,⟨Z2083,Z7345,Z2083,Z2083⟩,Z3352⟩,⟨⟨Z271,Z5196,Z271,Z271⟩,⟨(R Z1310 u18 18),(R Z6540 u98 98),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2357,(R Z7670 u116 116),Z2357,Z2357⟩,Z3654⟩,⟨⟨Z459,Z5350,Z459,Z459⟩,⟨(R u32 Z1514 32),(R Z6828 u122 122),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2673 u50 50),(R (R (R Z7809 u44 44) u108 108) u116 116),(R Z2673 u50 50),(R Z2673 u50 50)⟩,(R Z4301 u120 120)⟩,⟨⟨Z712,(R Z5586 u90 90),Z712,Z712⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6993 u98 98),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u63 Z3140 63),(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5080,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1080 24),Z6060,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2143,(R Z7432 u118 118),Z2143,Z2143⟩,Z3452⟩,⟨⟨Z300,Z5245,Z300,Z300⟩,⟨Z1394,(R (R Z6635 u44 44) u108 108),Z1394,Z1394⟩,⟨Z2381,(R (R (R Z7692 u44 44) u98 98) u108 108),Z2381,Z2381⟩,Z3733⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5390,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6848,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2808 63),(R (R Z7851 u118 118) u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z4752⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5757 u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1942,(R (R (R Z7030 u44 44) u108 108) u122 122),Z1942,Z1942⟩,(R Z3226 u122 122),(R Z4940 u76 76)⟩⟩,⟨⟨⟨Z165,(R Z5129 u102 102),Z165,Z165⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z6156,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R Z2211 u44 44),(R (R Z7583 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3524⟩,⟨⟨(R u24 Z365 24),(R Z5283 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6696 u118 118),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7726 u44 44) u108 108) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3773⟩,⟨⟨(R Z590 u44 44),(R (R Z5518 u90 90) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6882 u116 116) u122 122),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2981,Z4789⟩,⟨⟨(R u15 Z762 15),(R Z5791 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2028,(R (R Z7123 u44 44) u108 108),Z2028,Z2028⟩,(R u127 Z3254 127),(R (R Z4974 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5027 u76 76) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 Z948 87),(R Z5816 u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2050,(R (R (R Z7164 u44 44) u108 108) u116 116),Z2050,Z2050⟩,Z3317⟩,⟨⟨(R u65 Z232 65),(R Z5175 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R Z6488 u118 118),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨Z2342,(R Z7648 u98 98),Z2342,Z2342⟩,Z3618⟩,⟨⟨(R u1 Z424 1),(R Z5328 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1499 u95 95),(R Z6778 u122 122),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R u49 Z2524 49) u50 50),(R (R (R (R Z7760 u44 44) u98 98) u108 108) u116 116),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,Z3863⟩,⟨⟨Z693,(R Z5564 u90 90),Z693,Z693⟩,⟨(R (R (R Z1870 u98 98) u108 108) u116 116),Z6975,(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R (R Z1870 u98 98) u108 108) u116 116)⟩,(R Z3097 u44 44),(R Z4880 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5064 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1010 82),Z5865,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2108,(R Z7351 u118 118),Z2108,Z2108⟩,Z3375⟩,⟨⟨Z276,(R Z5205 u120 120),Z276,Z276⟩,⟨(R Z1366 u31 31),(R (R Z6564 u98 98) u118 118),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2361,(R (R Z7678 u44 44) u108 108),Z2361,Z2361⟩,Z3686⟩,⟨⟨Z475,Z5362,Z475,Z475⟩,⟨Z1519,(R (R Z6834 u44 44) u108 108),Z1519,Z1519⟩,⟨Z2761,(R (R Z7817 u118 118) u122 122),Z2761,Z2761⟩,(R (R Z4609 u102 102) u120 120)⟩,⟨⟨Z716,Z5636,Z716,Z716⟩,⟨Z1929,(R (R Z6999 u98 98) u118 118),Z1929,Z1929⟩,Z3177,(R (R Z4923 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5085 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1091 24),(R Z6095 u118 118),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2153,(R Z7441 u116 116),Z2153,Z2153⟩,Z3460⟩,⟨⟨(R u79 Z328 79),(R Z5255 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1399 32),(R Z6667 u118 118),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2390,(R (R Z7696 u98 98) u122 122),Z2390,Z2390⟩,Z3741⟩,⟨⟨(R u15 Z525 15),(R Z5400 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1725,(R (R Z6858 u44 44) u108 108),Z1725,Z1725⟩,Z2871,Z4768⟩,⟨⟨(R u79 Z746 79),Z5764,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1978,(R (R Z7036 u118 118) u122 122),Z1978,Z1978⟩,(R u63 Z3232 63),(R Z4946 u76 76)⟩⟩,⟨⟨⟨Z186,(R Z5148 u102 102),Z186,Z186⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z6256 u98 98),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2230,(R Z7610 u118 118),Z2230,Z2230⟩,Z3564⟩,⟨⟨Z375,Z5294,Z375,Z375⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6720,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7732 u118 118) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3795⟩,⟨⟨(R u15 Z622 15),(R Z5525 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1817 u97 97) u115 115),Z6893,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R Z2990 u50 50),Z4794⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5796 u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2032,(R Z7128 u98 98),Z2032,Z2032⟩,(R u127 Z3260 127),(R (R Z4978 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5038 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z967 u81 81) u115 115),(R Z5832 u120 120),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨Z2063,(R Z7169 u122 122),Z2063,Z2063⟩,Z3324⟩,⟨⟨(R u65 Z239 65),Z5183,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1294,Z6504,Z1294,Z1294⟩,⟨Z2348,(R Z7657 u116 116),Z2348,Z2348⟩,Z3633⟩,⟨⟨(R u65 Z440 65),(R Z5336 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1503 32),Z6807,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2664,(R (R Z7765 u98 98) u122 122),Z2664,Z2664⟩,Z3874⟩,⟨⟨Z702,(R Z5571 u90 90),Z702,Z702⟩,⟨Z1892,(R Z6980 u118 118),Z1892,Z1892⟩,(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z4902 u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5069,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1048,Z5980,Z1048,Z1048⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7381 u118 118),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3417⟩,⟨⟨Z287,(R Z5223 u90 90),Z287,Z287⟩,⟨Z1376,(R (R Z6584 u44 44) u108 108),Z1376,Z1376⟩,⟨Z2365,(R Z7682 u116 116),Z2365,Z2365⟩,Z3699⟩,⟨⟨Z484,(R Z5379 u120 120),Z484,Z484⟩,⟨Z1546,(R Z6839 u98 98),Z1546,Z1546⟩,⟨Z2769,(R (R Z7832 u118 118) u122 122),Z2769,Z2769⟩,(R Z4733 u76 76)⟩,⟨⟨Z720,Z5665,Z720,Z720⟩,⟨Z1933,Z7012,Z1933,Z1933⟩,Z3197,(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5105 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1108 82),Z6120,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2162 u44 44),(R (R Z7486 u116 116) u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3498⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z5269,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u32 Z1405 32),(R (R Z6676 u44 44) u108 108),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2397,(R Z7709 u116 116),Z2397,Z2397⟩,Z3760⟩,⟨⟨(R u79 Z555 79),(R Z5405 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1736 u50 50),Z6865,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u24 Z2877 24),Z4777⟩,⟨⟨(R u79 Z751 79),Z5775,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2002,Z7096,Z2002,Z2002⟩,(R u63 Z3238 63),(R Z4950 u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5153,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z6308,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R Z2240 u108 108),Z7635,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3575⟩,⟨⟨Z390,(R Z5300 u120 120),Z390,Z390⟩,⟨(R Z1468 u31 31),Z6737,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2479 u44 44),(R Z7741 u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3813⟩,⟨⟨(R u79 Z647 79),(R Z5531 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1822,Z6921,Z1822,Z1822⟩,(R u63 Z3037 63),Z4798⟩,⟨⟨(R u79 Z788 79),(R Z5801 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2036,(R (R (R Z7132 u44 44) u98 98) u108 108),Z2036,Z2036⟩,(R u63 Z3266 63),(R Z4989 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5052 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z5847 u120 120),Z980,Z980⟩,⟨(R Z2078 u102 102),Z7332,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3328⟩,⟨⟨Z267,Z5189,Z267,Z267⟩,⟨Z1301,(R Z6527 u118 118),Z1301,Z1301⟩,⟨Z2352,(R Z7664 u116 116),Z2352,Z2352⟩,Z3641⟩,⟨⟨(R u65 Z449 65),(R Z5343 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,Z6820,Z1510,Z1510⟩,⟨(R Z2668 u50 50),(R Z7779 u116 116),(R Z2668 u50 50),(R Z2668 u50 50)⟩,Z3881⟩,⟨⟨Z708,(R (R Z5581 u90 90) u120 120),Z708,Z708⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),Z6984,(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,(R u63 Z3127 63),(R Z4911 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z5074 u90 90),Z88,Z88⟩,⟨(R (R Z1074 u81 81) u117 117),(R Z6023 u118 118),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7421 u118 118),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3433⟩,⟨⟨(R Z296 u102 102),(R (R Z5232 u90 90) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1389 u95 95),(R (R Z6612 u44 44) u108 108),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2375,(R (R Z7686 u116 116) u122 122),Z2375,Z2375⟩,Z3716⟩,⟨⟨(R Z507 u76 76),(R Z5386 u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z6843 u44 44) u98 98) u108 108),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2776 u50 50),(R (R (R Z7844 u44 44) u108 108) u118 118),(R Z2776 u50 50),(R Z2776 u50 50)⟩,(R Z4744 u76 76)⟩,⟨⟨(R u15 Z727 15),(R Z5706 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1937,(R Z7020 u118 118),Z1937,Z1937⟩,Z3213,(R Z4935 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z5112 u90 90) u120 120),Z159,Z159⟩,⟨(R u87 Z1167 87),Z6147,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z7573 u44 44) u108 108),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3506⟩,⟨⟨Z353,(R Z5277 u102 102),Z353,Z353⟩,⟨(R u32 Z1411 32),(R (R (R Z6684 u44 44) u108 108) u118 118),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2401,(R Z7716 u118 118),Z2401,Z2401⟩,Z3764⟩,⟨⟨Z579,(R Z5416 u120 120),Z579,Z579⟩,⟨Z1786,(R (R (R Z6875 u44 44) u108 108) u116 116),Z1786,Z1786⟩,(R u49 Z2921 49),Z4782⟩,⟨⟨Z758,(R Z5783 u120 120),Z758,Z758⟩,⟨Z2009,(R (R Z7113 u44 44) u108 108),Z2009,Z2009⟩,(R u127 Z3249 127),(R (R Z4969 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5158 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,Z6408,Z1235,Z1235⟩,⟨Z2318,Z7639,Z2318,Z2318⟩,Z3593⟩,⟨⟨(R Z400 u88 88),Z5306,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1480,Z6742,Z1480,Z1480⟩,⟨(R Z2503 u108 108),(R (R Z7747 u98 98) u122 122),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3829⟩,⟨⟨(R u79 Z658 79),(R Z5549 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1830,Z6934,Z1830,Z1830⟩,(R (R Z3068 u115 115) u121 121),(R Z4835 u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5807 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2041,(R (R Z7136 u98 98) u122 122),Z2041,Z2041⟩,(R u63 Z3270 63),(R Z5014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5024 u76 76) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R Z5813 u102 102),Z917,Z917⟩,⟨Z2047,(R (R Z7158 u44 44) u108 108),Z2047,Z2047⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z225 65),(R Z5169 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6475 u44 44) u108 108),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2329,(R Z7644 u98 98),Z2329,Z2329⟩,Z3615⟩,⟨⟨Z406,(R Z5311 u120 120),Z406,Z406⟩,⟨(R Z1495 u95 95),Z6768,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2518 49),(R Z7755 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3858⟩,⟨⟨Z688,(R (R (R Z5556 u90 90) u102 102) u120 120),Z688,Z688⟩,⟨Z1851,Z6971,Z1851,Z1851⟩,(R Z3094 u44 44),(R (R Z4873 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5060,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z998 82),Z5853,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2084,Z7346,Z2084,Z2084⟩,Z3357⟩,⟨⟨Z272,Z5198,Z272,Z272⟩,⟨(R Z1314 u18 18),(R Z6548 u98 98),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2358,(R Z7671 u118 118),Z2358,Z2358⟩,Z3661⟩,⟨⟨Z470,(R Z5354 u102 102),Z470,Z470⟩,⟨(R u32 Z1515 32),(R Z6829 u98 98),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2706 49),(R (R (R Z7810 u44 44) u108 108) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4303 u120 120)⟩,⟨⟨Z713,(R Z5614 u120 120),Z713,Z713⟩,⟨Z1925,(R Z6994 u98 98),Z1925,Z1925⟩,(R u127 Z3153 127),(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5081,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1085,(R (R Z6083 u44 44) u108 108),Z1085,Z1085⟩,⟨Z2144,(R Z7434 u98 98),Z2144,Z2144⟩,Z3454⟩,⟨⟨(R u15 Z309 15),(R Z5249 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1395 32),(R (R Z6636 u44 44) u108 108),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2384,(R Z7693 u98 98),Z2384,Z2384⟩,Z3735⟩,⟨⟨Z512,(R Z5394 u120 120),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6849,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z2811 63),(R Z4754 u90 90)⟩,⟨⟨(R u79 Z742 79),(R (R Z5758 u102 102) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1943,(R Z7032 u118 118),Z1943,Z1943⟩,(R Z3227 u118 118),(R Z4942 u76 76)⟩⟩,⟨⟨⟨Z173,Z5134,Z173,Z173⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z6163 u118 118),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R Z2212 u44 44),(R Z7586 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3546⟩,⟨⟨Z366,(R Z5284 u102 102),Z366,Z366⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6700 u122 122),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7728 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3774⟩,⟨⟨(R Z591 u44 44),(R Z5519 u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1813 u97 97),(R (R Z6883 u118 118) u122 122),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2984,(R Z4790 u102 102)⟩,⟨⟨(R u15 Z763 15),(R Z5792 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,(R Z7125 u116 116),Z2029,Z2029⟩,(R u127 Z3255 127),(R (R Z4975 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5028 u76 76) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z949 87),Z5819,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2051,(R (R (R Z7165 u44 44) u108 108) u118 118),Z2051,Z2051⟩,Z3318⟩,⟨⟨(R u65 Z233 65),Z5176,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z6492 u122 122),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2344,(R (R Z7649 u98 98) u116 116),Z2344,Z2344⟩,Z3619⟩,⟨⟨(R u1 Z426 1),(R Z5330 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1500,Z6782,Z1500,Z1500⟩,⟨(R u49 Z2597 49),(R (R (R (R Z7761 u44 44) u98 98) u108 108) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3864⟩,⟨⟨Z694,(R Z5568 u90 90),Z694,Z694⟩,⟨Z1871,(R (R Z6977 u44 44) u108 108),Z1871,Z1871⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5066,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5867 u120 120),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2110,(R (R Z7360 u98 98) u118 118),Z2110,Z2110⟩,Z3378⟩,⟨⟨Z281,Z5206,Z281,Z281⟩,⟨Z1369,(R (R Z6568 u98 98) u122 122),Z1369,Z1369⟩,⟨Z2362,(R (R (R Z7679 u44 44) u108 108) u116 116),Z2362,Z2362⟩,Z3689⟩,⟨⟨Z478,(R Z5373 u102 102),Z478,Z478⟩,⟨Z1534,(R Z6836 u116 116),Z1534,Z1534⟩,⟨Z2762,(R (R (R Z7824 u44 44) u108 108) u116 116),Z2762,Z2762⟩,(R (R Z4611 u102 102) u120 120)⟩,⟨⟨Z717,(R Z5647 u120 120),Z717,Z717⟩,⟨Z1930,(R (R Z7000 u98 98) u122 122),Z1930,Z1930⟩,Z3194,(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5086,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1092 24),(R Z6096 u118 118),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2154,(R Z7442 u118 118),Z2154,Z2154⟩,Z3463⟩,⟨⟨(R u79 Z331 79),Z5256,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 Z1400 32),(R Z6668 u118 118),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2393,(R Z7703 u118 118),Z2393,Z2393⟩,Z3756⟩,⟨⟨(R u15 Z531 15),Z5401,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1733 u50 50),(R Z6860 u116 116),(R Z1733 u50 50),(R Z1733 u50 50)⟩,(R u24 Z2872 24),(R Z4770 u90 90)⟩,⟨⟨(R u79 Z747 79),(R Z5765 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1984,(R Z7066 u118 118),Z1984,Z1984⟩,(R u63 Z3233 63),(R Z4947 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5149,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z6264,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R Z2236 u108 108),(R Z7616 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3566⟩,⟨⟨Z380,(R Z5295 u120 120),Z380,Z380⟩,⟨Z1447,(R Z6728 u116 116),Z1447,Z1447⟩,⟨Z2454,(R Z7734 u98 98),Z2454,Z2454⟩,Z3799⟩,⟨⟨(R u15 Z634 15),(R Z5528 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1818,(R (R Z6896 u44 44) u108 108),Z1818,Z1818⟩,Z3018,Z4795⟩,⟨⟨(R u15 Z767 15),(R Z5797 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2033,(R Z7129 u98 98),Z2033,Z2033⟩,(R u127 (R Z3263 u95 95) 127),(R Z4981 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5039 u76 76) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5835 u120 120),Z970,Z970⟩,⟨Z2065,Z7296,Z2065,Z2065⟩,Z3325⟩,⟨⟨Z244,(R Z5184 u120 120),Z244,Z244⟩,⟨Z1295,Z6512,Z1295,Z1295⟩,⟨Z2349,(R Z7658 u118 118),Z2349,Z2349⟩,Z3635⟩,⟨⟨(R u65 Z441 65),(R (R Z5337 u90 90) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1504 32),(R Z6816 u118 118),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2665,(R (R (R Z7766 u98 98) u116 116) u118 118),Z2665,Z2665⟩,Z3875⟩,⟨⟨Z705,(R (R Z5574 u90 90) u120 120),Z705,Z705⟩,⟨Z1893,(R Z6981 u122 122),Z1893,Z1893⟩,(R (R Z3122 u108 108) u116 116),(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5070 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1051 87),Z5988,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R Z2131 u97 97),(R (R (R Z7389 u44 44) u108 108) u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3418⟩,⟨⟨Z290,(R Z5225 u90 90),Z290,Z290⟩,⟨Z1377,(R Z6595 u118 118),Z1377,Z1377⟩,⟨Z2366,(R Z7683 u118 118),Z2366,Z2366⟩,Z3703⟩,⟨⟨Z492,Z5380,Z492,Z492⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6840 u98 98),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2773,(R (R Z7833 u44 44) u108 108),Z2773,Z2773⟩,(R Z4734 u76 76)⟩,⟨⟨Z721,(R Z5676 u102 102),Z721,Z721⟩,⟨Z1934,(R Z7014 u118 118),Z1934,Z1934⟩,Z3199,(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5106 u90 90) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1110,Z6136,Z1110,Z1110⟩,⟨Z2169,(R (R Z7488 u118 118) u122 122),Z2169,Z2169⟩,Z3500⟩,⟨⟨(R u79 Z341 79),Z5273,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1406 32),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2398 u102 102),(R Z7710 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3761⟩,⟨⟨(R u79 Z556 79),(R Z5409 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1737 u50 50),(R Z6866 u116 116),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u24 Z2878 24),Z4779⟩,⟨⟨(R u79 Z753 79),(R Z5776 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2004,(R (R Z7102 u44 44) u108 108),Z2004,Z2004⟩,(R u63 Z3241 63),(R Z4951 u76 76)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z5154 u120 120),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z6320,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2241,Z7636,Z2241,Z2241⟩,Z3578⟩,⟨⟨Z392,Z5302,Z392,Z392⟩,⟨(R Z1470 u31 31),(R Z6738 u98 98),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2494,(R (R (R Z7743 u44 44) u98 98) u108 108),Z2494,Z2494⟩,Z3816⟩,⟨⟨(R u79 Z648 79),(R (R Z5542 u90 90) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1824,(R Z6929 u116 116),Z1824,Z1824⟩,(R u127 Z3050 127),(R Z4819 u90 90)⟩,⟨⟨(R u79 Z793 79),(R Z5802 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2038,(R Z7133 u98 98),Z2038,Z2038⟩,(R u63 Z3267 63),(R (R Z4993 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5054 u76 76) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z987 24),Z5848,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z7338 u44 44) u108 108),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3333⟩,⟨⟨Z268,(R Z5190 u120 120),Z268,Z268⟩,⟨Z1304,(R Z6528 u118 118),Z1304,Z1304⟩,⟨Z2354,(R Z7665 u118 118),Z2354,Z2354⟩,Z3642⟩,⟨⟨(R u65 Z450 65),Z5345,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1511 32),(R (R Z6824 u44 44) u108 108),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2669 u50 50),(R (R (R Z7788 u44 44) u108 108) u116 116),(R Z2669 u50 50),(R Z2669 u50 50)⟩,Z3886⟩,⟨⟨Z709,(R Z5582 u90 90),Z709,Z709⟩,⟨(R (R Z1919 u97 97) u102 102),Z6985,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u63 Z3128 63),(R (R Z4912 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5075,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1076,(R Z6028 u122 122),Z1076,Z1076⟩,⟨Z2136,Z7423,Z2136,Z2136⟩,Z3434⟩,⟨⟨(R Z297 u102 102),(R Z5233 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1390 u95 95),(R Z6623 u118 118),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2377,(R (R Z7687 u118 118) u122 122),Z2377,Z2377⟩,Z3719⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5387 u102 102) u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z6845 u98 98) u116 116),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R Z2778 u50 50),(R (R (R Z7845 u44 44) u108 108) u122 122),(R Z2778 u50 50),(R Z2778 u50 50)⟩,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R u15 Z731 15),(R Z5753 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1938,(R (R Z7027 u44 44) u108 108),Z1938,Z1938⟩,Z3219,(R Z4936 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z5113 u90 90),Z161,Z161⟩,⟨(R u87 Z1168 87),Z6148,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),(R Z7575 u116 116),(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,Z3517⟩,⟨⟨(R u24 Z356 24),(R Z5278 u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u32 Z1412 32),(R (R (R Z6687 u44 44) u108 108) u122 122),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7717 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3765⟩,⟨⟨Z586,Z5417,Z586,Z586⟩,⟨Z1787,(R (R (R Z6876 u44 44) u108 108) u118 118),Z1787,Z1787⟩,(R u49 Z2930 49),Z4783⟩,⟨⟨(R u15 Z759 15),(R Z5786 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2010,(R Z7115 u116 116),Z2010,Z2010⟩,(R u127 Z3250 127),(R (R (R Z4970 u76 76) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5160 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,Z6428,Z1236,Z1236⟩,⟨Z2319,(R Z7640 u116 116),Z2319,Z2319⟩,Z3595⟩,⟨⟨Z401,(R Z5307 u120 120),Z401,Z401⟩,⟨Z1481,Z6744,Z1481,Z1481⟩,⟨Z2504,(R (R (R Z7749 u44 44) u98 98) u108 108),Z2504,Z2504⟩,Z3830⟩,⟨⟨(R u79 Z659 79),(R Z5550 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1831,Z6935,Z1831,Z1831⟩,Z3071,(R Z4865 u120 120)⟩,⟨⟨(R u82 Z902 82),(R (R Z5808 u102 102) u120 120),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2042,(R (R Z7140 u44 44) u108 108),Z2042,Z2042⟩,(R u63 (R u32 Z3271 32) 63),(R Z5017 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5025 u76 76) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u23 23),(R (R Z5814 u102 102) u120 120),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2048,Z7159,Z2048,Z2048⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z226 65),Z5173,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R Z6476 u44 44) u108 108),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨Z2330,(R Z7645 u98 98),Z2330,Z2330⟩,Z3616⟩,⟨⟨(R u1 Z414 1),Z5312,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1496 u95 95),(R (R Z6774 u44 44) u108 108),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2521 49),(R (R Z7758 u98 98) u122 122),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3860⟩,⟨⟨Z690,(R (R Z5557 u90 90) u102 102),Z690,Z690⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),(R Z6972 u98 98),(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,(R Z3095 u44 44),(R Z4875 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5061,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z999 82),(R Z5861 u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2104,(R (R Z7348 u44 44) u108 108),Z2104,Z2104⟩,Z3359⟩,⟨⟨Z273,(R Z5199 u102 102),Z273,Z273⟩,⟨Z1341,(R (R (R Z6551 u44 44) u98 98) u108 108),Z1341,Z1341⟩,⟨Z2359,(R Z7672 u122 122),Z2359,Z2359⟩,Z3668⟩,⟨⟨Z471,Z5356,Z471,Z471⟩,⟨(R u32 Z1516 32),Z6831,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2707 49),(R Z7813 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4413 u90 90)⟩,⟨⟨Z714,(R (R Z5622 u102 102) u120 120),Z714,Z714⟩,⟨Z1927,(R (R (R Z6996 u44 44) u98 98) u108 108),Z1927,Z1927⟩,(R u127 Z3154 127),(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5082,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1086,(R (R Z6084 u44 44) u108 108),Z1086,Z1086⟩,⟨Z2145,Z7436,Z2145,Z2145⟩,Z3456⟩,⟨⟨(R u15 Z315 15),Z5251,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1397,(R (R Z6655 u44 44) u108 108),Z1397,Z1397⟩,⟨Z2386,(R (R Z7694 u98 98) u116 116),Z2386,Z2386⟩,Z3737⟩,⟨⟨(R u15 Z518 15),Z5397,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6851 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z2814 63),Z4761⟩,⟨⟨(R u79 Z743 79),(R Z5760 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1944,(R (R Z7034 u116 116) u118 118),Z1944,Z1944⟩,(R (R Z3228 u118 118) u122 122),(R (R Z4943 u76 76) u102 102)⟩⟩,⟨⟨⟨Z174,(R Z5135 u120 120),Z174,Z174⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z6164 u118 118),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R Z2214 u44 44),(R Z7587 u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3547⟩,⟨⟨(R u24 Z369 24),Z5288,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6712 u118 118) u122 122),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7730 u116 116) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3793⟩,⟨⟨Z618,(R Z5522 u90 90),Z618,Z618⟩,⟨(R (R Z1814 u97 97) u115 115),Z6889,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R Z2986 u50 50),Z4792⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5793 u102 102) u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2030,(R Z7126 u118 118),Z2030,Z2030⟩,(R u127 Z3257 127),(R (R (R Z4976 u76 76) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5033 u76 76) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z951,(R Z5820 u120 120),Z951,Z951⟩,⟨Z2053,(R (R (R Z7166 u44 44) u108 108) u122 122),Z2053,Z2053⟩,Z3320⟩,⟨⟨(R u65 Z237 65),Z5177,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,(R Z6496 u98 98),Z1291,Z1291⟩,⟨Z2345,(R (R Z7650 u98 98) u118 118),Z2345,Z2345⟩,Z3620⟩,⟨⟨(R u65 Z434 65),(R (R Z5331 u90 90) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1501 32),(R (R Z6788 u44 44) u108 108),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2598 49),(R (R (R (R Z7762 u44 44) u98 98) u108 108) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3866⟩,⟨⟨Z695,(R (R Z5569 u90 90) u120 120),Z695,Z695⟩,⟨Z1873,Z6978,Z1873,Z1873⟩,(R (R Z3119 u116 116) u122 122),(R Z4898 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5067,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5870 u120 120),Z1023,Z1023⟩,⟨Z2113,(R (R Z7361 u98 98) u122 122),Z2113,Z2113⟩,Z3380⟩,⟨⟨Z284,Z5207,Z284,Z284⟩,⟨Z1370,Z6572,Z1370,Z1370⟩,⟨Z2363,(R (R (R Z7680 u44 44) u108 108) u118 118),Z2363,Z2363⟩,Z3690⟩,⟨⟨Z481,Z5375,Z481,Z481⟩,⟨Z1535,(R Z6837 u118 118),Z1535,Z1535⟩,⟨Z2767,(R (R (R Z7825 u44 44) u108 108) u118 118),Z2767,Z2767⟩,(R Z4617 u102 102)⟩,⟨⟨Z718,(R Z5650 u120 120),Z718,Z718⟩,⟨Z1931,Z7009,Z1931,Z1931⟩,Z3195,(R Z4927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5087,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1096,(R Z6100 u122 122),Z1096,Z1096⟩,⟨Z2155,(R (R Z7451 u98 98) u118 118),Z2155,Z2155⟩,Z3465⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z5257,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u32 Z1401 32),(R Z6672 u122 122),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2395 u102 102),Z7705,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3758⟩,⟨⟨(R u79 Z550 79),Z5402,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1734,(R Z6861 u118 118),Z1734,Z1734⟩,(R u24 Z2874 24),Z4774⟩,⟨⟨(R u79 Z748 79),(R Z5771 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1999,(R Z7080 u118 118),Z1999,Z1999⟩,(R u63 Z3234 63),(R Z4948 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5150,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z6276 u44 44) u108 108),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2237 u108 108),(R (R (R Z7626 u44 44) u108 108) u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3572⟩,⟨⟨Z383,Z5297,Z383,Z383⟩,⟨Z1452,(R Z6729 u118 118),Z1452,Z1452⟩,⟨(R Z2477 u44 44),(R (R (R Z7736 u44 44) u98 98) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3810⟩,⟨⟨(R u79 Z645 79),(R (R Z5529 u90 90) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1819,(R Z6899 u118 118),Z1819,Z1819⟩,(R u63 Z3024 63),(R Z4796 u120 120)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5798 u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2034,(R Z7130 u98 98),Z2034,Z2034⟩,Z3264,(R (R Z4982 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5040 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z976 24),(R Z5836 u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2074,(R Z7305 u118 118),Z2074,Z2074⟩,Z3326⟩,⟨⟨Z247,Z5186,Z247,Z247⟩,⟨Z1298,(R (R Z6516 u44 44) u108 108),Z1298,Z1298⟩,⟨Z2350,(R (R Z7662 u44 44) u108 108),Z2350,Z2350⟩,Z3637⟩,⟨⟨(R u65 Z446 65),(R Z5338 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1506,Z6818,Z1506,Z1506⟩,⟨Z2666,(R (R (R Z7768 u98 98) u118 118) u122 122),Z2666,Z2666⟩,Z3878⟩,⟨⟨Z706,(R Z5577 u90 90),Z706,Z706⟩,⟨Z1894,(R Z6982 u98 98),Z1894,Z1894⟩,(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z4905 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5071,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u87 Z1052 87),(R (R Z6011 u44 44) u108 108),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7393 u118 118),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3420⟩,⟨⟨Z294,(R (R Z5226 u90 90) u102 102),Z294,Z294⟩,⟨Z1382,Z6608,Z1382,Z1382⟩,⟨Z2367,(R Z7684 u122 122),Z2367,Z2367⟩,Z3708⟩,⟨⟨Z503,(R Z5384 u102 102),Z503,Z503⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6841 u98 98),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2774 u50 50),(R (R (R Z7836 u44 44) u108 108) u122 122),(R Z2774 u50 50),(R Z2774 u50 50)⟩,(R Z4735 u76 76)⟩,⟨⟨Z722,(R Z5679 u102 102),Z722,Z722⟩,⟨Z1935,(R Z7015 u122 122),Z1935,Z1935⟩,Z3200,(R Z4933 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5108 u90 90),Z141,Z141⟩,⟨(R u82 Z1119 82),Z6139,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),Z7567,(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,Z3501⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z5274 u120 120),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u32 Z1407 32),(R (R (R Z6680 u44 44) u108 108) u116 116),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2399 u102 102),(R Z7711 u122 122),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3762⟩,⟨⟨(R u79 Z557 79),(R Z5412 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,(R Z6867 u118 118),Z1765,Z1765⟩,Z2880,Z4780⟩,⟨⟨(R u79 Z755 79),Z5777,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2006,Z7107,Z2006,Z2006⟩,(R u63 (R Z3247 u31 31) 63),(R (R Z4966 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z193 u76 76),Z5156,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z6332 u44 44) u108 108),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2295,Z7637,Z2295,Z2295⟩,Z3579⟩,⟨⟨Z394,Z5303,Z394,Z394⟩,⟨(R Z1471 u31 31),Z6739,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2495,(R Z7744 u98 98),Z2495,Z2495⟩,Z3817⟩,⟨⟨(R u79 Z656 79),(R Z5544 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1825,(R Z6930 u118 118),Z1825,Z1825⟩,(R u127 Z3051 127),(R (R Z4823 u90 90) u120 120)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5803 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,(R (R Z7134 u98 98) u116 116),Z2039,Z2039⟩,(R u63 (R u32 Z3268 32) 63),(R (R Z4999 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5055 u76 76) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z988 24),Z5849,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z7341 u118 118),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3341⟩,⟨⟨Z269,(R Z5191 u120 120),Z269,Z269⟩,⟨Z1307,(R Z6532 u122 122),Z1307,Z1307⟩,⟨Z2355,(R (R Z7668 u44 44) u108 108),Z2355,Z2355⟩,Z3644⟩,⟨⟨(R u65 Z452 65),Z5348,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1512 32),(R Z6826 u116 116),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2670 u50 50),(R Z7801 u118 118),(R Z2670 u50 50),(R Z2670 u50 50)⟩,Z4121⟩,⟨⟨Z710,(R (R Z5584 u90 90) u120 120),Z710,Z710⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R Z6989 u116 116),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,(R u63 Z3137 63),(R Z4914 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5078,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1078 24),Z6032,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2141,(R (R Z7429 u44 44) u108 108),Z2141,Z2141⟩,Z3437⟩,⟨⟨(R Z298 u102 102),(R Z5238 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1392 u95 95),(R Z6624 u118 118),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2378,(R Z7689 u98 98),Z2378,Z2378⟩,Z3722⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5388 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z6846 u98 98) u118 118),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2779 u50 50),(R (R (R (R Z7846 u44 44) u108 108) u116 116) u118 118),(R Z2779 u50 50),(R Z2779 u50 50)⟩,(R Z4749 u76 76)⟩,⟨⟨(R u15 Z732 15),(R Z5754 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1940,(R (R (R Z7028 u44 44) u108 108) u116 116),Z1940,Z1940⟩,(R (R Z3224 u118 118) u122 122),(R (R Z4938 u76 76) u90 90)⟩⟩,⟨⟨⟨Z163,(R Z5114 u90 90),Z163,Z163⟩,⟨(R u87 Z1171 87),(R (R Z6151 u44 44) u108 108),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2189,(R Z7576 u118 118),Z2189,Z2189⟩,Z3519⟩,⟨⟨(R u24 Z359 24),(R Z5281 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u32 Z1413 32),(R (R (R Z6688 u44 44) u108 108) u122 122),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3767⟩,⟨⟨(R Z588 u44 44),(R Z5511 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1788,(R Z6878 u116 116),Z1788,Z1788⟩,Z2972,(R Z4785 u90 90)⟩,⟨⟨(R u15 Z760 15),(R Z5787 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2016,(R Z7116 u118 118),Z2016,Z2016⟩,(R u127 Z3251 127),(R (R Z4971 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5161 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1259,(R (R Z6432 u44 44) u108 108),Z1259,Z1259⟩,⟨Z2326,(R Z7641 u118 118),Z2326,Z2326⟩,Z3596⟩,⟨⟨(R Z402 u88 88),Z5308,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1482,(R Z6745 u116 116),Z1482,Z1482⟩,⟨(R Z2505 u108 108),(R (R Z7751 u98 98) u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3847⟩,⟨⟨(R u79 Z660 79),(R (R Z5552 u90 90) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1834,(R Z6944 u118 118),Z1834,Z1834⟩,Z3073,(R Z4868 u102 102)⟩,⟨⟨(R u114 (R u82 Z903 82) 114),(R Z5810 u102 102),(R u114 (R u82 Z903 82) 114),(R u114 (R u82 Z903 82) 114)⟩,⟨Z2044,(R Z7142 u116 116),Z2044,Z2044⟩,(R u63 Z3272 63),(R (R Z5018 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,(R (R Z5815 u102 102) u120 120),Z941,Z941⟩,⟨Z2049,(R Z7162 u122 122),Z2049,Z2049⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z227 65),Z5174,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),Z6480,(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨Z2339,(R (R (R Z7647 u44 44) u98 98) u108 108),Z2339,Z2339⟩,Z3617⟩,⟨⟨(R u1 Z415 1),(R Z5327 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1497 u95 95),(R Z6777 u118 118),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2522 49),(R (R (R Z7759 u44 44) u98 98) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3861⟩,⟨⟨Z692,(R (R Z5558 u90 90) u102 102),Z692,Z692⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z6974,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,(R Z3096 u44 44),Z4879⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5063,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R Z5863 u120 120),Z1004,Z1004⟩,⟨Z2107,(R Z7350 u116 116),Z2107,Z2107⟩,Z3372⟩,⟨⟨Z275,Z5201,Z275,Z275⟩,⟨(R Z1364 u31 31),(R (R (R Z6552 u44 44) u98 98) u108 108),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2360,(R (R Z7673 u44 44) u108 108),Z2360,Z2360⟩,Z3680⟩,⟨⟨Z472,(R Z5360 u120 120),Z472,Z472⟩,⟨Z1518,Z6832,Z1518,Z1518⟩,⟨(R u49 Z2719 49),(R (R Z7815 u116 116) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4415 u90 90)⟩,⟨⟨Z715,(R Z5624 u102 102),Z715,Z715⟩,⟨Z1928,(R Z6997 u98 98),Z1928,Z1928⟩,(R u127 Z3166 127),(R Z4921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5084,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1090 24),Z6088,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2146,Z7437,Z2146,Z2146⟩,Z3458⟩,⟨⟨(R u15 Z318 15),Z5254,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1398,(R (R Z6656 u44 44) u108 108),Z1398,Z1398⟩,⟨Z2387,(R (R Z7695 u98 98) u118 118),Z2387,Z2387⟩,Z3739⟩,⟨⟨(R u15 Z519 15),Z5399,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1723,(R Z6853 u116 116),Z1723,Z1723⟩,(R u127 (R u87 Z2852 87) 127),(R Z4765 u120 120)⟩,⟨⟨(R u79 Z744 79),Z5762,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,(R (R Z7035 u116 116) u122 122),Z1977,Z1977⟩,(R (R Z3229 u118 118) u122 122),(R Z4945 u76 76)⟩⟩,⟨⟨⟨Z179,Z5137,Z179,Z179⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z6168 u122 122),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2229,(R (R Z7595 u98 98) u118 118),Z2229,Z2229⟩,Z3553⟩,⟨⟨(R u24 Z372 24),(R Z5289 u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6719,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7731 u116 116) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3794⟩,⟨⟨(R u15 Z621 15),(R (R Z5523 u90 90) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6891 u98 98),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R Z2989 u50 50),Z4793⟩,⟨⟨(R u15 Z765 15),(R Z5795 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2031,(R Z7127 u122 122),Z2031,Z2031⟩,(R u127 Z3258 127),(R (R Z4977 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5034 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z960 87),(R Z5825 u120 120),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2061,(R Z7167 u116 116),Z2061,Z2061⟩,Z3322⟩,⟨⟨(R u65 Z238 65),(R Z5180 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,Z6500,Z1292,Z1292⟩,⟨Z2347,(R (R Z7655 u44 44) u108 108),Z2347,Z2347⟩,Z3632⟩,⟨⟨(R u65 Z437 65),(R Z5333 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1502 32),(R Z6791 u118 118),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2653,(R (R Z7764 u98 98) u118 118),Z2653,Z2653⟩,Z3868⟩,⟨⟨Z697,(R Z5570 u90 90),Z697,Z697⟩,⟨Z1885,(R Z6979 u116 116),Z1885,Z1885⟩,(R (R Z3120 u108 108) u122 122),(R Z4901 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5068,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1046 u23 23),(R Z5872 u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2122,(R Z7375 u118 118),Z2122,Z2122⟩,Z3397⟩,⟨⟨Z285,(R Z5222 u90 90),Z285,Z285⟩,⟨Z1375,(R (R Z6583 u44 44) u108 108),Z1375,Z1375⟩,⟨Z2364,(R (R (R Z7681 u44 44) u108 108) u122 122),Z2364,Z2364⟩,Z3697⟩,⟨⟨Z483,Z5378,Z483,Z483⟩,⟨Z1536,(R Z6838 u122 122),Z1536,Z1536⟩,⟨Z2768,(R (R Z7831 u116 116) u122 122),Z2768,Z2768⟩,(R Z4661 u120 120)⟩,⟨⟨Z719,(R Z5663 u102 102),Z719,Z719⟩,⟨Z1932,(R (R Z7011 u44 44) u108 108),Z1932,Z1932⟩,Z3196,(R (R Z4928 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5103 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z1107 82),Z6108,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2156,(R Z7472 u118 118),Z2156,Z2156⟩,Z3467⟩,⟨⟨(R u79 Z335 79),(R Z5268 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1404,(R (R Z6675 u44 44) u108 108),Z1404,Z1404⟩,⟨(R Z2396 u102 102),Z7708,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3759⟩,⟨⟨(R u79 Z551 79),Z5404,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1735 u50 50),(R (R Z6864 u44 44) u108 108),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u24 Z2875 24),(R Z4775 u102 102)⟩,⟨⟨(R u79 Z750 79),Z5774,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2001,Z7095,Z2001,Z2001⟩,(R u63 Z3237 63),(R (R Z4949 u76 76) u120 120)⟩⟩,⟨⟨⟨Z190,Z5151,Z190,Z190⟩,⟨(R u24 Z1198 24),(R Z6292 u122 122),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2238 u108 108),(R Z7633 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3574⟩,⟨⟨Z386,Z5299,Z386,Z386⟩,⟨Z1465,(R Z6730 u122 122),Z1465,Z1465⟩,⟨Z2478,(R (R Z7738 u98 98) u116 116),Z2478,Z2478⟩,Z3811⟩,⟨⟨(R u79 Z646 79),(R Z5530 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1821,Z6920,Z1821,Z1821⟩,(R u63 Z3025 63),Z4797⟩,⟨⟨(R u79 Z786 79),(R (R Z5799 u102 102) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2035,(R Z7131 u98 98),Z2035,Z2035⟩,(R u63 Z3265 63),(R (R Z4988 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5051 u76 76) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z977 24),Z5845,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z7330 u118 118),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3327⟩,⟨⟨Z262,(R Z5187 u120 120),Z262,Z262⟩,⟨Z1300,Z6520,Z1300,Z1300⟩,⟨Z2351,Z7663,Z2351,Z2351⟩,Z3639⟩,⟨⟨(R u65 Z447 65),(R Z5339 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1507,(R Z6819 u98 98),Z1507,Z1507⟩,⟨Z2667,(R (R Z7777 u44 44) u108 108),Z2667,Z2667⟩,Z3879⟩,⟨⟨Z707,(R Z5579 u90 90),Z707,Z707⟩,⟨Z1896,Z6983,Z1896,Z1896⟩,Z3124,(R (R Z4907 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5072,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u87 Z1063 87),(R (R Z6012 u44 44) u108 108),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7397 u118 118) u122 122),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3432⟩,⟨⟨(R Z295 u102 102),(R Z5228 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1388 u95 95),(R (R Z6611 u44 44) u108 108),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2368,(R (R Z7685 u116 116) u118 118),Z2368,Z2368⟩,Z3710⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5385 u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6842 u98 98),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2775 u50 50),(R Z7839 u122 122),(R Z2775 u50 50),(R Z2775 u50 50)⟩,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨Z723,(R Z5702 u120 120),Z723,Z723⟩,⟨Z1936,(R (R Z7017 u44 44) u108 108),Z1936,Z1936⟩,Z3201,(R (R Z4934 u76 76) u120 120)⟩⟩,⟨⟨⟨Z158,(R Z5111 u90 90),Z158,Z158⟩,⟨(R (R Z1126 u88 88) u118 118),Z6140,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z7571,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,Z3505⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z5276,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1410,(R (R (R Z6683 u44 44) u108 108) u118 118),Z1410,Z1410⟩,⟨(R Z2400 u102 102),(R Z7715 u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3763⟩,⟨⟨(R Z562 u76 76),(R Z5415 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1770,(R Z6873 u122 122),Z1770,Z1770⟩,(R u49 Z2920 49),(R Z4781 u120 120)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5780 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2007,Z7111,Z2007,Z2007⟩,(R u127 Z3248 127),(R (R Z4967 u76 76) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5157 u102 102),Z194,Z194⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z6348 u122 122),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2300,(R (R Z7638 u44 44) u108 108),Z2300,Z2300⟩,Z3589⟩,⟨⟨Z397,(R Z5304 u120 120),Z397,Z397⟩,⟨Z1478,Z6740,Z1478,Z1478⟩,⟨(R Z2502 u108 108),(R (R Z7746 u98 98) u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3823⟩,⟨⟨(R u79 Z657 79),(R Z5547 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1828,(R Z6931 u122 122),Z1828,Z1828⟩,(R u127 Z3063 127),(R Z4824 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5806 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,(R (R Z7135 u98 98) u118 118),Z2040,Z2040⟩,(R u63 Z3269 63),(R (R Z5012 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5057,Z35,Z35⟩,⟨(R u24 Z989 24),(R Z5851 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z7343 u98 98),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3351⟩,⟨⟨Z270,(R Z5194 u90 90),Z270,Z270⟩,⟨(R Z1309 u18 18),(R Z6536 u98 98),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2356,Z7669,Z2356,Z2356⟩,Z3651⟩,⟨⟨Z455,(R Z5349 u120 120),Z455,Z455⟩,⟨(R u32 Z1513 32),(R Z6827 u118 118),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2671 u50 50),(R (R Z7808 u44 44) u108 108),(R Z2671 u50 50),(R Z2671 u50 50)⟩,Z4123⟩,⟨⟨Z711,(R (R Z5585 u90 90) u120 120),Z711,Z711⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R Z6990 u118 118),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,(R u63 Z3139 63),(R Z4917 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5079 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1079 24),Z6052,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2142,(R Z7431 u116 116),Z2142,Z2142⟩,Z3451⟩,⟨⟨(R Z299 u102 102),(R Z5244 u120 120),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1393 u95 95),(R Z6628 u122 122),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2380,(R Z7690 u98 98),Z2380,Z2380⟩,Z3724⟩,⟨⟨(R Z510 u90 90),(R Z5389 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6847 u98 98) u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,(R (R (R (R Z7848 u44 44) u108 108) u118 118) u122 122),Z2806,Z2806⟩,Z4751⟩,⟨⟨(R u15 Z735 15),(R Z5755 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1941,(R (R (R Z7029 u44 44) u108 108) u118 118),Z1941,Z1941⟩,(R (R Z3225 u118 118) u122 122),(R Z4939 u76 76)⟩⟩,⟨⟨⟨Z164,Z5128,Z164,Z164⟩,⟨(R u87 Z1174 87),(R (R Z6152 u44 44) u108 108),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2204,(R Z7577 u122 122),Z2204,Z2204⟩,Z3521⟩,⟨⟨Z360,(R (R Z5282 u102 102) u120 120),Z360,Z360⟩,⟨Z1429,(R Z6695 u118 118),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7725 u44 44) u108 108) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3769⟩,⟨⟨(R Z589 u44 44),(R Z5514 u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1796,(R (R Z6881 u116 116) u118 118),Z1796,Z1796⟩,Z2978,Z4786⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5789 u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2027,(R Z7117 u122 122),Z2027,Z2027⟩,(R u127 Z3253 127),(R (R Z4972 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5162 u102 102) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1260,(R Z6444 u118 118),Z1260,Z1260⟩,⟨Z2327,(R Z7642 u122 122),Z2327,Z2327⟩,Z3613⟩,⟨⟨(R Z403 u88 88),Z5309,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1491,(R Z6746 u118 118),Z1491,Z1491⟩,⟨(R u49 Z2514 49),(R (R Z7752 u98 98) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3848⟩,⟨⟨Z669,(R (R Z5554 u90 90) u102 102),Z669,Z669⟩,⟨Z1837,Z6959,Z1837,Z1837⟩,Z3082,(R Z4871 u102 102)⟩,⟨⟨(R u114 (R u82 Z906 82) 114),(R (R Z5811 u102 102) u120 120),(R u114 (R u82 Z906 82) 114),(R u114 (R u82 Z906 82) 114)⟩,⟨Z2045,(R Z7150 u118 118),Z2045,Z2045⟩,(R u63 (R u32 Z3273 32) 63),(R Z5019 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20695 ok20695)
