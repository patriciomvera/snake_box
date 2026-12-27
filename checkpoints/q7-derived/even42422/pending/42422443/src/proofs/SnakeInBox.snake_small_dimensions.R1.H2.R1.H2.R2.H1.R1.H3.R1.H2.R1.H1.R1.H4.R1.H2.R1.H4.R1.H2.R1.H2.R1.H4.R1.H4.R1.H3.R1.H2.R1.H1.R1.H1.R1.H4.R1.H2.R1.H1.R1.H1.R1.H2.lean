import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 122610311331932) (lf 57349)) (node (lf 127005338443943) (lf 1080966176089964602) (lf 1098993769208496170) (lf 127005338443943)) (node (lf 8486466157489772093634) (lf 7896161319033439420456) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990851) (lf 1004396184787566604) (lf 1990851) (lf 1990851))) (node (node (lf 2885902347) (lf 3440961) (lf 1098993767195230220) (lf 2885902347)) (node (lf 59927477723149) (lf 900812289282998288) (lf 1098993770148020280) (lf 59927477723149)) (node (lf 53331750412361) (lf 819750793317351470) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960523) (lf 122608163455012) (lf 7449960523) (lf 7449960523))) (node (node (lf 83418980840616371454885892) (lf 3309923) (lf 765703198936973348) (lf 83418980840616371454885892)) (node (lf 33538930286613) (lf 1008916274136809488) (lf 1044946171204403274) (lf 33538930286613)) (node (lf 121510330785941) (lf 954865381221548084) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 860290894866645042) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121508719730837) (lf 131952334995472) (lf 1044949469739221028) (lf 121508719730837)) (node (lf 4094124061) (lf 116558702215196) (lf 4094124061) (lf 4094124061)) (node (lf 68725987057755) (lf 8043744296414825070664) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 1044942878508122180) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1204359) (lf 3277077) (lf 1098959682334261260) (lf 1204359)) (node (lf 57728185999399) (lf 15033983072) (lf 882803389405626418) (lf 57728185999399)) (node (lf 12101532535098123534404) (lf 783720896652492844) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047274535) (lf 1004423672578670604) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652997285959254020) (lf 3457353) (lf 8560036929110215540756) (lf 9887652997285959254020)) (node (lf 131403384971407) (lf 1008900880973791248) (lf 1098987173346590780) (lf 131403384971407)) (node (lf 132506252353743) (lf 102266258800686) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 14966161444) (lf 1957999) (lf 1957999))) (node (node (lf 1499287) (lf 3277175) (lf 891806189405683748) (lf 1499287)) (node (lf 101717107957927) (lf 1080977167783411728) (lf 127550597431384) (lf 101717107957927)) (node (lf 48934106488855) (lf 16912449588) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 1044957721042681906) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319067) (lf 1116999920441557020) (lf 16375447588) (lf 1319067)) (node (lf 139100905906333) (lf 6862963506918730334248) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709890928797) (lf 138552290541646) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609204125884) (lf 1044943978019749958) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1155205) (lf 3260709) (lf 7674593209172499939340) (lf 1155205)) (node (lf 90068884532266470469812234) (lf 1135023667417153620) (lf 1044932977333436466) (lf 90068884532266470469812234)) (node (lf 12175328519692063694914) (lf 9150404810258172526636) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528037642281) (lf 860288693830090772) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301985295) (lf 3260753) (lf 7305757411287486660628) (lf 5301985295)) (node (lf 7583670313) (lf 1135002771930857488) (lf 891820484265033796) (lf 7583670313)) (node (lf 102157552558725185994768402) (lf 117659421818926) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722695761) (lf 936853736994242598) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6107144219) (lf 3359103) (lf 891813885987192868) (lf 6107144219)) (node (lf 3825639465) (lf 1117024657037197328) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769431) (lf 116560447045686) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543862660726840) (lf 1004423675531460664) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2214830097) (lf 107214061076526) (lf 7674737338654227218470) (lf 2214830097)) (node (lf 680003) (lf 11274715176) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 131956428636256) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 134153976143946) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 846753703007846412) (lf 13355835527)) (node (lf 4094009387) (lf 1135043458626453624) (lf 7674737348549831868472) (lf 4094009387)) (node (lf 43435743043599) (lf 131952938975276) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108474212521) (lf 1044957719029415956) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403094675) (lf 3293529) (lf 1098989369685524500) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 1008906378532012048) (lf 1044942872938086468) (lf 92487031319405306755432466)) (node (lf 8929188018558074372242) (lf 8265105211006091182126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332403) (lf 1004410480452206634) (lf 8255332403) (lf 8255332403))) (node (node (lf 33537050976269) (lf 100066497314832) (lf 936856480001851428) (lf 33537050976269)) (node (lf 103916399648939) (lf 95667980976156) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 138550948364346) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 105015977803836) (lf 8389615675) (lf 8389615675))) (node (node (lf 29140078370853) (lf 119859854393396) (lf 7305739408983605051434) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 7822320299542938452008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 9150566961834990714964) (lf 876647) (lf 876647)) (node (lf 1056889) (lf 134154513014866) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 548869) (lf 3457287) (lf 127558314983528) (lf 548869)) (node (lf 127005875364007) (lf 963880284506996808) (lf 1044928579286925354) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 8043744278822639026216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315726437) (lf 860290892316508172) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3178821) (lf 1044912086612508684) (lf 11476770955)) (node (lf 103365704237196) (lf 1008898681950502928) (lf 134152767340600) (lf 103365704237196)) (node (lf 53331750412305) (lf 927837185984856110) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943787) (lf 122608834625572) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 3228009) (lf 891803990382395428) (lf 117108525670547)) (node (lf 11363464596172608782356) (lf 13825064976) (lf 114356457766992) (lf 11363464596172608782356)) (node (lf 134705007206597) (lf 13422362676) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982863572) (lf 891817741525762098) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8117414157133615939732) (lf 138551552344080) (lf 990907372917112868) (lf 8117414157133615939732)) (node (lf 68723570860061) (lf 131951865233436) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 9298122893429356281928) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 122608700719172) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1335435) (lf 3391773) (lf 846753699786424332) (lf 1335435)) (node (lf 7046897705) (lf 963883583041880142) (lf 8117459203021131530290) (lf 7046897705)) (node (lf 128107132035271) (lf 95669054717996) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 122604942622732) (lf 15638257863) (lf 15638257863))) (node (node (lf 774704907278172292) (lf 3260747) (lf 1098971777499217940) (lf 774704907278172292)) (node (lf 1071961176664260750) (lf 95661001654288) (lf 8560226102284798001212) (lf 1071961176664260750)) (node (lf 131955422773448) (lf 8855274920576303972398) (lf 131955422773448) (lf 131955422773448)) (node (lf 7449731119) (lf 1004396186532397094) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282159239) (lf 3449251) (lf 990885382684229668) (lf 12282159239)) (node (lf 135801968418983) (lf 1008922871206674448) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215052822) (lf 981901273039798324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 134152364744754) (lf 16577781943) (lf 16577781943))) (node (node (lf 1826977) (lf 954870334661230632) (lf 1098976176753754150) (lf 1826977)) (node (lf 1135011022429847708) (lf 7895981175048344272936) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1008927827197329564) (lf 131955623329876) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056863) (lf 134153707708486) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 765688909715030028) (lf 13221601413)) (node (lf 102815948431499) (lf 1080981571400237142) (lf 7305757431078695960632) (lf 102815948431499)) (node (lf 99740291233317385788735498) (lf 109962706092076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820840) (lf 882810540257738772) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892706439) (lf 3195219) (lf 7305793440084505690132) (lf 13892706439)) (node (lf 335889) (lf 426000) (lf 936856480538820676) (lf 335889)) (node (lf 120410953392339) (lf 136351119769646) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 105014501244966) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550643867) (lf 3473791) (lf 101160975794212) (lf 12550643867)) (node (lf 12416639145) (lf 7379454319987958022172) (lf 12416639145) (lf 12416639145)) (node (lf 66526426865737) (lf 131953610063926) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956283625) (lf 134155385372728) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6509830161) (lf 11678277678) (lf 8117504232420335550502) (lf 6509830161)) (node (lf 1728707) (lf 1080956277062271016) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095537232) (lf 138554572243056) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023615) (lf 114362027802704) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1384583) (lf 3506487) (lf 7748515293456293724172) (lf 1384583)) (node (lf 59926403964965) (lf 900805692213133328) (lf 7674755362948341383224) (lf 59926403964965)) (node (lf 114912858300615) (lf 8855364991469339918380) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835670185) (lf 134150351478804) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161207443) (lf 3539291) (lf 945837291514511380) (lf 14161207443)) (node (lf 837769598262853778) (lf 900822184887795728) (lf 8117504250012521594950) (lf 837769598262853778)) (node (lf 51133264076883) (lf 8265123225404600696878) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662547) (lf 105014769680426) (lf 16443662547) (lf 16443662547))) (node (node (lf 85835946946058649289785356) (lf 1335312) (lf 107759387836452) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 837755296490618908) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439131) (lf 116561655005256) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 891820491177246788) (lf 16980599027) (lf 16980599027))) (node (node (lf 88255274414891845003001860) (lf 13087719478) (lf 7674692304856976687146) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 9150485872852442087464) (lf 56630151028807) (lf 56630151028807)) (node (lf 106994141370981130044981282) (lf 9298140915524447191126) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 122610311200856) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 16376127596) (lf 155659)) (node (lf 8486322021408760414342) (lf 1117002671837872200) (lf 7748461271151486107698) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 9298122875837170237480) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1004411577950584844) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624369291) (lf 3293509) (lf 891794094777729044) (lf 13624369291)) (node (lf 3154468903) (lf 783720896249823248) (lf 7748515319844572790844) (lf 3154468903)) (node (lf 62127843385361) (lf 1080959575597154350) (lf 62127843385361) (lf 62127843385361)) (node (lf 1126030764498567338) (lf 122609640030244) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 954848892909928580) (lf 3178861) (lf 91265370996772) (lf 954848892909928580)) (node (lf 31339772796951) (lf 15033171984) (lf 990907372917162066) (lf 31339772796951)) (node (lf 1098999269653364932) (lf 1080973869248479284) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 1004417078058942514) (lf 2023543) (lf 2023543))) (node (node (lf 270363) (lf 878304192388087836) (lf 120952453791780) (lf 270363)) (node (lf 4094009373) (lf 7896161312436369653788) (lf 4094009373) (lf 4094009373)) (node (lf 68725718556701) (lf 9298167929425630068808) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 1004413780866187334) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 936825693676011532) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1117005970372755534) (lf 8117504239017405317170) (lf 15637881001)) (node (lf 14027399365) (lf 9297942734051098345516) (lf 14027399365) (lf 14027399365)) (node (lf 16577781959) (lf 105013292859412) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907278172292) (lf 3408207) (lf 7748434233061047418900) (lf 774704907278172292)) (node (lf 385065) (lf 11677319184) (lf 990895278289256508) (lf 385065)) (node (lf 1728595) (lf 7822320302841473335342) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 1004403883113906214) (lf 16175194287) (lf 16175194287))) (node (node (lf 1515671) (lf 3187075) (lf 828760191729549348) (lf 1515671)) (node (lf 9076653869361651826838) (lf 1080981565829988368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 1080983764853276724) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440295513) (lf 1004410481391730744) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1826971) (lf 1116999921246863400) (lf 1098979475288686630) (lf 1826971)) (node (lf 1564847) (lf 783718697629237288) (lf 1564847) (lf 1564847)) (node (lf 1135030266232471708) (lf 123159664394326) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 14093889000144529899614) (lf 1004418179181199434) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 4764917767) (lf 3457327) (lf 7305739392490930634764) (lf 4764917767)) (node (lf 129204361715851) (lf 1080983768276009050) (lf 7305793459875714990136) (lf 129204361715851)) (node (lf 981897982089117834) (lf 8265042159511796252716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803303) (lf 1004413777510744084) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957261) (lf 3342675) (lf 882786898073387028) (lf 5435957261)) (node (lf 11216124825265393434640) (lf 119852807651344) (lf 8117513256112264724548) (lf 11216124825265393434640)) (node (lf 120410819158163) (lf 9150512897748741242926) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507124957392) (lf 1044957720237375526) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12550627467) (lf 89620666875920) (lf 134152767078436) (lf 12550627467)) (node (lf 136351858475176) (lf 774704901304713244) (lf 136351858475176) (lf 136351858475176)) (node (lf 1794139) (lf 8043744286519220420662) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 1004411581171810364) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1843361) (lf 1008901980485607470) (lf 8560235097389424853030) (lf 1843361)) (node (lf 11953940565910847266882) (lf 8264961092519480180776) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1153045214564942032) (lf 8265105228598277226574) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445859000902036996286) (lf 1044957723055947856) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13490266245) (lf 3391803) (lf 7674737324360576057356) (lf 13490266245)) (node (lf 3020201997) (lf 1008892084880637968) (lf 7748569360841078079544) (lf 3020201997)) (node (lf 131405532717255) (lf 8265105209906579554348) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150634525732254580904) (lf 122606686879780) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 990873288056700948) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 1008908577555300368) (lf 945864779305205830) (lf 8929061901273685835922)) (node (lf 51132995624981) (lf 9298167915131978907694) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 1044940128319766570) (lf 16846315731) (lf 16846315731))) (node (node (lf 103914386186381) (lf 116559171977232) (lf 108857557303332) (lf 103914386186381)) (node (lf 7010609527555859234970) (lf 100066027552796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407790235) (lf 131954818023496) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 1004413780731969604) (lf 16846315739) (lf 16846315739))) (node (node (lf 30239724199943) (lf 981891933365026870) (lf 882798991359115306) (lf 30239724199943)) (node (lf 47834057990151) (lf 117659019165736) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 9298276023513268551766) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 12818677848) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 7231790286609372577804) (lf 1204357)) (node (lf 31338833174565) (lf 14228676692) (lf 846774592386596914) (lf 31338833174565)) (node (lf 48933703852101) (lf 9150593959243499175976) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 1004418175020449804) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559941) (lf 3227975) (lf 1044916484390027284) (lf 15944059559941)) (node (lf 61026049810471) (lf 11543085072) (lf 7453376421863937851452) (lf 61026049810471)) (node (lf 12396716465226540187664) (lf 8264961095818015064110) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13429734148749317144620) (lf 122610311200804) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5838659591) (lf 3342701) (lf 134151558971428) (lf 5838659591)) (node (lf 65424633258023) (lf 954876376337989648) (lf 1098999269451071570) (lf 65424633258023)) (node (lf 1761367) (lf 14630469684) (lf 1761367) (lf 1761367)) (node (lf 113038991888536552793096246) (lf 122607492595762) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 221207) (lf 963877533110681628) (lf 1044956066809085988) (lf 221207)) (node (lf 68723570810909) (lf 9298239962830412316700) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766869) (lf 119860592590926) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606975676) (lf 108864469663814) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 1044912086343516172) (lf 4630618117)) (node (lf 32438747488267) (lf 981901280086278228) (lf 1098993769745367090) (lf 32438747488267)) (node (lf 1663051) (lf 1080958476085526572) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 860280997248581652) (lf 1908841) (lf 1908841))) (node (node (lf 3154255887) (lf 3539279) (lf 7674674278363839266836) (lf 3154255887)) (node (lf 925743) (lf 981880382318559248) (lf 1098999267974676540) (lf 925743)) (node (lf 63227623530515) (lf 9150485876150976970798) (lf 63227623530515) (lf 63227623530515)) (node (lf 16040911023) (lf 1004410480183771174) (lf 16040911023) (lf 16040911023))) (node (node (lf 101165808402580) (lf 3416479) (lf 97862440861732) (lf 101165808402580)) (node (lf 31339772813353) (lf 1080983764853276688) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 109963377180726) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 1004417078461595704) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1564815) (lf 927848737165393964) (lf 7674728331454972461094) (lf 1564815)) (node (lf 1597507) (lf 8855220874082240544808) (lf 1597507) (lf 1597507)) (node (lf 778327) (lf 123159932829786) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1004423676739420234) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1237127) (lf 3195187) (lf 828739304498331660) (lf 1237127)) (node (lf 8633913990596238000266) (lf 1080987068958376032) (lf 8117450199120411656248) (lf 8633913990596238000266)) (node (lf 1695823) (lf 116559775957036) (lf 1695823) (lf 1695823)) (node (lf 136905372803301) (lf 122605479329812) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5570207763) (lf 3473751) (lf 8117459186528457113620) (lf 5570207763)) (node (lf 63225878454323) (lf 138546787024912) (lf 1044942872669519940) (lf 63225878454323)) (node (lf 133605092909203) (lf 8265096203806836424750) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 134155385225254) (lf 1990771) (lf 1990771))) (node (node (lf 1286173) (lf 107213926793232) (lf 103361341259812) (lf 1286173)) (node (lf 67623924949035) (lf 783712100559470620) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398212635) (lf 119859250413626) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 122608163684412) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 1597492) (lf 8560280133385698639910) (lf 417827)) (node (lf 11953940565910645915652) (lf 8264979106917989695528) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1153045214564843680) (lf 8265105231896812109908) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067553) (lf 122609640079442) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1006739467) (lf 3277117) (lf 936825694213242892) (lf 1006739467)) (node (lf 7315234829) (lf 774711497837576208) (lf 936849884811231288) (lf 7315234829)) (node (lf 8781650092566125297806) (lf 8855446056262632734764) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976939) (lf 122607492284452) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182836931262867980292) (lf 3539297) (lf 1098999265290321940) (lf 10182836931262867980292)) (node (lf 33538661834789) (lf 927851479636181008) (lf 134153706864710) (lf 33538661834789)) (node (lf 48933972254741) (lf 900819985864507444) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028083) (lf 134153237774378) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121506840682637) (lf 119857706909712) (lf 134153706717220) (lf 121506840682637)) (node (lf 9224227823600260169882) (lf 109961632350236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 7896161336625625464904) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 107758515585092) (lf 16846119099) (lf 16846119099))) (node (node (lf 88859811084653856798556166) (lf 13087752250) (lf 891806190613872682) (lf 88859811084653856798556166)) (node (lf 118211393167559) (lf 136350717116456) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 105012755988492) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 16376389720) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 134155183317084) (lf 90117)) (node (lf 100616656707719) (lf 1135014320964337722) (lf 990885382684606506) (lf 100616656707719)) (node (lf 7896134315035445444742) (lf 8265096200508301541416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990819) (lf 860285394758287372) (lf 1990819) (lf 1990819))) (node (node (lf 5033517067) (lf 3506497) (lf 1044912086343942156) (lf 5033517067)) (node (lf 103915460059277) (lf 11274616848) (lf 990893079266000952) (lf 103915460059277)) (node (lf 62127843434569) (lf 837765192095268910) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255266891) (lf 107764957872164) (lf 8255266891) (lf 8255266891))) (node (node (lf 10182981059645553156100) (lf 3342691) (lf 828753594659684388) (lf 10182981059645553156100)) (node (lf 31339638464533) (lf 1080973869248479248) (lf 134153975300170) (lf 31339638464533)) (node (lf 134704470319301) (lf 1008908577555300404) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205973) (lf 1004406082942500914) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121508719730829) (lf 136350381572112) (lf 114356457701412) (lf 121508719730829)) (node (lf 8389107771) (lf 117658213859356) (lf 8389107771) (lf 8389107771)) (node (lf 53332555816989) (lf 8265105225299742343240) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227422780) (lf 1044942872669577284) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1335431) (lf 3293461) (lf 747674506507878412) (lf 1335431)) (node (lf 3825541157) (lf 16107724912) (lf 1098986073163857970) (lf 3825541157)) (node (lf 12101532535098593321030) (lf 6715398563727063498796) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 6912794663) (lf 1044940126306500620) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887652997286160605188) (lf 3162443) (lf 1098969578475929620) (lf 9887652997286160605188)) (node (lf 131403384938639) (lf 1080958476085461008) (lf 7748542341442337062972) (lf 131403384938639)) (node (lf 132506252353737) (lf 7822257252446690033710) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211023) (lf 16376127524) (lf 7584211023) (lf 7584211023))) (node (node (lf 1761431) (lf 3375481) (lf 936842186350477348) (lf 1761431)) (node (lf 101717107859607) (lf 1117005965339246608) (lf 134155988697176) (lf 101717107859607)) (node (lf 65426781003847) (lf 963883575726948404) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880279) (lf 105015306715186) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319063) (lf 1135014318951071772) (lf 8560054953404329705510) (lf 1319063)) (node (lf 103916332482716) (lf 7379472340983537303592) (lf 103916332482716) (lf 103916332482716)) (node (lf 139103322218653) (lf 117661971955796) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 1044957722384859206) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1220741) (lf 3309861) (lf 8560036924712169029644) (lf 1220741)) (node (lf 102816082665643) (lf 981902379597906006) (lf 1099005864373452850) (lf 102816082665643)) (node (lf 12175256455500754599946) (lf 102266124582956) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129453998121) (lf 1004403881905946644) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222795) (lf 3293521) (lf 7748479269057321205780) (lf 11745222795)) (node (lf 368657) (lf 100059182432272) (lf 8560181070686570725444) (lf 368657)) (node (lf 102158438002440724053245970) (lf 119858445107246) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194665) (lf 1004417077253636134) (lf 7584194665) (lf 7584194665))) (node (node (lf 6107389979) (lf 3383707) (lf 909828284765110308) (lf 6107389979)) (node (lf 8120639541) (lf 1135039055815114768) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882121) (lf 117659958689846) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 105015709368376) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270365) (lf 878301994572759086) (lf 8560181054193896308774) (lf 270365)) (node (lf 1614019) (lf 927833887449972776) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 136354475212896) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 134153975357514) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 7305793435686459179020) (lf 11208417415)) (node (lf 3020251149) (lf 85765396856848) (lf 891813887195267128) (lf 3020251149)) (node (lf 100949364644900102929465358) (lf 136350985551916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905372803273) (lf 105013293449236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013707411) (lf 3359067) (lf 8560226080294565445652) (lf 12013707411)) (node (lf 102816619585683) (lf 1080963973643681808) (lf 134153572810820) (lf 102816619585683)) (node (lf 8929206032956583854226) (lf 8855401021365870575662) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 1004411579963850794) (lf 7718199347) (lf 7718199347))) (node (node (lf 51129237020685) (lf 107214597963792) (lf 945863679390810148) (lf 51129237020685)) (node (lf 103916399648923) (lf 8264925057125391384604) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 8043744288718243676218) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332443) (lf 122608163848252) (lf 8255332443) (lf 8255332443))) (node (node (lf 88253503491431971867082756) (lf 123158389325876) (lf 7674674290458467172394) (lf 88253503491431971867082756)) (node (lf 1026937276495052932) (lf 7896107275837910876200) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942183) (lf 9150593983432754987092) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 134154512228434) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 90119) (lf 3178765) (lf 134155989409896) (lf 90119)) (node (lf 6715398561535624495238) (lf 1008916280780783688) (lf 7231952437086679138354) (lf 6715398561535624495238)) (node (lf 1646665) (lf 8265105207707556298792) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1004406080392364044) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3195205) (lf 134149814714380) (lf 13624254603)) (node (lf 103365704237196) (lf 1080956277062172688) (lf 1044936275868319800) (lf 103365704237196)) (node (lf 62127843434513) (lf 954858784151732270) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250187) (lf 111063492804644) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537312389) (lf 3260777) (lf 909818389160312868) (lf 10537312389)) (node (lf 11363464596172608667668) (lf 14227767312) (lf 1044949470007853136) (lf 11363464596172608667668)) (node (lf 121510330671253) (lf 954873077803057204) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117027414004498644) (lf 1004411580500721714) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8117414157133615939724) (lf 878294296783290396) (lf 1044950569250865188) (lf 8117414157133615939724)) (node (lf 4094074925) (lf 136349911810076) (lf 4094074925) (lf 4094074925)) (node (lf 68725987057749) (lf 8265123239698251857992) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245757) (lf 134153573490756) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1597579) (lf 3440925) (lf 882782497342259212) (lf 1597579)) (node (lf 12416524455) (lf 1008919577168183374) (lf 1098987172675502130) (lf 12416524455)) (node (lf 14027399367) (lf 8264925065921484406828) (lf 14027399367) (lf 14027399367)) (node (lf 15638257831) (lf 134153237528588) (lf 15638257831) (lf 15638257831))) (node (node (lf 85771370446980) (lf 3293515) (lf 6789203541226405904404) (lf 85771370446980)) (node (lf 1071961176664227982) (lf 819750793317302288) (lf 936852083834486844) (lf 1071961176664227982)) (node (lf 131956429430990) (lf 9150422825756193669166) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194347) (lf 860285396503117862) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429642887) (lf 3473785) (lf 1044928579017981988) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 1080980466318344208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 1080980466318344244) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 134155385323570) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269911) (lf 963877533915988008) (lf 7674674288259443916838) (lf 1269911)) (node (lf 138551150084252) (lf 8264916056523206393896) (lf 138551150084252) (lf 138551150084252)) (node (lf 9298167940976811344028) (lf 136353669906516) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1007735) (lf 134153706922054) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 801717706734059532) (lf 13221666949)) (node (lf 129205167038635) (lf 1117010368419266646) (lf 846777890921480248) (lf 129205167038635)) (node (lf 129207314800843) (lf 7600959372857044434988) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807456308923179341512744) (lf 1004410478975811604) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892968591) (lf 3227987) (lf 7748515297854340235284) (lf 13892968591)) (node (lf 925737) (lf 113254932578320) (lf 8560226106682844512324) (lf 925737)) (node (lf 133605092925651) (lf 138550143057966) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419314385) (lf 122606687289382) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14698127515) (lf 3506559) (lf 990893079265738788) (lf 14698127515)) (node (lf 136901614297257) (lf 92369446043676) (lf 136901614297257) (lf 136901614297257)) (node (lf 66526963769417) (lf 136351656640566) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641238713) (lf 882810542942093372) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 794657) (lf 13087653934) (lf 8560226090190170095654) (lf 794657)) (node (lf 1613893) (lf 1134999473396023336) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095537184) (lf 138555109113976) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 122609505861712) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1646727) (lf 3522871) (lf 882782498684698636) (lf 1646727)) (node (lf 59927477723179) (lf 10469212176) (lf 7748542339243313807416) (lf 59927477723179)) (node (lf 131405666967751) (lf 7896161321232462676012) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150666052579048063176) (lf 134155385077780) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013756563) (lf 3318163) (lf 8117513229723985657876) (lf 12013756563)) (node (lf 1089973376620322978) (lf 12482723856) (lf 8560226107782356140102) (lf 1089973376620322978)) (node (lf 48933972369477) (lf 8855419035764380090414) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 122606955724842) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663781805736280084) (lf 1597456) (lf 134153572483108) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 10469408796) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 117661166649416) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 891820484734795844) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414894044026257412) (lf 927848737836482614) (lf 846770195682263082) (lf 88255274414894044026257412)) (node (lf 43435608825863) (lf 9298059825442386935848) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892581) (lf 8855446079352376918102) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 127556167467096) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 16375447647) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1135017070347386952) (lf 828760193877082162) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 8265123222106065813544) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 909832137485139980) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3342661) (lf 936830091722522644) (lf 13624500363)) (node (lf 7449468971) (lf 94561490010128) (lf 882808886963765308) (lf 7449468971)) (node (lf 62128917192721) (lf 100067235512366) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727060930605) (lf 12818513956) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 3195245) (lf 990883183660941348) (lf 1237015)) (node (lf 31339772698647) (lf 16107044880) (lf 1044950569250914386) (lf 31339772698647)) (node (lf 990909030104334484) (lf 13825065012) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 945860937054306354) (lf 8121147479) (lf 8121147479))) (node (node (lf 270359) (lf 900827138327379996) (lf 127550328864804) (lf 270359)) (node (lf 8389107757) (lf 8043735265026314502172) (lf 8389107757) (lf 8389107757)) (node (lf 123709890978005) (lf 9298276015816687157320) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224522429) (lf 936857586962661446) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1089541) (lf 3408159) (lf 945832893064970252) (lf 1089541)) (node (lf 127555698237606) (lf 1135020368882270286) (lf 1098992670233722930) (lf 127555698237606)) (node (lf 15638012101) (lf 837764092583641132) (lf 15638012101) (lf 15638012101)) (node (lf 16577781927) (lf 122605478903828) (lf 16577781927) (lf 16577781927))) (node (node (lf 94568470126724) (lf 3440975) (lf 801722103438393364) (lf 94568470126724)) (node (lf 3154452497) (lf 927837185984806928) (lf 1044938474623008828) (lf 3154452497)) (node (lf 50033618231379) (lf 7896107279136445759534) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 860290894061338662) (lf 16040943823) (lf 16040943823))) (node (node (lf 1319061) (lf 3219847) (lf 891810587452260388) (lf 1319061)) (node (lf 9076653868811560468630) (lf 1117010363385823248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1080987063388209204) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440295481) (lf 1004411580903374904) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237135) (lf 1135014319756378152) (lf 7674692302657953431590) (lf 1237135)) (node (lf 499769) (lf 6715398561528040243240) (lf 499769) (lf 499769)) (node (lf 1826911) (lf 131955757547606) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 111063492919370) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 7674674273965792755724) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 1117012567442522202) (lf 7674728341350577111096) (lf 6862972516324592599178)) (node (lf 1053955576127045770) (lf 8855337969871575646252) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789404873) (lf 1004417076045676564) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10035389081661512728588) (lf 3359063) (lf 1098986071150592020) (lf 10035389081661512728588)) (node (lf 1466419) (lf 123151745187856) (lf 945863681135755332) (lf 1466419)) (node (lf 133604958691475) (lf 9298086850338686091310) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541456) (lf 105014501408806) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14698111115) (lf 107212852920336) (lf 891816085010481188) (lf 14698111115)) (node (lf 1531963) (lf 94568469331996) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 8265105215404137693238) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 1004413780195098684) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 303139) (lf 1008913530592428078) (lf 990883183661350950) (lf 303139)) (node (lf 11953868501719538221060) (lf 8855256902879259574312) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1013431976714698912) (lf 8855401038958056620110) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105473) (lf 122609506025552) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1646761) (lf 3440955) (lf 891789697939456012) (lf 1646761)) (node (lf 7315234853) (lf 1080949679992307728) (lf 936849883469054008) (lf 7315234853)) (node (lf 113813078204559) (lf 8855401020266358947884) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150666052579047833768) (lf 105014769303588) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1220629) (lf 3473761) (lf 1044916484390453268) (lf 1220629)) (node (lf 33538930286643) (lf 1080966172666970128) (lf 1098993771087544390) (lf 33538930286643)) (node (lf 46734814781461) (lf 9150666020136072118318) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 1044957720505810986) (lf 16846315699) (lf 16846315699))) (node (node (lf 121506572230797) (lf 116561319460880) (lf 990900775847247908) (lf 121506572230797)) (node (lf 9224227824150620029098) (lf 102265050841116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 136352864600136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 1004417079266902084) (lf 16846315707) (lf 16846315707))) (node (node (lf 56628540203047) (lf 1008913531129298998) (lf 8560172049193664806954) (lf 56628540203047)) (node (lf 98531217821735768226848834) (lf 119858042454056) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 107764958093380) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 14966161496) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 7305577262904345001996) (lf 1335429)) (node (lf 57727112241189) (lf 14362894422) (lf 1098981675117281330) (lf 57727112241189)) (node (lf 57729796874309) (lf 9298167911833444024360) (lf 57729796874309) (lf 57729796874309)) (node (lf 134155989721284) (lf 105012756414476) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 80999653353768227677749252) (lf 3260743) (lf 134150350995476) (lf 80999653353768227677749252)) (node (lf 11142328842320922066958) (lf 927836086473162768) (lf 7748524327043827548220) (lf 11142328842320922066958)) (node (lf 12396716473473078722576) (lf 8855256906177794457646) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13429788193594314407980) (lf 127556167467044) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5838921751) (lf 3285391) (lf 828755793682972708) (lf 5838921751)) (node (lf 11437512781245968695334) (lf 963883575726948368) (lf 134154512334930) (lf 11437512781245968695334)) (node (lf 48934106587207) (lf 15033172020) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 990896933328093234) (lf 16712130803) (lf 16712130803))) (node (node (lf 221199) (lf 981891931620196380) (lf 134155183292452) (lf 221199)) (node (lf 95509714816837451367415836) (lf 6420241649148895789096) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 121510733455517) (lf 123159127523406) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345000124) (lf 108858027212870) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 76973061996556) (lf 2483200005)) (node (lf 58827831894059) (lf 1008922877850550356) (lf 990889780731117618) (lf 58827831894059)) (node (lf 58829979639883) (lf 1135001672419278892) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642343) (lf 1004396185324437524) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301739535) (lf 3178833) (lf 7748461254658811691028) (lf 5301739535)) (node (lf 7583686673) (lf 1008901980485435408) (lf 1044938474891575356) (lf 7583686673)) (node (lf 63228026216531) (lf 9298059828740921819182) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 891817740720455718) (lf 16040714415) (lf 16040714415))) (node (node (lf 1269787) (lf 3441021) (lf 97863783039012) (lf 1269787)) (node (lf 66524279136309) (lf 1080987063388209168) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603593) (lf 7822320307239519846454) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872528070710259417176) (lf 1004418177973239864) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1826959) (lf 981891932693938220) (lf 882796792335859750) (lf 1826959)) (node (lf 565315) (lf 819747494782468136) (lf 565315) (lf 565315)) (node (lf 778319) (lf 131956025983066) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 1044946177043005514) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1368199) (lf 3277107) (lf 7305757406889440149516) (lf 1368199)) (node (lf 8633913991695749628042) (lf 1117015865977405536) (lf 8560172056890246201400) (lf 8633913991695749628042)) (node (lf 44535523139655) (lf 117659287601196) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789388489) (lf 990896931314827284) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5570453523) (lf 3490135) (lf 1098987170662236180) (lf 5570453523)) (node (lf 63225878470707) (lf 12214255632) (lf 107759388000324) (lf 63225878470707)) (node (lf 133605361344659) (lf 8855392014166615818286) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896979) (lf 860285396771553322) (lf 7986896979) (lf 7986896979))) (node (node (lf 33537051025421) (lf 107214061027344) (lf 134153035546660) (lf 33537051025421)) (node (lf 11584825526706189451290) (lf 6715398554930970476572) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 67626072694859) (lf 123157785346106) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 990896933999181884) (lf 8389615731) (lf 8389615731))) (node (node (lf 1368227) (lf 113262784528436) (lf 1044926380263669798) (lf 1368227)) (node (lf 1026937276696404162) (lf 8855274917277769089064) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 843877) (lf 8855401042256591503444) (lf 843877) (lf 843877)) (node (lf 1056893) (lf 1004423677276291154) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1812045835) (lf 3350935) (lf 8560226075896518934540) (lf 1812045835)) (node (lf 33538124849165) (lf 783718697226534928) (lf 1098992670636376120) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 9150593961442522431532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255283307) (lf 105015708942372) (lf 8255283307) (lf 8255283307))) (node (node (lf 10182981046450943836164) (lf 3162467) (lf 1044916484659019796) (lf 10182981046450943836164)) (node (lf 33538661834773) (lf 954873077803057168) (lf 945866978328461386) (lf 33538661834773)) (node (lf 51132995510293) (lf 12214255668) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320661) (lf 134155385258026) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121508719763613) (lf 119859854393360) (lf 111056580591652) (lf 121508719763613)) (node (lf 1548349) (lf 7896107269240841109532) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 8043735289215570313288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 122608700555332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88859811120682653817520134) (lf 954870335869190202) (lf 1098987172138631210) (lf 88859811120682653817520134)) (node (lf 113812943986823) (lf 138549740404776) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892515) (lf 122604942032908) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 1044956072647655516) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 134155385667676) (lf 155653)) (node (lf 127005875314855) (lf 13423370312) (lf 93465736839210) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 8855392010868080934952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 1004400582834143244) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3522881) (lf 76973062422540) (lf 9597722763)) (node (lf 12617883818) (lf 927833887449874448) (lf 1044936275599753272) (lf 12617883818)) (node (lf 44535523123217) (lf 900815587817979950) (lf 44535523123217) (lf 44535523123217)) (node (lf 7181262891) (lf 122608700391460) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537312403) (lf 3178857) (lf 846767993437601828) (lf 10537312403)) (node (lf 33538661720085) (lf 1117002666804314128) (lf 8117513262709334491216) (lf 33538661720085)) (node (lf 117112149942421) (lf 1080966172666970164) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 882810542271004722) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6936696433977169445004) (lf 136352529055760) (lf 134154377887780) (lf 6936696433977169445004)) (node (lf 33539064504349) (lf 119857237147676) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605909) (lf 8855401035659521736776) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 1044957722250641476) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597575) (lf 3326229) (lf 765688905285795852) (lf 1597575)) (node (lf 7046766629) (lf 16644595832) (lf 7674737345251296985138) (lf 7046766629)) (node (lf 114912455614661) (lf 6862972516317008347180) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 1044957718492545036) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 3195211) (lf 7305676346494193844244) (lf 95118293049483)) (node (lf 855780147877691534) (lf 1116987273641295888) (lf 909830484728037436) (lf 855780147877691534)) (node (lf 1080987069898670280) (lf 7896044228741662457902) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584210991) (lf 16375341092) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282159251) (lf 3408249) (lf 945849385739436068) (lf 12282159251)) (node (lf 135802102669479) (lf 1135020364117164048) (lf 16375447640) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 1080977167783411764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880247) (lf 122607492759602) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319055) (lf 900827139132686376) (lf 765703203366191142) (lf 1319055)) (node (lf 138551150198956) (lf 94569274638376) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103053717661) (lf 119860995244116) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056887) (lf 108864469827654) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1613957) (lf 3326245) (lf 747674511205515276) (lf 1613957)) (node (lf 96218878664843) (lf 1008923977362178134) (lf 134152364851250) (lf 96218878664843)) (node (lf 12175328513094792527882) (lf 8855274919476792344620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66527500509225) (lf 860290892853379092) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892706443) (lf 3342673) (lf 846758099712180244) (lf 13892706443)) (node (lf 925741) (lf 102258474123280) (lf 1098987173883461700) (lf 925741)) (node (lf 102158438020455122562727954) (lf 123156980039726) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584194641) (lf 945860936248999974) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537361555) (lf 3408255) (lf 936849882931986468) (lf 10537361555)) (node (lf 8120639529) (lf 1135043453861691408) (lf 8120639529) (lf 8120639529)) (node (lf 53332287332425) (lf 119858981978166) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872528070709319761976) (lf 122607895412792) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 6509830173) (lf 900815587817930787) (lf 8560199068592405823526) (lf 6509830173)) (node (lf 1630403) (lf 963862685005807656) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 138553498501216) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 134155385520202) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 7453367388276404027404) (lf 13355901063)) (node (lf 7315234859) (lf 819740897712504848) (lf 8560181064089500958776) (lf 7315234859)) (node (lf 100949364644900102929432590) (lf 138550008840236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803241) (lf 122605479493652) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161191059) (lf 3391835) (lf 936830093601931284) (lf 14161191059)) (node (lf 133602945163411) (lf 1116992771199516688) (lf 1098989373040967750) (lf 133602945163411)) (node (lf 8929206034056095482002) (lf 9150548926545760272430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 1004413778987139114) (lf 16577896691) (lf 16577896691))) (node (node (lf 51131384569877) (lf 102265520603152) (lf 107758045659172) (lf 51131384569877)) (node (lf 138001394393267) (lf 8855220867485170778140) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 9298167921729048674362) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266875) (lf 134153237921852) (lf 8255266875) (lf 8255266875))) (node (node (lf 88255274414894044227608610) (lf 138551552344116) (lf 7748461266753439596586) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 8265042157312772997160) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 8265123247394833252438) (lf 942187) (lf 942187)) (node (lf 1056881) (lf 134155385585746) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 134155988697183) (lf 155655)) (node (lf 8486322024707362447522) (lf 1080973872671359048) (lf 7305739413381651562546) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 8855401018067335692328) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 882810539720867852) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3227973) (lf 747678904554389524) (lf 11476787339)) (node (lf 12617883788) (lf 1116985074618007568) (lf 134152767504440) (lf 12617883788)) (node (lf 62128917192777) (lf 963865983540690990) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846250155) (lf 122609103093796) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295474325) (lf 3309929) (lf 936839987327189028) (lf 14295474325)) (node (lf 1499191) (lf 14362001424) (lf 1099005866386718800) (lf 1499191)) (node (lf 134705007206549) (lf 963880277192015924) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513980628) (lf 1004413779524010034) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414155484147122316) (lf 107212853116956) (lf 115455969345572) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 138548935098396) (lf 4094074909) (lf 4094074909)) (node (lf 53332555767837) (lf 9150566955237920948296) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067049149) (lf 134153572704324) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335443) (lf 3490077) (lf 891789696731217932) (lf 1335443)) (node (lf 128105521160359) (lf 1008919579315667022) (lf 1098989371698790450) (lf 128105521160359)) (node (lf 15638012103) (lf 8855220876281263800364) (lf 15638012103) (lf 15638012103)) (node (lf 16040911047) (lf 134149814607884) (lf 16040911047) (lf 16040911047))) (node (node (lf 94567463469188) (lf 3342667) (lf 7305712375291212873748) (lf 94567463469188)) (node (lf 8781505959233624260750) (lf 837765192095219728) (lf 945859281747066940) (lf 8781505959233624260750)) (node (lf 1080987069898670280) (lf 109962840309806) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194343) (lf 1004400584578973734) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429905047) (lf 3506553) (lf 93465736462372) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 1117009263874179088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 1008923970718318644) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 1004406083345154104) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269903) (lf 1008913530189774888) (lf 828753596807315494) (lf 1269903)) (node (lf 1564859) (lf 9150359772062875484200) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520860) (lf 138552693194836) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007727) (lf 134155385487430) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1105927) (lf 3162411) (lf 1098976175008923660) (lf 1105927)) (node (lf 102816082649227) (lf 1135024766928781398) (lf 8560136028093227171896) (lf 102816082649227)) (node (lf 120410416439435) (lf 7822320301741961707564) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751456828358694338600) (lf 1004411578487455764) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927837190347636870) (lf 3277139) (lf 882786896731209748) (lf 927837190347636870)) (node (lf 7583637521) (lf 116553870114832) (lf 936856481880997956) (lf 7583637521)) (node (lf 118211795902611) (lf 7896134300734210031662) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731804368) (lf 1004423674323501094) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550627475) (lf 3539327) (lf 1044936275599491108) (lf 12550627475)) (node (lf 16711622839) (lf 8264898035527627112476) (lf 16711622839) (lf 16711622839)) (node (lf 12691792317210438565960) (lf 138550679928886) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153058410315284712) (lf 1004410481660166204) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1319069) (lf 963877534318641198) (lf 936839989206581286) (lf 1319069)) (node (lf 55531042054213) (lf 7379517376979811090472) (lf 55531042054213) (lf 55531042054213)) (node (lf 106390194929471084095471648) (lf 7896161339924160348238) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958079) (lf 990906280049344592) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1384581) (lf 3277113) (lf 8560172032700990390284) (lf 1384581)) (node (lf 59926403964941) (lf 927827290380009488) (lf 909828285704781880) (lf 59926403964941)) (node (lf 114912858267791) (lf 8855392013067104190508) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579048063144) (lf 105014500835364) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161240211) (lf 3375457) (lf 945837292856688660) (lf 14161240211)) (node (lf 1089971177395601554) (lf 927843783054671888) (lf 936857581392625734) (lf 1089971177395601554)) (node (lf 48933972369429) (lf 8855446057362144362542) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 990896932791222314) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663781805736280076) (lf 113260637044752) (lf 909835981346619428) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 1080949679992504348) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733373595) (lf 119860189937736) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 1004411581708681284) (lf 16980599003) (lf 16980599003))) (node (node (lf 1368103) (lf 954870335600754742) (lf 7453367404769078444074) (lf 1368103)) (node (lf 56630687899719) (lf 113260972589096) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925349) (lf 9150593984532266614870) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 127550328922200) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 16376389740) (lf 1106053)) (node (lf 1384489) (lf 13826023502) (lf 1098979476093993010) (lf 1384489)) (node (lf 57729796874311) (lf 8855419032465845207080) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 1004413776973873164) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 945837291111481364) (lf 7453250302387237781643)) (node (lf 7449468967) (lf 819749693805658128) (lf 8560172059089269456956) (lf 7449468967)) (node (lf 12396716473473078771784) (lf 7822239238048180518958) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13429788193594314408036) (lf 14965997604) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5838659603) (lf 3244397) (lf 1044926379994693668) (lf 5838659603)) (node (lf 65424767508519) (lf 16643981328) (lf 115455969394770) (lf 65424767508519)) (node (lf 1098995421161226388) (lf 14227767348) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147447) (lf 1004418177570586674) (lf 8121147447) (lf 8121147447))) (node (node (lf 270351) (lf 13087506460) (lf 7248478244) (lf 270351)) (node (lf 8389107741) (lf 8043744272225569259548) (lf 8389107741) (lf 8389107741)) (node (lf 139103322218715) (lf 116562057658446) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 1004417079401119814) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 76971719819276) (lf 1409392645)) (node (lf 1400875) (lf 963886874261880867) (lf 945853784188928050) (lf 1400875)) (node (lf 15638077641) (lf 11543150636) (lf 15638077641) (lf 15638077641)) (node (lf 15503777959) (lf 860278798225293332) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3457359) (lf 1098976175545794580) (lf 1171471)) (node (lf 7583686697) (lf 954858784151683088) (lf 103361341489212) (lf 7583686697)) (node (lf 63227757764691) (lf 8265042160611307880494) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040943791) (lf 1004406082137194534) (lf 16040943791) (lf 16040943791))) (node (node (lf 1515669) (lf 3375485) (lf 936846584397053988) (lf 1515669)) (node (lf 1515577) (lf 1135024762163740688) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 1135030259721961524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621024345) (lf 1004413779926663224) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1564823) (lf 107213926858796) (lf 846767995316830246) (lf 1564823)) (node (lf 1056825) (lf 6862972514117985091624) (lf 1056825) (lf 1056825)) (node (lf 794719) (lf 136353804124246) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 122609103208522) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9666409167489918418951) (lf 3244337) (lf 7748461250260765179916) (lf 9666409167489918418951)) (node (lf 8633913991695816810658) (lf 1135026965952036954) (lf 7748515317645549535288) (lf 8633913991695816810658)) (node (lf 1053962173196812426) (lf 9150485875051465343020) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789404841) (lf 1004418175557320724) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1204243) (lf 3408215) (lf 7453376399873705295892) (lf 1204243)) (node (lf 32439284441139) (lf 131948911951888) (lf 1098993770953326660) (lf 32439284441139)) (node (lf 133605361377491) (lf 7896161322331974303790) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731804368) (lf 122606687453222) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14698373275) (lf 107213658325008) (lf 103359999082532) (lf 14698373275)) (node (lf 33539064487979) (lf 8855211860285916020764) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626206978131) (lf 9150548930943806783542) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058410315186360) (lf 1004418178241675324) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 319523) (lf 1116999921649516590) (lf 1044926379995103270) (lf 319523)) (node (lf 11953940559313576148996) (lf 7379535391378320605224) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214564941984) (lf 9150593980134220103758) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 134155385569360) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 109962438164612) (lf 3506491) (lf 891789699281633292) (lf 109962438164612)) (node (lf 4094009357) (lf 1116978477548142608) (lf 8117504242315940200504) (lf 4094009357)) (node (lf 8781650092566125297862) (lf 9150548925446248644652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150666052578913616040) (lf 122606955348004) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 29139004465171) (lf 3490145) (lf 81371108933652) (lf 29139004465171)) (node (lf 31339638579237) (lf 1116994970222805008) (lf 990900775847395398) (lf 31339638579237)) (node (lf 51133264076869) (lf 9298239972726016966702) (lf 51133264076869) (lf 51133264076869)) (node (lf 16309182643) (lf 105014769844266) (lf 16309182643) (lf 16309182643))) (node (node (lf 121508719730843) (lf 117658683621392) (lf 1044943972181000228) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 8855274910680699322396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191345281055680184474) (lf 138551887888456) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 1004418178778546244) (lf 16846250203) (lf 16846250203))) (node (node (lf 56628003266567) (lf 1080963977066709046) (lf 882798992701292586) (lf 56628003266567)) (node (lf 98531217785703672605851654) (lf 123156577386536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 860268902083624972) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 16376127576) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3391763) (lf 7748299120674179547148) (lf 1597573)) (node (lf 3825541159) (lf 14631329882) (lf 7305793456577180106802) (lf 3825541159)) (node (lf 57730333745221) (lf 9150666016837537234984) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 122604942458892) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 3293511) (lf 7231871355800711905300) (lf 9887652990688889487364)) (node (lf 96218744414351) (lf 954857684640038928) (lf 891816086218522684) (lf 96218744414351)) (node (lf 123709085573321) (lf 9150404811357684154414) (lf 123709085573321) (lf 123709085573321)) (node (lf 13429788191944845590572) (lf 127558314950692) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1237139) (lf 3482023) (lf 846770192460890148) (lf 1237139)) (node (lf 11437512781245968695318) (lf 981897974504865808) (lf 1044956066809086040) (lf 11437512781245968695318)) (node (lf 65426915254355) (lf 16107044916) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130791) (lf 1004423675128807474) (lf 16712130791) (lf 16712130791))) (node (node (lf 188431) (lf 1008913529384468508) (lf 127550597431332) (lf 188431)) (node (lf 103916399599773) (lf 774711498374479912) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053766813) (lf 131955220676686) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606779068) (lf 122608834773062) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 134149814124556) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 1080980471888609364) (lf 134152364687410) (lf 90068884532267570048622626)) (node (lf 50033081278475) (lf 100067101294636) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642341) (lf 860285395295158292) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301723147) (lf 3211601) (lf 828743701202665492) (lf 5301723147)) (node (lf 368681) (lf 1080959575597105168) (lf 1099005865044541500) (lf 368681)) (node (lf 50033618214931) (lf 113261375242286) (lf 50033618214931) (lf 50033618214931)) (node (lf 8855513644349823500462) (lf 1004411579695415334) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1946378259) (lf 3506557) (lf 134152364376100) (lf 1946378259)) (node (lf 3825655849) (lf 1117015860944044048) (lf 3825655849) (lf 3825655849)) (node (lf 66526426882133) (lf 7896107283534492270646) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259417144) (lf 105015709204536) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8191210140627507527822) (lf 1080958479508570156) (lf 8560172046994641551398) (lf 8191210140627507527822)) (node (lf 581699) (lf 837761893560385576) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 136354072559706) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 1044957722653294666) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1630343) (lf 3309875) (lf 7748479264659274694668) (lf 1630343)) (node (lf 1417261) (lf 1135030264486920288) (lf 1098986073566511160) (lf 1417261)) (node (lf 61028331806791) (lf 119858310889516) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789388457) (lf 1004423673115541524) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 82814444134824463330082835) (lf 3539287) (lf 7748542319452104507412) (lf 82814444134824463330082835)) (node (lf 92484965266054652776169490) (lf 927841584031383568) (lf 134153572646980) (lf 92484965266054652776169490)) (node (lf 8929206034056162730178) (lf 9150539919346505515054) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896947) (lf 1004403883382341674) (lf 7986896947) (lf 7986896947))) (node (node (lf 18143888187405) (lf 10939170832) (lf 891820483057057828) (lf 18143888187405)) (node (lf 11585104750433446281242) (lf 6862972507520915324956) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 50033349713947) (lf 131953878499386) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 1004423675799896124) (lf 8389615723) (lf 8389615723))) (node (node (lf 1400995) (lf 116561319460916) (lf 1099005863568146470) (lf 1400995)) (node (lf 954873085387358340) (lf 109962437656616) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 876645) (lf 9150548947436481200212) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 1044957723190165586) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2885787659) (lf 3375425) (lf 936825695555420172) (lf 2885787659)) (node (lf 59927477723173) (lf 92362466721808) (lf 945857082723811384) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 9150666019036560490540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315742795) (lf 122607894986788) (lf 7315742795) (lf 7315742795))) (node (node (lf 10182981059645553156114) (lf 3195235) (lf 1099005862360186900) (lf 10182981059645553156114)) (node (lf 29140480991253) (lf 963880277192015888) (lf 1098993771355979850) (lf 29140480991253)) (node (lf 121510330785989) (lf 954863182198259764) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664576213) (lf 860288695843356722) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914386137229) (lf 123156241842192) (lf 1044946171204288548) (lf 103914386137229)) (node (lf 4094124085) (lf 8265042150715703230492) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 8265096218100487585864) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 990899682979577924) (lf 2072701) (lf 2072701))) (node (node (lf 100617059377319) (lf 963877535123947578) (lf 8560226092389193351210) (lf 100617059377319)) (node (lf 127008023060679) (lf 8265069178910537269288) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 1004393985764278284) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 1044957723861254236) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 127556167499880) (lf 286725)) (node (lf 100617059360903) (lf 954873085252239432) (lf 134151827816490) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 9150539916047970631720) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 860288693293219852) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3547567) (lf 134149814550540) (lf 10403029131)) (node (lf 11611226252) (lf 963862685005709328) (lf 101162318233656) (lf 11611226252)) (node (lf 62128917192783) (lf 11677368366) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943819) (lf 108864469516324) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408787) (lf 3211625) (lf 882796790993436708) (lf 14295408787)) (node (lf 11363464596172608782372) (lf 1135017065582231568) (lf 1044949469739286608) (lf 11363464596172608782372)) (node (lf 134704470319253) (lf 1135009369000722484) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982863588) (lf 1004410480989077554) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8117288054694580748428) (lf 138549404860432) (lf 115454627168292) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 123155772080156) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294557) (lf 9150548940839411433544) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025498287898684) (lf 107764958199876) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 1204363) (lf 3375389) (lf 828739301008506892) (lf 1204363)) (node (lf 57728185999397) (lf 16913031292) (lf 891810588660383794) (lf 57728185999397)) (node (lf 13490512069) (lf 7379481350381815316524) (lf 13490512069) (lf 13490512069)) (node (lf 16577798375) (lf 105012756578316) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 3244363) (lf 7748398204264028389396) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 1135001672419213328) (lf 936852082492309564) (lf 1071961176664260774)) (node (lf 123159329751240) (lf 8264979110216524578862) (lf 123159329751240) (lf 123159329751240)) (node (lf 7449927759) (lf 16376389668) (lf 7449927759) (lf 7449927759))) (node (node (lf 14429642899) (lf 3424633) (lf 93464394285092) (lf 14429642899)) (node (lf 100617327796375) (lf 963886874261880848) (lf 134155988729960) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 963886874261880884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 134153237839922) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564833) (lf 13087604776) (lf 8560090982201348735014) (lf 1564833)) (node (lf 138551150198940) (lf 7600833269868454576168) (lf 138551150198940) (lf 138551150198940)) (node (lf 1135030266232520916) (lf 123159530176596) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056879) (lf 122608834936902) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 7231889365801174908940) (lf 10000375941)) (node (lf 129204361732267) (lf 1080981569252753494) (lf 7231970454783723536440) (lf 129204361732267)) (node (lf 12175328519691862294538) (lf 9150422824656682041388) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 108807751488355205487820872) (lf 1004406080929234964) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11745222791) (lf 3162451) (lf 1098981673104015380) (lf 11745222791)) (node (lf 7583670289) (lf 109955995041808) (lf 909834882774548548) (lf 7583670289)) (node (lf 102158438020456222074355730) (lf 131953073193006) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584161873) (lf 1004418176765280294) (lf 7584161873) (lf 7584161873))) (node (node (lf 10537361547) (lf 3441023) (lf 945857082320945188) (lf 10537361547)) (node (lf 11511308765289750364200) (lf 6346436651858344083484) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 66526963769429) (lf 123157516910646) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554793) (lf 134152767397944) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270353) (lf 900827139535339566) (lf 936839987864404006) (lf 270353)) (node (lf 1663171) (lf 1008898681950601256) (lf 1663171) (lf 1663171)) (node (lf 53332555800657) (lf 136355548954736) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023647) (lf 1004418179583852624) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 7674728317161321299980) (lf 13356032135)) (node (lf 24741897609229) (lf 837755296490422288) (lf 1098987173078155320) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 8265069181109560524844) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789159081) (lf 134153237594132) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013723795) (lf 3490139) (lf 1098992668220456980) (lf 12013723795)) (node (lf 133603213598867) (lf 1135007169977434128) (lf 936857580050448454) (lf 133603213598867)) (node (lf 1744981) (lf 9298122879135705120814) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 1004418177033715754) (lf 16846332147) (lf 16846332147))) (node (node (lf 51131384569869) (lf 109964249595920) (lf 1044942872669356068) (lf 51131384569869)) (node (lf 103916399583387) (lf 9297942725255005323292) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139091) (lf 113263120072776) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 134155385405500) (lf 8255135803) (lf 8255135803))) (node (node (lf 88255274378863047984037892) (lf 900827140072210486) (lf 828755795830571050) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 8855337967672552390696) (lf 47834058006599) (lf 47834058006599)) (node (lf 876579) (lf 9150566962934502342742) (lf 876579) (lf 876579)) (node (lf 1056865) (lf 120959097602136) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 286727) (lf 3244301) (lf 134155989672040) (lf 286727)) (node (lf 8486285992611741450374) (lf 1080973874818842696) (lf 7674674294856513683506) (lf 8486285992611741450374)) (node (lf 48933166964805) (lf 9150548923247225389096) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 1004410478438940684) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3260741) (lf 765693303332306964) (lf 11476885643)) (node (lf 1433647) (lf 1134999473395925008) (lf 7305793462074738245692) (lf 1433647)) (node (lf 53331750363153) (lf 1008901980485484590) (lf 53331750363153) (lf 53331750363153)) (node (lf 15772246187) (lf 122609505796132) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 3342697) (lf 945847186716147748) (lf 14295408773)) (node (lf 31339772796967) (lf 14630469648) (lf 134154378117200) (lf 31339772796967)) (node (lf 134704470204565) (lf 1008916274136809524) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135043461982748884) (lf 936853737799548978) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8117414157133615890572) (lf 878301993364799516) (lf 134154512121892) (lf 8117414157133615890572)) (node (lf 8389107765) (lf 9150512887853136592924) (lf 8389107765) (lf 8389107765)) (node (lf 68725987057693) (lf 9150593976835685220424) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 134155385471044) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597587) (lf 3522845) (lf 909804095509135372) (lf 1597587)) (node (lf 15637749927) (lf 1080977171206242382) (lf 936846584934170674) (lf 15637749927)) (node (lf 128107132035269) (lf 9150368781461153497132) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 134155385012236) (lf 16040911015) (lf 16040911015))) (node (node (lf 94568470126730) (lf 3359055) (lf 7674647256766074994708) (lf 94568470126730)) (node (lf 385069) (lf 900815587817930768) (lf 1098993770416455740) (lf 385069)) (node (lf 131956429430984) (lf 7600959373956556062766) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194319) (lf 860288695038050342) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237141) (lf 3539321) (lf 134151827439652) (lf 1237141)) (node (lf 9076653869361651925142) (lf 1008923970718318608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 1080981565829988404) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 882810542673657912) (lf 2039929) (lf 2039929))) (node (node (lf 1564827) (lf 1080956280485314600) (lf 8560118003799113007142) (lf 1564827)) (node (lf 1564855) (lf 9297933724652820332584) (lf 1564855) (lf 1564855)) (node (lf 1135028616763703452) (lf 119861129461846) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007711) (lf 1004417079669555274) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4764852231) (lf 3309867) (lf 7231952416195958210572) (lf 4764852231)) (node (lf 129205167055019) (lf 1008926176385433690) (lf 1098981675519934520) (lf 129205167055019)) (node (lf 1053962173398212802) (lf 7896107278036934131756) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807751488355205353373736) (lf 909832138022010900) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1140973581) (lf 3293523) (lf 8117450179329202356244) (lf 1140973581)) (node (lf 925713) (lf 117653515960336) (lf 945863679793578052) (lf 925713)) (node (lf 133605361361107) (lf 8265069182209072152622) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663541480) (lf 1044940128051331110) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14698111123) (lf 107213926793251) (lf 101162317971492) (lf 14698111123)) (node (lf 16711622825) (lf 8855193845887406506012) (lf 16711622825) (lf 16711622825)) (node (lf 12691900403601495457864) (lf 9150539923744552026166) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9445854497302812360888) (lf 891817742196850748) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15100813469) (lf 1008901980485435427) (lf 945847187119161382) (lf 15100813469)) (node (lf 46734143692805) (lf 100066832859176) (lf 46734143692805) (lf 46734143692805)) (node (lf 106390194929471083827036192) (lf 8043744299713359953998) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1827007) (lf 1004423677142073424) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1646725) (lf 3359035) (lf 882782500026875916) (lf 1646725)) (node (lf 4094009381) (lf 963856087935844368) (lf 1098989372101443640) (lf 4094009381)) (node (lf 131405666967695) (lf 9150539918246993887276) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855486620552901755048) (lf 91265840758820) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161436819) (lf 3408225) (lf 1098993767732101140) (lf 14161436819)) (node (lf 1089973376418857106) (lf 963872580610506768) (lf 1098992671575900230) (lf 1089973376418857106)) (node (lf 51132995625029) (lf 9150593962542034059310) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 1004423674591936554) (lf 16577880243) (lf 16577880243))) (node (node (lf 86322065875085) (lf 113262784528400) (lf 936857579513495588) (lf 86322065875085)) (node (lf 138001260044443) (lf 1134992876326256668) (lf 138001260044443) (lf 138001260044443)) (node (lf 120410684874907) (lf 123158724870216) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 909834889686761540) (lf 16980598971) (lf 16980598971))) (node (node (lf 30239724216359) (lf 963877534855512118) (lf 7674728333653995716650) (lf 30239724216359)) (node (lf 47833655336967) (lf 116559507521576) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990885) (lf 9298167937122211463254) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 127558314950744) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 666609713080860684) (lf 1138821)) (node (lf 2751782949) (lf 14227767331) (lf 7674692309255023198258) (lf 2751782949)) (node (lf 57730333745223) (lf 8855446054063609479208) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 945860934504169484) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3211591) (lf 81369766330388) (lf 1155085)) (node (lf 25841409253391) (lf 900814488306286608) (lf 1098986073834946620) (lf 25841409253391)) (node (lf 12396644407632502259728) (lf 7896026214343152943150) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 110016824881924623630630956) (lf 120959097602084) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3691175943) (lf 3309933) (lf 91266713174052) (lf 3691175943)) (node (lf 30239992635415) (lf 16912449552) (lf 134154512171090) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 14362001460) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986667575) (lf 105015306551346) (lf 7986667575) (lf 7986667575))) (node (node (lf 778273) (lf 954870333855924252) (lf 16375283748) (lf 778273)) (node (lf 68723570810925) (lf 8265105201110486532124) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890977949) (lf 117661569302606) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 1004418178912763974) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 990868890009763852) (lf 2483134469)) (node (lf 32438747504683) (lf 963886881576763476) (lf 8117513246216660074546) (lf 32438747504683)) (node (lf 1044949476249747652) (lf 954857684640104492) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 1004393986301149204) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973575) (lf 3490127) (lf 7231952420594004721684) (lf 1140973575)) (node (lf 385041) (lf 963865983540641808) (lf 134153035776060) (lf 385041)) (node (lf 63228026200147) (lf 8855337970971087274030) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040911055) (lf 882810541465698342) (lf 16040911055) (lf 16040911055))) (node (node (lf 1515681) (lf 3391869) (lf 945853783786012708) (lf 1515681)) (node (lf 3825655861) (lf 1008926169741606928) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 1135039055815114804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024313) (lf 936853738202202168) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1826967) (lf 13087637548) (lf 8560136018197622521894) (lf 1826967)) (node (lf 1441222253529727008) (lf 95668786282536) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 778331) (lf 138552827412566) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 990902981514461258) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1171591) (lf 3162419) (lf 828739303156154380) (lf 1171591)) (node (lf 8633859947400709554314) (lf 1080987066810892384) (lf 882806687940509752) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 113261241024556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835915945) (lf 105013293285396) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3422724115) (lf 3424599) (lf 891794095985967124) (lf 3422724115)) (node (lf 32439150206995) (lf 136347495333904) (lf 990899676335767620) (lf 32439150206995)) (node (lf 120410953375891) (lf 8043735274921919152174) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663492304) (lf 134153237741606) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 8043618171440365453450) (lf 94568939094032) (lf 1044938474622779428) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 9297933718055750565916) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978123) (lf 7822320309438543102010) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410180968632) (lf 105015977639996) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 352291) (lf 109964249595956) (lf 91266713583654) (lf 352291)) (node (lf 97926681115941660810297348) (lf 102265856147496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005126304) (lf 8043744303011894837332) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067569) (lf 115461539430482) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1138699) (lf 3522875) (lf 1098987170125365260) (lf 1138699)) (node (lf 7315365933) (lf 1134992876326060048) (lf 8560226100085774745656) (lf 7315365933)) (node (lf 8191291231262545068174) (lf 8855419034664868462636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1925227) (lf 105015306240036) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3514795) (lf 134150351421460) (lf 46732801187861)) (node (lf 31339638579221) (lf 13422362640) (lf 1044943972181147718) (lf 31339638579221)) (node (lf 51133264076821) (lf 9298276001523035996206) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056519836713138) (lf 122606955888682) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914654638221) (lf 117660831105040) (lf 108858899480612) (lf 103914654638221)) (node (lf 9224227824150619963546) (lf 9297996768450533867548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 7896134315027861192776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 107764958036036) (lf 16846250171) (lf 16846250171))) (node (node (lf 56628540137479) (lf 1135014320695902262) (lf 7674737340853250474026) (lf 56628540137479)) (node (lf 98531217821732469624815622) (lf 131952670539816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1004384090159480844) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 16375341144) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 666609717912698892) (lf 1138823)) (node (lf 7046766631) (lf 15033720928) (lf 7674728338052042227762) (lf 7046766631)) (node (lf 57730333810761) (lf 9298239969427482083368) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 990896930777956364) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887652997286160605194) (lf 3375433) (lf 747678907909849108) (lf 9887652997286160605194)) (node (lf 131403384971431) (lf 963864884028997648) (lf 8560181066288524214332) (lf 131403384971431)) (node (lf 132505178595529) (lf 9297978763947629002798) (lf 132505178595529) (lf 132505178595529)) (node (lf 13429788193594314358828) (lf 12818677796) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1237127) (lf 3252619) (lf 882798990016725028) (lf 1237127)) (node (lf 11437512781245968597014) (lf 1008919572671741968) (lf 134155183292504) (lf 11437512781245968597014)) (node (lf 48934106587159) (lf 16643981364) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 1044940128856637490) (lf 16712130775) (lf 16712130775))) (node (node (lf 10551960966120767406094) (lf 1080971123422527516) (lf 134155988697124) (lf 10551960966120767406094)) (node (lf 139100906021037) (lf 6715389554328785485864) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218709) (lf 136353267253326) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054572732) (lf 1004423676470984774) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 7231871351402665394188) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1117009268907638868) (lf 1098999267303587890) (lf 90068884478223274941366282)) (node (lf 58829979607051) (lf 8855256905078282829868) (lf 58829979607051) (lf 58829979607051)) (node (lf 66528037642313) (lf 1004400583371014164) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301723143) (lf 3244369) (lf 1098979474080727060) (lf 5301723143)) (node (lf 3020234769) (lf 1116988373152940048) (lf 7674737355146901635140) (lf 3020234769)) (node (lf 102158438020456222141603906) (lf 116559910174766) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 1004413778718703654) (lf 1974385) (lf 1974385))) (node (node (lf 3959660571) (lf 3539325) (lf 846777889042399268) (lf 3959660571)) (node (lf 8120639543) (lf 1135030259721961488) (lf 8120639543) (lf 8120639543)) (node (lf 53332287348809) (lf 9150485880549023481910) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872528070710259286072) (lf 122607895248952) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1318945) (lf 1080971124496269356) (lf 882796793678037030) (lf 1318945)) (node (lf 614467) (lf 900812289283096616) (lf 614467) (lf 614467)) (node (lf 1827035) (lf 138553095848026) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 122609103372362) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 846753701665669132) (lf 11208351879)) (node (lf 3020251173) (lf 1117024659922944112) (lf 7453376419664914595896) (lf 3020251173)) (node (lf 61028197556295) (lf 123156845821996) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899561) (lf 1044940126843371540) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3277145) (lf 909808494495481876) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 963870381587218448) (lf 1098999268511547460) (lf 92487031301390908245950482)) (node (lf 8043744303020015894674) (lf 8043744282121173909550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332435) (lf 882810541734133802) (lf 8255332435) (lf 8255332435))) (node (node (lf 33537319477269) (lf 13086654480) (lf 909834881834975268) (lf 33537319477269)) (node (lf 11585104750433446215706) (lf 7379481341585722294300) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 67626072629275) (lf 136351925076026) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615707) (lf 1044957721713770556) (lf 8389615707) (lf 8389615707))) (node (node (lf 1466531) (lf 117660831105076) (lf 1098976177022189610) (lf 1466531)) (node (lf 1026930679425286276) (lf 7600959370658021179432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942181) (lf 8265123246295321624660) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 122609640243282) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 5033271307) (lf 3408193) (lf 1098992667683586060) (lf 5033271307)) (node (lf 59926403915789) (lf 819747494782369808) (lf 8117513249515194957880) (lf 59926403915789)) (node (lf 1712209) (lf 9298239971626505338924) (lf 1712209) (lf 1712209)) (node (lf 7315742763) (lf 105015977410596) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182981059645083369476) (lf 3260771) (lf 134150351585300) (lf 10182981059645083369476)) (node (lf 33538930286629) (lf 981894675969933328) (lf 990902974870650954) (lf 33538930286629)) (node (lf 134705007206611) (lf 12482723892) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 1004403883919212594) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121506572181645) (lf 123158389325840) (lf 114355115524132) (lf 121506572181645)) (node (lf 4094124077) (lf 113260167282716) (lf 4094124077) (lf 4094124077)) (node (lf 53332555817045) (lf 9150539933640156676168) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889492541) (lf 1004423676336767044) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 96218610196615) (lf 1008913531397734458) (lf 936842188229836842) (lf 96218610196615)) (node (lf 127008023109831) (lf 8855364989270316662824) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925315) (lf 860280996711710732) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 120959097733212) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p35190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1372a15c6330c5e1f42a14c24306e50b7e0ec82dea84f0f2407284e0a79f1fac9e7542587921382a11c121066108360ed862b04190dde1d68376a8430eb43b78376a83f05240c5541d8d1e024c12c541b8faa1e0a155c3b105555066305864ca82f0a9ca0ac6b90d6a1812a09c51b0a9d0f4e1dd83d2a823075c03e82408bb3128c3f985d8a80309b4a00540f8f7a1ecc3aa540d9b7637242c08dc0a8171f5c3c15409824614ca9b1c3bf0d0a4d8ca0254078072500aa02c1d701060902a01c60f07b15006307867f0776075c03e803904821fdc1ec489191d62242411c8eb10454ffe449882590f620929fec5f50bee1dea9a9c63526a54fee07b816aa7f3151c2e553f78fb60eda9fac3bb0c1e0f529f9d36d10754fc63b487e90fa14fbe1e285c30b8210229f6c083047d215e4988856a7d7317c3498dc4a5c745ac30892e2a7d303bc27253e7878a01840658408a7af0f142e193d71d854f96190935285cb00c49ab82e5065d4f8e0458450a7c317040958031028a06f29efc493090e2c22414c93910511da63b587690c0902ce5a9858318b902be05780170165083e0ed820ea7bb022c229535383b64d4a9edc76d0b3a1e722b1c1410ac54de62e180cb26f14f66045845488f30f14155847927af019c20453d5910623d647b88f4a7a71d9c0a1835ca7a30eb43bb93cf8d561f429e6c5bd0b4217529e5c7010f35063e37a80ef05d906360c681a1031d4f2630681e8a78f188c02983f6a78b10d403a53a78d621b4a0f3c1e7274d4f0e02080aa8eaf1dbc3e847538eae1ed43a953c18d364efe426883e83cf079c94453bd912a22229ddc22504be4cfa9dcc5f10bd610ac20253b189ce03fa9d6c1d3006e09fc0f553a98cfa1a629d1c67f04da1a62410c1cd027120064478801104203ea9cec17d0151479e4238910922b0f5434e88a3911a213648f8914900b05c405446438d86192a0f3c6070c32452492b83bb007e079c3218843100a22441ea4643a292186492b803f0c0e190c9db47f7a7462132321d14904e64a1a0f3d39d2292186492b803f0776074c94386070be617c42f685eb0816106c20893b124e6498c85e805d080a1164234926d0cfa4eb432191e7044a079c0f4825d04fa0bf412c924b06c2484a321c67d010609a4222933f1146190c3fb89110d314e768a4861924ae00fc1dd8607273a0f5420593a8a73b4524943939d0c32495c01f86071122201442193b7844a4cfa9d6c843100a22448a4861924ae00fc1dd8607275a42f49d883d4a76b05fc9d9c04701554ec630c92570c2a4a142f985f10bd63cf479f840b08361044939926300ba1014021846d00624ebe09980dea75b210c402889110761fdc45191490c32495c01f83bb0c2a4a1430385f10bde17ac79e8f3f275a49b41ec83d509ce13cc205841b082249f4939926300ba1014203852d08b211b4222844100fe154482b84e3008203b405581cd03794eb630c92570be217b49d793ad08a94ebe8a4861924ae00fc1dd860707b14eb627984fb2506159493e53ab8e5604b419753a9a7564ea493653aba7563cf479f8039007a415c9cb90bca7570eec30385eb00ee00ac00f92890c2a4a1c94291490cfa10449ce9263080a116422288a30fee20ec488933f0c861a629d4d3a924c610449d353a98bd600ac00f840508d249cc20d93a7a50a185494453a591464e8e49888888ffb22343fe891527314e8635f84a8a73f085403a539d84d209fc8f3808920ad4e5e0439396a737036407f53998d861a629cbc085272b04cc09781bca7271cac0968532a7230b3434c538f82024e36420938b923620829c4c8411002208407f53878e8e1d243e8538580920f7a9c1c6af0da54e060d281a305561f14198537f8d620aaa36bc08901511a7e2de85d881c30f1c07043238c5608b4191806304211a6e34f85dd0d351b4636887b70dad4df633e869c81c31a3c049845281bf038406f81bca6f709949b553798d7611e29bbc3b10d760aaa9bac3b105511e862e186bb08f91e7e3cf87b30f414d1e0ef9346a6cb00240019364a6e7170c23c489d91d622729b8c931114522563fb8894a6df001c000862103f14d761e1935ca6db24c442648a5912e22929b5c007000619fc11f5369824606f2466c80111994d9e0048001120f187c1fa47f98ff2241a9afc61726bd216e400885a912f1fe444b53658cfa11129b1c44526c322ac4274849926621229afc3c3085e0f7a9aec6190a1e0f8a152c3b1054922ae40288aaa6b740ac30b9038908f24c4423535991e6206648e88188257049c0958030a6af04a40928030a6ab047c08e8030a6a7019c108535181c60bb2387c7bb0f6e091415447098e1e17bc384504984e609c412f9048a69f465413c9034a69b468413c903ca6974d2c27484f524a94d2e92b84ef24f94d2636386c525154d1e07186eb05d94cfe0e981e6a6774cec99f915b05ea486a99dd33b05e60bfc89e534587924abc50c9343943a12cc50d53418f761ecc0a48374a67f493c99dd15105f24852556c2b9059e2ab295dc6c50d8e4aea920c6c50d8e490299cd33926764cf66b7849315ed4cee24684831b354ce66e08b13091e35c299bc9cb0572288a99ac7bb0f72017c03181bca6670ae41678abea66301241f1532f808e0442996c4eb09ea43aa995c3bb09f20f4a994c1cb076d) (ReplayFast.packedGroup 6 0x50c3b3835ea94302d40de549f85c60caaa4ec25b050d526e02d820ea847508c2e654998c56083aa4bc1cf0d3d52560a58578a92718d4203549184fe4eb49df869ca91f07340868186a91b0d7c11a93749037206c441548b8b46520aa44d3d50b99521e0908138a90b1fd44445483839e1752a40c3e7084551fe9eb8074a8fb1ac49ba546b8d764dd2a2fc04528b7017403a54578c5650baa1ec61707b550a6466888ea8471e14a0bc91b11dd500e4488830a7f3041c09c53ed91f623b29ebc05700b206f29e7c19f11fd4f2e1fc85348ac71d7c2b153c981860a929ddc6b1054d4e7643b88f8a70303bc37a82eea6c7076ca1e4479876211e2995c58728b50b961d782e4922b0eec48a494d808e4e72154c1db0551252e1d7942292930ec4a0b494783b651aa4a2c7df27f1250e2de945e928316dca2b49398ed64f3a49bc08326c524ce1d8942892630eeca0149298b824f5a490c68527d9158e2db8562923f069c9c04907877a241a48ec1d3279123de02093c491d71fa49e548e78c1a4eea16ec1d905b9078e0e981e2847b075c11e424183ae090211fc1d7047d11261df84488b9b16d42e643f3877a0fca1fbc3bd07ed07ee0ea81fa83f307540fc4445877e11120f4c1d303d107960e981e483d7074c0f542e183b20b821eac3bb07a9221e01e932a87a30eec1e843d987760f62261c3c109850fd61de83f4897f0f0425f44c78782131a260c3c10981118e2dd8462910b221c4424877910e21da435c88710d5067e47b819e905b23dc41648b791ee22da43dc8f711cd206e47b881a802721ec009484590f6211240ac87b1029200e475880291c323ac47048c391d6230a409c8eb1025233e47588ce80ab247402a48b5923a22d2450c91d1141214648e885090c324a443048d79252235a06ec93901b9246e49c893691cb24e44724871927221c242fc93910bd23ee4a188fa900f250c40348e39286238a469c94311a522be4a188ae90df250c43748639286218a38cc91b0e31237e48d88de90f3246c43c486d923621b245fc91f117d229e48f88a690ab247c42a480f923e203a45ec9331179214e4998852906f24c441b47f592621fd2463c931118d1ec64a487b0920725343d84901928a1ec247fc94b0f6123f64a387b091f725043d8471992421c622f4c8ff0bd120e647e85e8906f23ec2f44835920617a2418c9010bd1067e41c819e903b20dc0cf4809906a067a403c831033d037640e80dc80ab202402a4013900e004a401c80300251ffe3ff80128ff71fec00947f58fea004aa3dc1c50b6a17344778939126e1d843c154798096142c1f145618b6e1582292c5b90a49149e2dc85268a5316e429444678b76119a232c5bb08c9110e1df8442888f0efc2234441877e1102262c3c10989172e2da85ca8b9316d42e4532d89f24cb2a30c1cb28c117662de85d8a86f16f4a1b542f83b650ba998c3c3266150262e09408a8770774a1d5435879250d2a3bc61722d14f9631a93e4a80b1a14a0253e3878e4f8a9f4c6f527d14f661e393d8a75b18449d653cd839e4f329dcc05d27714f761e393dca78f0ef49e3538587864e129bfc3b126fd0a9e1d882a6855b0ec4156447d8b8611f2129c1dd04a5095e0ee825684ab077412a43e187860f821efc3c307bd15ce2df857287bb0f0c1ee43e387860f8a1edc3c307b5115e1e3845688a30f1c228444f878e113a9a8c1df26a111de2e1847688eb170c23a447b8b8611ea196c3af06590cc61d7833086670ebc19944dd879213721bcc3ad06f10dce1d6837286e30eb41b8421183b60842109c1db042509660ee825885d3077c17442ed83be0bb2272c3c909c9137e1e484de8417076c1054407878a101a29bc5c10a6d14d62e085348a671704299432b875e0caa197c3af065d1c3e061870e85e3077c17842eb83be0baa177c1df05dd096e0ee825a88130f142044405878a1012200c3c50801100e1e2840288a70f1c2294455878e1152271c3c909c514be2e0852e8a63170429845d58b7a17522bdc5bf0af515de2df85768aeb16fc2ba45798b7e15e22e9c5bd0ba517462de85d08baf16f42eb5469878a51a2a3ac34d28c550b61e4942ca83b0774a0e53938b824e4a0c7c1df031d4eae1d793aaa6bf01249af432383b60c8a9aec04b26b951ce02f820e8553082c108862f055151c60c080e5022120ce419819ea8df00f41eb53ffa7fe0f5a46dc8f711b5219e4948866a8db1ac4367546b80be519c107546980ce18d42045467818e030c01843d787760f5aa32c5f9004a083aa31c3af0e42048419754618b6a1f9c2e5545f8b3e1752270c3c909c151760e18381027e05aaa2dc13f0b72515c25988e311ca250c49c882711aa05ac0c98526a8971f7c2a3858d289651660e288f902d620be443882ea8af050c3b384b30ac1173e2da85cea8ab151c29e8c0aa8a718ac33854518d5a1aac302544f875e0484195544d91e2249e4948926a89716d40e2858d0b95512686992dd09da4b52a23c3bb007a03fc9ff83d689c31bd4270544587920f0c28a5443828e02940c254418fd61e62a1fc1d10271138607784e0a87b1fac9e7942b0c0950ee1e3868f0c0950e62de81d10fda17521bac3ad06e950de0e885d4a86b0394271543389da3a52a18d43109de13a48b25431a30e13d48b1542f80b60842a16c5bf0b82)) (q (ReplayFast.packedGroup 6 0x2742458698a8f3185ca3c55cd80fe210c40980a0ab9711a407055c9a9ea07aaae3c61f07e5571602e8406ab87020c3428446ab8301fc05055bf8d861a5aaded38903d556e630c95b8ab7710cca1e55b98a124cc2adbc3ad075e03bc37a82f0885f185c21795b5808a0f7a76bc5650b5d39b61d683b11dad34466888e6cab6718249cc55b182fa0e8aad7c2b7192156b637582ea9a0f0e04683559d80fa0282accc17f1d83022c0554eab8efa1c3271ac3550cfe5042407c80f107d3446acc8eab2b3a344471a82311d8156a630a870aab3705fc9974b6996d20e0c5b74ed78112094a769c2db106d3ade41e87f9107e213430682730d863ada767c0ff271a2472760cecf0f9a1eec1d88ed30d9e1b0c64882b715a93ade34c85e10c91344671a8d111d6e3b040398ed71d9318641ed4ec580765652760c1b5034e04e42878ed69a2306d40d38d1102713aee208861f2831344671a8215007e184c0f48843112220ec46395991a223aaa757c629080d344676b8e3500d201b40398ec91d5e344468f87391d9e1854760870b0bee1ba475d8ec509d60f5a760c4e70a0e0f5c76285431d671b8c06d84c29a2338d4034806d00e63abc1d687bb0f920ec43aa86650c2a195c1d98eb31a22566c75d4d11990a0ae46884ebb9d9206d43e181af0f9210642078ec11d76101c202853308d21ba407294350e1a04442ce8578ab471eec3e48750ab2b4e240f44e35875a0ebc71a95951d5538d6736959d075e38d45dd83b105623202acfc0452b2f10cc1ef4e35ab4639b4ad48ec9026a38d4ad6959f0c1a565aad6c4e709f23adc76b86192b5701141f1559fab5204d471a95ab1cda00ecacf80ff271621040f48ed72b5239b4ad1874b044a3b3aad5c3ad075e035406b82e91d5556a67578e6d0446567c5e055a78dd250d2ad2c1b5034e04e2ad1d59f075e347c1a8833f1d5d56863dd87c90e99567e73695991d56567617a82fd1d5e04d471a559b821a1c041d35599875a0ebcaca55979d9e1d2c76b559585d61bac76b5593875e0ec402d820aa9e71284a795591871e4fdaac7c76111f556361c1811b0e2e0b5419b831d27ee218c43e558b807e0f44ac4d4b9267d13662fb840509b1561e0ee81db054d136626c85368de71fbc33286ce8ddf1bcc37755858e2a0b5419d831aab070d0c93d55158062519ca8a41e38076078aac0c6192709537e06094de8bd323342f4556d8f6a1f1436748d98b021d7c3ec81c529a60e64a0b47a78176236446988b511da11943d3956caaff1074a0c557d82aa1de42bb557b8fd21c043a8552b8fb254aaabcc7f10ea155de2d095758fe2520aab9c13f0ec20d72a10c39f284155c63948332aadf1f9cab653358f6e4cd4155556d8392123c2e7556b90ce21caab4c8711201559e4228834aacb184c1eb55638b0236f29f5c27904e640e2993c27904e6409a82cd05904e2453a6f8d19d04e242226c9d3eb1b8136369938739251936266f88d890a8236342c08d929b132dec2c78d889be3152c29f8de70b0237c29a7d34f04e609c48425561825a14daaafc7130e7d557607680e90379556e26885acaab3073c2d085d2aaaf0eb40a481bc87f7032435783faaaab05241bb55538d76032c23d551f8236547aaa8d5312675553e58a848f1ae555366e3848d1ae5552e19b8ae4aa931bac38546758282161c9fd46738ce617ac33a54eb829253aa434c11b0e2e067c434831c840f031c10382aa821f041c0878030aa8f01040545545899214caaa1c08b29ed550635d9520aa7f0a94a9ec1b3066554ee0868188aa3354640b555399b86163c5c55537916a23caa9ac2d527a554ce16a835caa53046ca94553181c60ba2a97c86f27a554b60968534aa57172ca0bd4170f0554a62dc871705aa0c744358902aa4f02ec05c8cd0a8471f64a115525a8ce0aaaa91c3c9078e15d2a90c0cb0555547e38b831caa3b4de4a0e946aa7f301a4036935527f200c2a61d4c31165546e0a781bcaa3320b443a5517808e02a2a3dc58f28f554561229374aa2721bc403835d02260b4c19748398ff220e2a88c1b30661543e2649392a8d7032ca35413d902a224a07ac0f502791fee22388a70ff554363fc888aaa171f0c3ce550980864f5c0185507a82e172aa82c04507b9540e43d81410ebe067c28f8560aa0317b42fe870aa9db0924a7643fb87f611eaa7fc3f9086d53f60b694fb905a220aa7cc08929ef010405654f5a9720f5aa79c7f30d3d53c63f593a6a9df1efca5354ed85c600c2a45c7ed291553ae1219420a99f04fca6754e9828a051c01854e7824614d2a67c389299d53960868138a9c71ed43de879ca9c3028434e88151231537e35484628ddf1bbc3e854dd8c9a536e3fc883ca9b3220c47a85cea9af00e405054d58486529c0d69420a9a7163c3ec85cca9a3090c3d987b706ee06b4a5354cf8ec20d7a9b4c5c126d1533648d887ea997228447954c98216041401854c780e6129aa62c06d26a9530e46b8528833702d40cd948ca9831324a0454bf8ff2244aa5ec04907b952ee15282ab0d6a0962a5cc845112552de9ab8330a96b030423254b38ef215ea09ec13d02d552c62bd8579099216c2a57c53f295b0f9c38b811b0a5152ae090832ea9531dcc0a682e706f1529e121937495af0b3c56b48e391c6209a417c82f127d529611886d4a947) (ReplayFast.packedGroup 6 0x39041a8874b1cbd3bf61348613007e0eec6f982fd1cff07ac11dc23b107537ce309803f041a0ebc1ec8893108a07ac99f8303042a086c77e83510e963c7a619c3ad030620d63ca83a68dbb1b8c2624081994256dc0408f011e96391401f861305fa589442188911ec224c472284f91ead08ee10681d5075a0ebc1d88cfd1a02322c16d823a81033284adb81a7035e0204701818505f20a5c36e46e186aa58341c4937d1c4d1a5e10681d5075a0ec434b46dd851a0a6234bc1f303e220d43fa867700ee096a1a3c4f91c350a661d68c3307022d4214bc27d1c4d020665095b71cfe0204724415f9cda3b7a040d5b71e0a0be410683ad07620204b1e8ede8103401c7c385ed0bfa057c3be8080847b0c3c1a3415f8e1a3e2a040c03b05f237cc308827d2c4a20ec420883f26da215c43c884d01023b7c80386770d39020606b820d06aa19fc11e824105c20e6c16e869705320a5c04086dd0dc21f940af8317279d58fe27c8ee8ac4b589410656018c2600fc736825d2be707ac755c84311220f6273fc3ad1cfe57cc71e82f91a020d5475555f38c2600fc1d683051a020dfc1c081eb1086208c0814e7f9cfe569671e84f91e2d39fe17c8e7f1d5613e4309803f2be63fc413e81eb107e213433e95a4abe73ba4afb8fb2ab4b3ba434e877d200e17b42fe870d1fe93aae309803f1c7239b4803825d1cc619dc2f685fd03d620fc426869d1d56399a73fc2f9041a0eb41d8963c9ce722144974ca1ab6e39dc7418df91942569471895f31cfe0bec741820d075a0ec4b008e732c7b0d54b1e56019cfe0bec06b9600ab4b56dc74195a5026a39eab1ec29119055806736825d200e3a7c33b860f2c793286adb8e771d0637e41d68ca1074605f4b008e309a53154c6944ca19cee37e410683ad07620a0c73982912c823282b00d6012c7e245c1d696431cda0e94739877d1d3e183c33f82650d39590e427820d04ba0a0c74f8e730cfe0a4411e9641841a0a0c7398291075e0ec464382d5192558fe01e889112623a7ab04c82501fd58061d696011d2e060cb0483a6ab4b37e4ad296412c7e0eb4b0083a703063a5ab1fd63f2c830ecc73f563fac023a5cb04c7951d45569673b95a51bf238c4b04820d061e0eb41d783b105e639fc751817d074e0e8c1418e73052232541a1870119395826106830f075e0ec464082b71585569607995a4ab6f56dcb04563d807a0f64449888d104a213408083950d3958be1d683b107063282b04c3ad075e0bac3758ea2abff211c0fc55b785a656dc30995feab6f589cb0f962f007e56dc106962d07b2224c41288452bc6085cb04563b8cfe1a62b04d609075a07a499f830504ba3d941d1815901f558e600f80acac6f085c106563587b2228c34c563383060e9ab18c3d72852130ab17d5e31ccd569619a95a4ac5b13e42798fd6ac130354b04562b81aa511ab14c2192b29589e1d683af2a6108ee0f9823b106d589610b81e8a00f0eb41d89006ac4717f417556218032009c055561f85a657fab0ec27f267d586e2a98446ac330794b0bd3bf0d31584e30f86c12c255856050858926f9584630f9610ac2710543255611882a583e363864a914b116c9b288a526cd58366ff95f71c25574e30f864aa97f182430f84150d82192ca5f869896431b5436380d11641344615d86988c871e04ae9420d9a220834321560b82fe3f9ab04c0d9075a0ebcadb82f10dd63f82b03c17f015508361d783b1045e0832b02d36d048157c654982b71841190eaf886432c0a18343058e82ac0b3e043098e9a8c8757c43218d1097370adc5cd56038ff21922b00c4f51d2557ce27c8e92abbb1d543834fa98dd2039428394249f43060c0554f09a9ea07a2743c1e9108622441ea46439d0e3e847d495d9075a0ebc1d88f092bfe580473b8f23007e57cc2fa805b04160854321933f04ba09a4aee4643842a187c32155f3875e0ec4af95601875a0ebc1d882eb05d217dc01082129e130eb41d78f08abff0eb41d795fe9f530eb41d78fa92bff3e2cad68f04abfb096c1424fa9abb20eb41d784111e133c24ad68fa89f430eb41d7900b2b5a3c7a743ce871f023e8474d559382220e8438650078112096a7d2c18305093e8601f90072b260854139933f108622441ea95d91f4a3e82afcc07d01393e962078fea9d0f576474395f91f4a3da47c395930456085479782730d860bd40f2883d0ff2192c20b8f769f4b576401f95fd1f4a564c11582151e860bd448e883d0ff23aec39c8ff0abfb57f410a9592abfb00fcafc95d904e64cfc41e87f90d86192c208841d1f3157ee139933eabf30ebc1d8861d2be53a1eaec87cd0f760ec47418e871d3e1044ac9861f042a1b3c361864b12122134afc8e8b0cfa331c1578698abf357dc739867f04ca1a62afbc3ad076257d6347809304b5190e41e87f90c8557c668883af076257c42f595f380b6084aaf8d5b51a220ebc1d895f100e6082aaf8c05b1a2157be0688b12abdb1a142224cbf856e32faaf5c4fd0ba957a63fa883b03d1579e55882b9162557962fa8452abc70eb41d795acabc319dc9ee489b919a226aaefc60d29ba2472aeec2551db53b3e06b82fd1d9d4e8622c93a0abb71b8c41b55d9875e0ec4aebc63500ce084aaeac6630e99574e30881eb277e4df2ae8c01f0155573e41d8843107e4dc4409884d088a))) (q (q (ReplayFast.packedGroup 6 0x2224449936d108a0acc11f56638dd60bbab30d0092cc200d406c83c12c9a3fbc28d84ed1f4603ecb2e938b084e223ca038f84acc316f42df815902c605847fe8f5f201e1e542d6561b8b82170cb0d40bf8b7e170c228844f002e17b41f140bd817a02fc3fa565f8b8216fcb14565d8b8216fc2e18401080617d400f8456acb70d841d15657807e56241ec55dd8dd65772b26d6570f961ee4b2d86cf2c99596e2de85c32cb31afc2555649836e06a42858138ac8f17042df8daf0b0236da6e9c5c10b86591cb248dd309122cc2b2bd6511fa159562448b26aca71f2c3dc86ceaca3170458685c10b8659442448d96aca316f42e08db0ac9f13cc80796351fb959362e08db2ac970e843ce55698ece55a4a9a56498b82170c24384931635591e2de85c10b8637446f5848b165d59160e587e70ebe16041c79591299a1e0ab21c5eb07bd590614881f8ac7f139c27584df1c3158f607284e4ac6f0bf470244df8b8216fc26f56358dd250b2b16c1850b51137e07284deac530f249f456259c2251a46fe561b8816583602e8402ac031f643c355e98ef205541bb55cf8cfa56f63079634ab4b076c119549380ce524aab0c49f08f525162da858b128a5046a26873ea743140c1ed538f8fde1d523abc7eb0ead4e261a48330a00f107430582218e7208843264f8b86a609627bec05303f13dde3158e029ec301fcb0d4f2390e20d7278dc07f0cfa573a755c6290809207613d8eaa80ab015440e4f138fde1d343e286cc9e03130c00683f685670acc99f4edb896215f476d4ef58eda15ca76dc5731daf154c6d24eab860a05849c781ea9cff1a3c22a4e5b8c12584c724d4db267d39161d0828c9c7b116424c4e398cfa384c9d086989c4f01fc04e4e1f8cfa385e36086989c2701fc33e84449c1319fc13694109c070c841084df58dc24cfa6f9c32105d934a609185309a03103c1ea4c338e56558256bc5ed0bd611a42028835803e114a1a3c03f03d50b6e06d82f905c20b6c0f542978bbe07aa058c027016107be70181ef05ea04d47034237842e4cfa0f7c613007e08340f785071c2e1b8c06d81351c0e0c3c10c834683df07bc70482391c3e0a5cb06823709ea386a370c84910790a5e70f87c3035e10e42bc95a71c2e13bc6944239875a060441a41ef8c2600fc14b81eb1076210c41f936d112221340f782390dc258346198e1b1c4e19f41ea86990a92107456b874b1c4530ce14b803f0c2607ac41d936d10ae210c44881ef04721b84b069371108e0834703830f0432340416f85e50bc61b6437181fb1c2e002c6194d01841a004400680db03f6385c2f086e9186750d42a884468dc30d54a028e131c3613d42758e1f1c2e1ba42b29434847300fc30982972be507be27383d881033284adb808109ce07bc01f8613047234046198e031bea382414b82fd01ae07ac41d8843107e215c411884d020205943708e1f05c213fc3718e16986737cc61982f905fa3912619cdf30c2600fc2738e391866391271ccdf30c2600fc27396251086208c71c80d701fd38e610684e7075a0ec471c4df38c2600fc71e8f01060a5894421882309ce39240b28f1b09fe4e6c7894d019be638ac6808f269c8308c409c4d0189ce08341d683b11a02391471cd6012c7a38e2680c613007e30ce06b93892c4908e60f78081194256dc11c8c331be63902619c613007e139c6808efd18663906309803f09ce3aac7204e4989ce040a720c613007e5892680c4e7041a380c6fa8e0701ae0bf4b144239994207bc309803f010256dc6808e031bea035c17e8e2b27624e3411c4d01994207bc04095b71a0137fe739873e9a033bf4309803f09ce34046f98dff1c72398c13495f29bff34046f984e71e4e184c01f8dff1c823d840f54e419dfa097c77a4dff8c2600fc7b0827303d537ce73f8f269a033bf42738d01186730cc73182fd1e4530ce309803f07b2224c4228c331c7a38e41348e4098670bf46198eda9a03184c01f84e71d5608e2619c2691be508e61d683af03d607a412e8215074a1c041a841ef81023284adb8f051c920bf401d81ef2c4a18447c341ef9e0a392406b82fd0076139c9c44081994202040f782391eed1a5e01380ac868f07a416f82db90ae20ea11cce0d2b6e3c1472482fd076208e46458efd04773b7c148820c8473392427b8f8b18663df20f7c081194256dc11d8df5068e56dc70182391bfe035c17e8613007e0eec10683ad075e0ec467e8d0119160b6c0f781e91076211434b423981ae0bf41a38238986f201c43e4239841a0eb41d783b119fa340411c8c8a847708ecad2823b186e13ec8034c378476396c27c8fe709f20bf461b8613007e58dc0f4883b26da3fd40c1820d03aa0eb43ca83a904ba0a4449084f92c5a3b5c7d94e5b9cb630cc733500789ea395a61bcefd2c7e38e211dcefd047638e477e8edb05fa401c1d88c8b055e30da803cefd1db6035c17e8613007e0974ade4efd850639b211dcefd04763c9a77ec23b1df93d8606b93889dfb39fc11b423984723bf273fc2fd1ccd08de73f83ad076234046458237186d3bf6309803f077607540f781f12bd108ee77e8e631e46184c01f82fd0476097c0f5423b877608ea73fc613007e0eec12e8e7e9dfb184c01f82691dfa38f47558e408dbb036c36e4e418c2600fc10683af03d64cfc17a82150436) (ReplayFast.packedGroup 6 0x160c6e14de1882e59b47264559942e3e8c2ac8fc52c2a59a43dc87c70b7e1d34b1e964d1fca154c2748de0ac9b16f4b268dc3021a160c5c5564d8b7e36f2b1ec5bf1fb2154c6de5615942e059c09a9614ac5b17042df85411b5d58567fc87391e913c062f285e11e0112f625e83f10fe92e3e2e085c30c42187c75c94691ed91ffe1df944d01b61ffa2acca17171e3e3a2abc5590aae4f3a5c7ca17171e3e8a7f7c5c10b863b2ca348f9c971f059c7f781671ff21f1c3dc874d171e1ce4804c1351e913fbe310861f1ba93d8676a94691f4d37562e085c31db251a47d64b8f8072182c1dd85c10b7e3f147fc84f507b222249b88f611fde0f249f484df1e56076441b8dbd0b7a170c21d8dd50b0604345c74fef8b7e14447f285531bc13d862e085bf0bca1b647b0963d1fc93e8e50b90049db717046da4b938b82170c310861f1d9a51a47cf4a1782ce3e8c5c9935d1fde3b6c7bf803902ce182cb1a8fdb00fe0efc2e085bf0b863f746d18da51b2a285c1ec84bb097a10ec44487f5106e01341f890089fbb58d47ed84eb1fd13b6e7f787c12c2a182c76d962d1fb93f462de85bf0b0e3f42b16d63509ea3f627eed6351fba3f7a76dc4ef1db55856b1a80970f8216f40d481b10b7e3dd42a98edb1b72162c2c68dbf170a062c1d08f8918ba09fc7424fef9f7e58d47d88fb91ee213bc3e087b90b7a16fc7f78da51b4e31642c085831b5a592c5c054e1acda3e7a5c9d635012e06a40d885bf1cba39440c38e550aa653845c984e91cb153867288e5d2c6a39542a987c11db616f42df8fd18b1a36e27d1cfa31cba39447e88e64a89b154c36e500f8ff2191a7e8c07f09ce059c304867d201e39542818e4b00720f644448893111a4dc440a884d088e4e447e8500f8cfa059c7b093711222403c9c8c27f1c65403e33e95b29fbb00e41ec8889112622349b88815109a3f72804c61d27de3e7a7fec6eb01c60bba7d1c5070a1e139c3dc85bd0b821f1c2df8fa31ffa3dec7ba8f711efe154c33e8daf1b723d842a088a91b7a23343aa834d0dba4d1c7834ffd82ce3ff47f4841d1d323ee41dd94070cfa22344268893102a00e4304827f2b164e447134ffd8776501c446884d1126205444493710072059c3048fdd1f6a10747f78e8d044a562a7f7c27f1d193f7603f867d1ec2111c7e8827f1d213f4603f96149f7b1e04140937c9f47059c3dc85bd0b821f1c2df8fbf20023fcc7ef8f890aa6182c01c8daf1b720f642a088891b7a231c3aa834d0dba4d1c7924f85883a3fa27afc321268d0d1e30983469e4316fc2e193e29de756e42de81a9036216fc9ae962c9d3b1e542d34e6180a6188c1fa4e258dc6130a3ffc8cd0ffd24c6a2687429197235c4044167a01e059c74e48a78cfa232c46688a7111e111c001893082cf389473096771f0a3e8c7fe8fd11fba13bc0b38fbd0aa64024307867d007e24c4444888d26e2231c42684470dba020c7908ef30dd6038c17783611ebe1e0413e869c9c4b59dc7c28fa31ffa3f447ee84ef02ce3ef42a990090cfa00f406c89311112224c9b888c7104a3d8422386dd01f638940418f2102b205947798f5f0506596a7e8cfa31ffa4024b3b8f850b8216fc1e493e91e423f44730803d09f6035c4988893104a03fc17e8e9c9fa3137c283900e9f473e8cb278fdc9f47059c7de8fd101063bcc0ee807729c25934b398e611fde146c7d183c500ba043ab39cfd10022000cb398893104a538427380fb01fe05640b38fbd01063bcc03f8e2500821b5c1418e9d060a3d7a7e8d67311124dc4a7084e72012059c7de867d088e593c7ee8fd11fdd593ea7084ff201d3f46b2685c10b86593c28d8fd11f4610acb06567d80ba4fbab39d4e109ce4024b3b8f850c1e59cab27d0092cee3e14307964d0976593c4449673ace60f42b27d0092cee3e1430781671f7a19f41df85c10b864dc4222845b1f4651a402e8ed127de075430e8836a9c34024b3b8f852c9a1f043dc85bd0b7e169c2d4815929c238940bf81831cc21e6401e964f2c6a24c46d28fdd112612f441280faa9c316fc2de85a90b4e4024b3b8f850c1e059c7de867d00fe00e413c94e0acf71f043dc85bd0b7e169c2d481830f3159de80796771fba59e62819634acef3fbcb26851b1f4659b62e085c32cd959ceb398feeaceb4d1c09a8330ace7586c2078fa2ace3171c22d8d9aacdf346c5b585831a3159b602e8427080559ae21895b4acd3141426f566181b203ea0b3c1671fba58262e085bf0b8611442278027056b17f427242b3ac12224a0b3c5bf0b86059c9f18e2482cf599c779807d2cc23984804867f012e16f42df8e9d0c2209fc01b82b305160ad40b396690b5253863be900902b25382b34d00904fe059c15a85bd0b7e169a0b3cf5f2012025c3e087b9035206c47fe879d0316059a15acf5f201209fc3e087b9021a403c2868ffd0f3a059e3c0816716ad0ace01b96611cc2402413f86112cce3bcc03e867f0566056408680a1102a246434e877d201e1c2409a87b90f8e1d52159c037201209fc30896671de601f433f82b310162054409936d1232210c11f8699056a4cfab33c5bf0b865976049868f08ad0ace01b900904fe57e41598f852c9a3fbc28d8fa3084e5972159c3c10b7a16fc15984e709de3ff480796658f2a16aa159c07d0cfe00dc13f8611280e)) (q (ReplayFast.packedGroup 6 0x5a662e085c32d3159d65c9861f0c4218e4003855b2c4a596c17a82ff1e1659d47a84b938c3e18845c98feead3f0c341908f0b01ae0b7ab15cebd2c2b08aca86c05b1c052e4e310861f1baa2e4c30f86210bb617042df950d2d2e56fcb1a85030dd258545c784e5083a58aaa86d6a317265a7c30f86210bc6187431c966d1d7a5a54115805b1c060c34785965b01b60b7c42e88232a1a5a9e01d80fead4b1c042d656a3971e10745c9969f0c725a3c2ed80d9288d5a860bf85a89727187c31084e71baa58d45c9969709d62e3a5c9c4e70c3e188431c96352d2e13b42748007172656e4b12569f8c3e188431c8fef2d3a001cb12969f2d2e5a8427484eb17262e3cadc8dd4ad43188430f8eb10c725a74b2d82270ab6001cb1280471fde1ce43e387b90eaa176c7848b8f1baa186428783e100e6301a784c03f083a3c22b4fc6392d3a156c310861f2b7e3752b4ec1b703525a6e0798138ad333c2ca348eacad2f17042e18ec728d23e5a758c5c10b863ccca348eb0ac4b17042e19624ad2b08aca17568f826a156ab46c03f1e11596e2e085c32cb559d6071963d82fa4cbab0dc5c10b865832b07c1b70f8e59d2afdd5fb05ea0bfc78155fb9e5a0be477f4ed789de3b5aadfc50709bd54369ae855a9bc308940b3455b8ab639923fec60d044a583a2adce6b02ce156c6f081671c6618343fe86192a1a392a71dc5bf0b86022c22b4de18cfa19fc72896671c75156e2ad8e4b1bc239623fec1671c6656fc72a96350a06139c72582730c1a1ff41e855bf9c66001c6fb81672b7e392c02495b91cba3c8472885530b7a17042df83df1b5e36e472c85c70a36394c2128e4cab7f1834a86c03f07aa224c42282252bf53bde3e587b90b7a170c36784a49c2b105c2088f7a9c033804b338e149de722549e34ddf9f7e154c7ef455989fe58d2003c0091c663bcc00480072cce059c73a85591d32377c7428ef71d4d377e74a8ea7007219fc136807d0c1216f42df841d09ea24541ea94011112224c1a988c7102a3ff40508e790b12163c36e8ddf0a0e3a422acd6671cea19fc136807d0c12156474280391d2a10749ccc9150efa5a3a7b0c41d2afe54341ea4ef78a1e02fa779c0091d41385e44483d48b5717042e186210c3e3d822add61b082239322acc50b017d026e13f82671ded00260b38917107a1fe441f884d044a09c430680072cce1f2c3dc85bd0b861b3c00496151c76399433f86c31c2e192c729840b094900260b380090136137c48b883f109a210c4488271006e18342df85c3017e113c33b939920023f7c7c484ef07b1026e48b883f109a09c430685bf0b86113c33b939909ce210c44880370c1a0f647c4850f202900263e587b90d9e059c004850b0f961ee43678167122e20fc42682710c1a16f42df85c308a2113c00f86770bea4fbc25587cb0f721b3c0b385bd0b8610dc99c93991fa5002648b883f109a210c4098271006e18342de85bf0b8611442d485a7089e01dc0ac877d0cee026c06884ab2b7e3f4a003c1670b7a16fc2ac855b000e183401b8271122e210c40980090b563efc2d4807f02b202822d5c1670c1a00dc13889170b563bcc7e2400990862244273850b0a1a00247b88f890b5719f403f85ab09ce142c286968ca76f224c6f5c845122f00dc3068271276d00261eb841d1ff1001e2ac855b122e059c3e587b90d9e59cc7508e91000e37ac74a40078c1200e40048003000e17047b88b8f0cfa1b0c13c939912224dc441b8447097612dc7c7850d1bb537ae30480010b7a1704746867d0d8609e4b3693991d12187c20b851b2c7a37aab49c4ab1f5d5a4622d8e60ad1f16f42df85a70b5a139c0ac813d87b204f405049179d42156c2ac8167122e139c285850d1f8a3e3c36182792b9d245e746867d00fe18242de85bf04f24e6448b8813014205642d4500fa01e222ab46c84311220f647c7568b8c123f546ea8e1f08b65a2648893711c255a1eb368e888b5716f42df8843107e204c42680a10d3a05643be85aa9de7599428696731f62210c44896871de63dc2b43c3c1280e13ac7da56858b7a170c25556838c1a4cfab3fc60b2cfd59960c085bd0b7e1434b3248a5882a2292b40c30f1d7159fe1ea9677883a106c7e556738a02137ab2dc6210c3e365673894691d112c8620e83d4942f04f41ea455b8ab2394450b855b1ca6116c72981670f961ee42e18b208ab73654725803902ce182c20883d5111a21342de85bf0b86156c2d3877d1cca19f4b2c86948ab739646ca8e4b0072059c305841107aa222444a96150b7a17042d985bf0b86596c39887351cd613fc72a851b1b5e0fdc6cb8db10aba156c027805108be23fc0cf81c91619596e725803902ce182c1ea888b0ff258542de85c32cb2191a6cacd952c9f10c49c84e9d8b7a16fc2848e9d1de558f64888913112a1fe41fb85410c8d4e462de85c3094d3656729845b0b7a17042e18d971b36396428d8e550a7213f46ca4a179c9a58f47288a170b86170472694691c6e07541df81672c2a182c01c961b2c9e0f544488e650cfa20c436c942d1caa12dc9c8564f89ce39949c8ce5102ce00e436193912b9d59363ca870c942f393450b963dacda392a50bc1671cb201fc3058039083a0f544449371088e19f47324559942e156473556158b82170c310861f1c6e51a47264fa39716) (q (ReplayFast.packedGroup 6 0x1c01a93991d7134be31c8f211bfa001c76696671d52002420b83db1a5e3ae4305803d07ae3c844498dfd102a058c131959c9a5f03cc76685bd035206c47908dfd030e058c6978d338b8e2e1a5bdc04516f63b6430c850907c12dee004841701e617040d481b11d9a3b6430c8d33274237f40c38ec702c6146c5bd4d339e423afc2e085bf2b7218647668d3127423b1c28d85531b0134c62de85c3086259c47614d2584560c841a842a98f9e06ec182830305fa0aa476c8f671e923cac40ec05b0456176e1908e030bee2072154c2fd06060c1469282a91d723d347988f0704561bac2ed42a981e606dc0d481390c32011417e83db00121f2c3dc85bd0b82170c31c82a92c6a0f842189331017e34c4366851b1bb637346ec84871e223b0c375870d0b8206c402d822b06423004175820b03c231ac12194208553002420b82fd060a17042df85c30a06142469986eb05523ad47ae8f5500b608ac1908e030a360bb42fa802708ae3d4c11285531811176e3e581bb00b6176a154c5030012105c3e587b90b8218e4154822b00e63b1c28d86cf15fa0b3c6c24d3381e616f42e081a903623c7478a851b1a663c3479081871c0a058c5bd8b970862171c7884d338b8216fc2e185531b9e360422d84311e210aa62848503001216f42e085bf05520c841a68ec71d9a146c6998f211d7e154c76d962d1bc934ce76680f30b8206a40d881871bfa058c5c142a98dd616fc2e182ed004e114428485030012105c2e085bf0b860aa47638ecd1d7e146c2a98dcf1b02116c697c4311d850aa637582eb06c20bb401087cf03760aa2692c2fd06060c143e581bb1e7e3b2c7ac8f190456016c37585db8642082c175836126e90f6e1ed85db1f1e13e47fc45db8bb60f6c27396351eea13e47ec45db87b613cc2768f7a87b70f6c30c8ea700120f6c27385ef285a1864692967b008a02fc1ee84310bb613b469843db89ce00241ed8431266202fc69785db09da34c4b1a8fc51c5e405413f968a8bb718347da8e1d1f96176c7f94d318c1a38647d88fc71fbe176e22d96890bb534be27394331d2258d47534d25a00a13c47f24b93913a210a5c7c5c10b86365230ed3f328090816071811082bb18649984055a71a5a9a004c15d040a3e5430e8fef08623db42058e890c1a375431c82250012156cadf8fa72d2e09cc275958a801305747448225040a3e5430e84311eda00fc7f7840b00123d443068ebd00aa17dc27c83d71e12224c18182fd108a3ac4b4c88e706420bac1b08ee28c3b057410293911f2900260ae82051f2a16f42e184a702ba3a24306826f044a3af4004822b1d620bfc0f2883d0ff216ac205864d0e723fba004c15d1d1209bc11282051f2a0024b1280410c1a3af402d85ab0b7a170403a840b08623db47f7803f267e210c41e88910ff20f5ca2a9418840b05741028f510d8e1ee423f86390f961b5475e8dd500aa17d42d58e890c1a0024112826f2c4a38ec7c88b8f0ab600ec182861c971f0efc0e985c10b7e170cadf9697171e34946978d3103ca10ec25d9566971f0be417f96991ebe3ac2102c15d0d8e1ee423f86390f961b5475e8dd500aa17d42df8e89044a2e3c003855b2c4a56fcb328e3b2d2e3e7c7c88553182a34c4102822b268e3ac417a9698971f057475e8e890f7211fc31c87cb0daa016c02a85f70f9e06ec01d861d05fa0c0cb4c8eb1064208ac40ec2eb06c20aa230ec6c70b5616f42e18d251a66120430e40099baa01542fb86390c1a00245c7803b103a139cb1a969709da3fba5c7c5c10b7e035406c84e52d2d05762e185c128d239c42e185c128d259b475c8fef0c7205742ad84f92c36102c305803d07ae222c3fc842b1d8616ac3fe45db84fe387a188c3051d6905762e185c128d2586c2158ec32cda3ae47f78dd500aa17d431c80f32b7e001cb4b96251ce23b542758e3b007e1b0475f82732b9d0156b3e8e8900aa5a64b158eb12cfa3af42d586390c1a089c0ae96150ab637542ed8f6d007e3fbc39c8f6082bb0154b4c962b2cfa18e41888f6d02ba156c6ea85db8f721f1c30c850f0eaa5522188c0552d3258ac75882270c1a00fc0f48843112200fc30680552d32597cb4b83d909d63fba170c041011202aa0aec0552d32597cb4b962b1d6200ec113860d03d2210c4118fef01b213b407f40b789e60f6202ad67d1d7a016c2d587cb037606dc2d987c703b20b4c2ed8eb1065e084410982151d124dd430682f52cce3e441df8dd52cb6035c01d81e91076210c42b882310262e3cb4b86e305be0b845c983112c4a09c403f87f50142027409f815d016e01525c9d6671f220efc0ec808917260a0c42b81d9106e0b8433b8f8aacb73a24306821503b216ac31c80070ab65894adf80892d2e1b8c5c993b182fa0a0caa34b93acce3e441df8f5104de079441d88370cfa3e9a2edd67d1d7a5a5474485db01ae3af430682fd007608940f4883b1086375442b88232d3e1b8cb4b8b8fa76258d230ec60d044a1ff4a6d81e88bb718e4b4745ab8c721874310861f2cfa5aa42ad85ab2d325a8c09a8eb08b5718e430e86210c3e59f4b54965b0ab62e4c2ed962b1d62089cb3a82ff1baa139c2878f511ffa3fbc5c78361083a16ac77182692b1558aeb3e962aad53188430f8b930c3a3af4b2d961585fa0c0cb4c96151d615a8e5c982f52cb5) (ReplayFast.packedGroup 6 0x6c42be82a90a364d740c3845d1b62117e2e085bf0b0636ba22ec5c117050aa62be820b009e59e430c81a9036218e470c800701e6061c0b185bd2cd634cc7e3420b809e59e430c80090b7a170c79095b904160aa422e8fb12cd659c47e3445d8c3259e4adc82a91e4217042df851b2cd611747d785531b5d11762de85c10b8e36c2154cf211fb63ee428d966b0b82170c7e7845b1b2d082e0278619001256e47f496791fb23c847da8553041616fc2e1845b1b31082eb358fca809f00241de85ab0c723854154860b009e001c2ad95bf0416117470e8e951fe63f6478c81d3007e1b8c22f88371c2d117e33b867d1c763ed222ec20b0c72013c2ad95bf000e0aa430580091c2a11747028e191bf658fc37180db0a3600fcb18445d841618e4027855b2b7e002470a82a90c160ef42d58f2108ba17a40e9803f08be2224449888b118e21143fc813516f62e441138f3b1e6a3bfc7a2867d2bb52e46adf85ab0b7a1704abf94551be61ce42868f3b1e6a3bfca268f4096f7085499f81e904ba56c4afd45e9877a39e47488ea11d1a076428d86e301b613ac33e85e891b3231c26147638a363aca22fc5bd0b7e0f5c27396a109d613d47ed445d8f8206c41ba837902fa02241419516841700241f286390552013c2ad95bf001e4d1c190820b086e1f2c3dc85bd0b8618e436784aa84171f1c31c87b90eaa182c70a820b1d2a3fcc79f803f044e11747e5845f27e9117631c8ef6841718e477b87cb0f7216f42e086390d9a082c39c8d871b1e553428d8fc684171f2c3dc86390d9a170479d8f451e72146c3608d84809f0aa40048e150416013cb2f83db0c1600f41eb888b0ff2223c46f80f3001e00243b181b703522362027c0090416013c15483db1c2a182c01e83d711161fe45bd944708ba16ac17e87fd1e212dee06a8dd700a1117600483e50c72082c0278437001e016c15483db1c2a182c01e83d71112231c73c80d705ee1172105c3db0552182c0048e1504163c6406b9447146b0bf474a420b801e016c15483db00123854305803d07ae222c3fc888926da16fc2e1965f0dd63f6474a80d903a6511c18183051e7e3d641158d250642380c397820b05da0bac2fa8ebb051e009c1b0845703c23bac4908fb4809f013c9c848d98e5e349409c47639d76504c697445d88ba39f46eb822b003201d222ec2fd1d22146c712405181b2035c78a404f88fe0aa41ed80091c2a182c01e83d7111e237c44988251112231c44a85ab0b6611742be85590ec60fdc2a7854d001a0144027873501f607142e688ed11b234bc2608141100d236615483db00123854305803d07ae223c46f854f0a9a224c41285ab111222541fb800d01f6511c39780f3001e06dc0d481390b8216fc1158d251812157446c879518211d8e22e855905520f6c0048e150c1600f41eb888b0ff216ac2de85c30a3634bcb2c864a88bb0aa41ed80091c2a182c01e83d711262094079800f036e06a409c80731b2a11746eb80d501f61d8c11296211a611d8e00483db0552182c70a803d07ae222c3fc85ab0c961b0c5bd445d801e0f6c154803d0012385430583d7112620946ca888b0ff2223c46f8889118e225407983bd0b5617042d985131be634bc28d80d928260fcc1fb854d0982130c5c88a35017a1cc402887630b0611726f9c5ab0b7a1704abf8ddb980215046014d9582b203ec06a80d901ae375c6ca8f149baf17042df8dcf8dd213926cac6eb1be50aa66ca85c10b7e375c7ba86e909ca3a1406a83db0c1a00ec1548dce9baf36541ed8e850552183406c803b1b9f0894aca4d959ef6002431c855b1d0a56fc7ba851b001238547bd87b90b821f1c31c81350eaa3cc439c8227181e01cc6c34d818dd61c1a698cdfb02c63a62697c2251d212e5e18181e896f7002420885ab0c1600f41ed83d711161fe4326872f112621140078ea103d20c0c17e8f451a4a3c922aec55d1cf20c14781455d85fa0bec740445f91161fe4b09400f9d96002431c8417001e117c75c8b7b0b82156cb348ec70a3635aa22fc009082e16ac31c860b08be2e5c2ad8e7103a634bc763855d09bd34be1de851b09d60f5c4448895118e3c0441b86e31db2583c756445d882e03eca098735028207140cf880711fe23b422e85cc972f002420b800f0b8235ac00484170c160f6c2e085bf0a363b1c1e493e9172e3ab2007c5bf001e17041e493e91d5a36042738009082e34c475c860b0c7215742ad8b9781ae511c17e8e708db716245cb455d8a0e3b6222fc03f1ce1003e6c084e71a623ae43058009082e16ac763851b001e23244668897111e0fdc00083d6801f3b1c00483e50c7234c421b851b1b02139c75c860b1a5e3afc20b83bd0b5616f42e085b30b860f44444888b112a4dc43fc83f707e63c04007800b00a2013c22f8837088e1b6c3b1855d09562c346d886bf0392191c0cf873511fd36066988eb91a5e3afc00485c10b7e36546fe8d811d9a13d46e78ec70a36154c6eb4d95801218e42e0800707b636547638dcfac6a3b626cac51b1b4536066988eb90c16002431c84170b7a16fc2d4815902fe156c1ed803d07ae224c4128ed90ab203ec06c8ec69a6334bc75f80091b0234c47664d819d3a3b62697c009082e18e46978ed50c12360405f85091db117a62f484c29b03599c7548ed50cfe3c846fe826d00fa))))) (q (q (q (ReplayFast.packedGroup 6 0x569c15080731009311eb549168900b311c40291771be2596cb59c417269d596e162965a900b1f343e58041026e04c4254846f100a06f2150d6af06e6569c03982a0ad630b0c5a042a1845617aca4096592cb61aec1508df12d5610549f49176854352ec35d87cd0f961edc0209561026206f434f82a1267259ea8bbd02d04f245dab57d5a729a70b14a6956ad837a030c05656aba30609e481856a984ca447ab51c7df2a355a26b44919cad3f019c1075699a32a09948935697a3261b0c8ca568ba25a098c81d568984ca44aaab9c0c32ae5409613c8265204959ee8c18265224559d61618b12ace30edc7398742acd750442e754bb835a52ec152436386c60bbab2dc2c3160520ae430882aacb30b0c1578abcaca31d84a94562d8d864b3287dc0f70282512a871d0fb21c558ae98386c3261143ee36386c521f5438e87286c321c558963db87c50ea958763ea873eac33034481a5615a326087c8884c4186860cdc62056138e12186ab07c8b7125957ce1678a9ea90357cc3629480abe746743639182a2df103c8b755db83965362402c087100956fe0e8869eab6313fca0454818d86460244fc3e7290214a4469889ea9970b3c54b492ba996173a18fc923125e218c442831f03260eda450c8a1125552ee1b3808f2975569ea198c60ab3f22141db55958396546aabfc1b326aa55ce04482a4aac306940bb86d7054955361f38528aa5b072c2a594d8aa2f0b3c5495461859e2a729ead46127aa3e42a6cc7e729b23e42613c2b9184d545635d84aaa8df0b3c55253ed8ece4fb2814c2b9059e2a42320c183015d0dce1b98641205251bca8b9514aa37152c498c9310b9d545e30a83b322a15456a37902907664532a37d46f22ad53e60fe9328a8df18548ad5029a05218548ab827728de3182a75c8131c4d51be814861522ae09dca19c2cf153140a63df87b70f3240a4a1954078e2a1d0a051c799059e2a9a04fc0a30006027a814d0290462467a814c277205209dca0354338f7e1edc3cc9157286608c4a3794d3857a2fdaa46c42d28f70174755546f858e1a4c1608a8ea86708c4a19544d891231a2a19cc61280f0b2c5d2464186e6468430a919c86e717b431c8373280e1b0c320827704ca09d489f911d011208a412b829f04662fdaa16caa3056e30b2a03c37322b20ecc8a7437386e6190413b826504ea53e488e46418d8631821b9c373280e45621b9c3730c8218648b4942d2306311c8bb841100e63122a16c6c718c150666328383188519068ac87bf0f6e1e6432053f3811202b2320cc65071e30d21b9c3730d864fcc5fb4373a83245643df87b7043e445c320912d04c20dcaa0cd159174a501e13a826129f244b29f9cc61057e2c4a9f5c5e12b654fa602e8404a277188420d864b120a2434423889126de0f521b9d3eb06e61bfc3cc5029a7e631fa13ad02904ee09d481d5029a05209e48ac4c4788d64ee2320c5ed0bd64fa21b9c5ed0bd6016ca4d8e03053e0dcc89d912d06aa31143208c46a7d717b42f5805b1c060dcc16593eaa7e70e3c61c53eb98fe0e0c62253e9853e083c00f825686e71efc1b98375053e023c12b47ff828a03c223cd3e708f107660ec87fea7431844b0c42db8dc60b6a9ccd5872a2921a62dc886885cb180417249158c1e24520f7d5b703dd3ef63078fbc816f00f405b4b2180722c82680c0391a0125163ea89449d6f089475b47a7890a1e9a767c03b1d9d37c69f58df0a7130e1ca3d4df381d637ca6c2c1c51b0934be3098d2e82db160c0b6537d806e58725cbc03b172d082e305820a8eaf0eb43ab50078c42401a99ac03907b14cc630496129c6b183c9be4e1f8c12387a135c26b1c693e2e06393349e23184c7c5420384da3c42094c129040530262738c08a65304849c451c18d5e5582859c3892ae53fce1cf94ea9fdf0714a694faf8fda250a490c3bb280d075e0eb89209f231f9c9944ed18a0e569a1fdc49f07f5003e0078ed09f1700fc1ea4f618c3e18848e04f5f838e4fdc40d80d29ebb0e941d5814906f13cee30984fb1a5d3cd65f6848917e93c4603e867f047d3c260c081109e071caca964f018c4a189c3e8423d84320bd411e4ef78c2e567a775c617270925162a389449d97166c7654ee38e2a0c7276dc089010a4dd276ac5cd2a6e1192765c4c91d8f052c2bb41cf839e174a26cc021024e1362761c62d08093aee03081bc9d6b3ad458884851b353ad6247848116113ac6758848f091a2c4a758cb1109223702101c20306613ab606086a908cd38ee71d90b305f2425a71dc30505f644e20fcc62103f1389687382fd2465385e91582fd21b537f692182fd21f907be0f78e0c9be706c40d78d958dde0bba6c2c5830b9512f62a084bc9a670b5418446b38d661812698c7bf26e534be01f95f29a4b16fca8d4c11827606b4a464c0989da13e47c796351ee905b60a0816c972307140b5416d838a05b25bdc2c5059e2a8225ec7df2abd114622d8d9c85533f14b338efa84171044a37404f80120ef40d481b10b7e170c31c804f2cf2082c1548e1d1fb2001c01a80f31d3a061c7f4816308ba2dec7da966708a23bac03b8ff303ae09b40508b8516fe12f44054b7b8aa62e12154c04f2cf20aa45bd8e9d1fb52dee1548009009e146c30c8e9d2cd659447e745e9acd63f3a154c0090416013c2de85c10352) (ReplayFast.packedGroup 6 0x51bc54fc34f0df61d4254dc2a10d721ad44ac86bb0d62028c20584ad051e309cb6c87b70f8a0b3c0e591e311e2235c9308a9f15360d3ca0486e90ea12a7eb44840b03fa0d2ca65832d08022a7c37592eea99707f41a5865ea4c31aec05182a10d721ac420584ad051e309c335926128dd028e5bd96d90146532ca08c34f2db5028e05196d90d761f14a37968929f25624a0885412be5504638a84870fc6072c19f941123c5028e05186b50d720a843e2946f12b2151c2659460928b5b7c30240a3adb21ad435c82a10f8a51bc4ac94f909965024ac494610dd21c5419f81cb0d765a2424387bf0f6e576c4a2837b014525661678958adbf0f241e2852eadbb077c1e486f50c092a6e54d8a95295e2a7ab6dc7b70f8a19a43aa56d98d625aba63dc7c52d8531d61a18b9c98e31d9c0a1856098df31bc63d853f18e931be2a5854318e131ae63585430a7631ba635cc6b0a9231d244fc717113d5b5e85082172131585624280bb18cd4756b0a8225042e47523a2c6e90e15132e26594088e831d143d28740ad731e54384495992b2255c30256b587ca3b52b3dc2c3055e5ae4b638c2f83a21762150cc2f055e0b0c15086b1156130be15086b118552a9655282b7185d30aeb5a8a98954330ac55051ffa3fe59eab6ac34f271d5b4e2a18c66ada30d04ac856cf8246453ab66c0732a0d5b2e06681bcad831f7cb6056c98b8a1abca8356c785862abab62c6d100e61abc2e284a6ad87048c9f48534ad831724b5fc8f111de249c48d873f0f56506a973c08d04ad4b2698392c908224b9ab4cc57b035614da8ffc27323fd472e8e5969898cf046c63356bd8ebe05043c1882f905e05aa8ffd1ff04be460a633c3e70e2e319a902c8670639472e12f82732409412682491caad771c54a8d51cba302085c8e55049844a087c8865025a0924092977c3e725dd5ae61578abaad6f1674a4a56b5856e30a2618c2b7186130ae15b8c2aad6716dcab45601998a54a62448cbcaa0f129c3685359a6b21732a61cc9905aa329a5cdc48518ad2a465cd94c3057a0ac454854c3973629e41578a7a97370b241618b9aa913171479a5459aa0e5802a26d30d044a4612a19c11b0a4d4c3ea2c85cca61751345514dfd9bfa467a712ce2523094bb60d0857698cf530c2324c4b8b1e0e549ea4c27984e30ac62886bb0906319a613c48d090e309c35d8c4aa4c318fc98351fd8716576a8fbc7e729123e428f1c7e30b9d41fe3b395289c2f385c8bc507b8b2a15e283cc38d2bb541d60ce8464a0e34d24814942c854317cc15050538a96410624095da9ec300fc1ec436986d206f240bc0eb037920161c693d48c930a440eb42a1ad5e01cc15096af102e192435d93490d7650cca16464985425abc40b94330bda17ac35e864904e64124138829f0bd6201430b906f1ec212a483e4f61a7d241d4206965a900b41142f685eb0d7a0a3c10a86071be24fa483a8805108e2414b5995d28c9312a4324465f825a0cc2324c2a12d5e205ca1986490cbe31f430a8aa318a631a424285ed0bd61af414782150c0e1f14118822f27d24c3c7b0937d1076211c930833f29f230fa7b0c21520e2414c8208f7d06861b8637081e48c9312a415096af102e4bb4a198aa318a631a424285eb042a181c3db87c527d241fc119907926fa20ec41e936d108e1fe48fe8f610c9204dc098869f0a6a31e4639854b07ce4b9a83cd07120f6105c83c507f8bd64fa462985ed0d7a0a3c10a8607053e07f41158c3f20fe4df441d883d26da211c3fc820323fa478c98591f6a0ff41c483d841120ce186483f52eda8662a8c6298c69090a12a4976530b867e187c32452ed8bd64c2c9f492ed082e4c22844d0890d8e41f28fec5ed0bd61af49f4828f25d6080c8fe829f1efa472aa19d43326921aec039827104e617acb2d93e920ea5acc6f8861521155ac601f81e8abff57fc41d56ad8a921d12b44c2cf153552ee24787df2a2d205eb578073102d4dae33f8df5985a1a62620c03f297530b6488891926da21149b5933e902f205cb3a82c5102f025c35087c518822a8c62982b7038e30b435d8c69017612140698817115e11941f283e729ce31ca620d6af05421f1481494cb0d765ab40348ec329f212a481486bb2d120a3c10a86072b12310411986170cbe51bc19f925324c200fc6fa489f8236227aa8bc1c90a96173c9acd35901a549868d592611efb188c7be4c418f6e1f1411792772a2e1d5462056ada0521aec2548231299640a435d96890f8a0d3c034813128de3b0c29a863f2be6150c98356898922120c54d5589859e2a52abfc53d278d0d8e0758362aac3070c1ca93f6a9775624788547b806e203cafc409f806e027c407c80f267d51de0449546a89700ec99f538988fe1a7a9add14f08c945de07b944aa29f0f9429a511b8fb24e22330c5012b350dce20280c705490a86ad3837305425abc81293490d760a7c119866128f6596c8bb911b081a12a4b55511b8c724d6ca3b437386e6569c15096af008217c43e687cb2692446c11794bb2ac255fcb56511ba6921edc3e28233053e5a2488d87552d321ce416296b0a237453c132911aad530cfc5e956598452087488a5349858a596293bd34924f21b0c93b406380c60842b45c13103794096812968a85430a8411896aea6b709e49ad480580a607e2150d6af06e6)) (q (ReplayFast.packedGroup 6 0x127624e95be8d7b33cc35e907f196f0b3c65b507f8f6e1f142a18cd903a22ae6a73846b0d3d2ab615c8aad15562aa455b907f15715b8e67987b70f8a1af4676854303a21a7c4c1c46b29ce260aaf9c1c32dc94cce0e187152dc933b69998b0299c733644c1c983156d2cc66718b3099b30adc66c4ce3859e33b266cc2cf19c52cc6b718b3a93070ae45984023adda19744c196ef2be6008c15b8cb4804757cc2a48543056e33840118cd8abe70adc2a3854b2be6008c65856ef99ba2c042a485431652008c5974cdd8a82152c2a38afd00462bea4c1d6ed130633bc66e82b7197133be15b8cee99bb151429f82b719b9260e3e28b0513062cf44c2853f28a2151459984cb16595bb667996ed059e33b42a58cb699db0adc67656edadda2cec2a58b02addb5b8c2a5933385722aba679d6ed26660adc67956eda6662d02b75cad518f229ca3a1c743280e1c4c56f56e9963e2c041f38b2eadcf2b4c1c68a70adcb0e34b1556e385722aea955c01b005202aa1cdc78107350b963e282e5065e4aaca2855d1802a574265bc2b7196d1bf63df87b70df953f651094fd14295a663df87c52d315b8620895d2adb7498c942841124ad205e3e687cb01ce205ab6cc7bf0f6e0e843ce87990b4a1c2ab25c7bf0f6e168cb2556c78fca0edab61c32f04560cca495c08f2d7d108e4958422ad1300fc01d90ccace31f841db5539aa72372a955c02f05dd18b63168408a5534aac36192a8a9db53b4b4496be96db1bac1764b6796ce2db2b15c7e12ce14c8694386c32509480eb1586c70d8a4c8245cc1e7117134de901829123a52db65b683951a6d5afe344825aa93b005ca4e5689804e0bba0cac71503290b9609482e496ef0df41c6838f16ed59ee143828d073a096aacfc1dd050d3c06acf8f012cf61504504559fab3e296ab3dc54b1e0159d61a18d3eabe7152c2a08cb29057070c415559f949614fc5084f01948a150c50546bd8f9a1efc3e587b71e0222e42f686bca9fb120450254fb9f2231ce639888082d3070c1c68c7929f605a2682c1c3071a53f463c4c838702320a5aec38d06fa2d725cccb7516da0e046824b75871a0df45ba4b6797320ae41c6838f16cd2e661c6838f1731234e3e687bf0f961edc469558f8d0e114aac4c993071a275a868c1cb21a10a8605182a12b121ac4a69558985422a42aa6c7cd0f9654fe043808503795226a448a82a0eb2a242408a8480c3018420245298e260f9c83a8528a4cf306429f8c0e98cf023c0de42a18542028c613c2c52ce923762a1819598ce309c0ca959f11b92afe3e294e712b718b49f448d3a856084a150c0a305421f1435786b10d5a1aacaa685c503a2176455f967b18f61004469834902420cb419782c3055e256c5598ab70c0a0f9c3758aa90686499a469cc7b0d621714b3d86af05860abca9f87e115562acc55b87150a86309c46989232abd553635886af01462afc157954d00e65b1c2a582c315522acc1c5834320813376672802319b9256e161895aaa9b0b0c55d553f85860cfc555553792b223f2a8cc5130a2e1ba438354cb87920f0c2885461835a0de2a0ac91b10652afe15782c3157d5046aaf871515bd4fb61f285369b0b16d49f68d84a7f70f94a5a53278b023462985c2c3167520ae09f80f71a6620ac0b4501f84e609c480f511d84ca447282cd32720b14bbe0ee81db03be54fa930c6c90d3d43b645b8882a1a312041f385cf2a6e52d2011c6ad0d5e1f1426581232dbe14d4a288023080941e6060848118cd31fe38a8c268147028c6154c7b83a2176435686af18f531e60e1838d076d31de26a9408952b308c15b8a9498e7249c3a0480586862012635c66709461b42618c5f70bfa1af2553cc31154d31a67c887132b1e21f261cc217214530de33386d095471f540e28aa296ab04fc1c293fa8dfb1bf43cb432d83b6077c1964aa38732163cb5f85ca953f24d43c149bfa1660e2409f95189173189433546b7905205aa359c6b70d6522ce23f84648abf072c45940a38d761ac40518c690b760a844de89bf282a5b643db87c5154602ec2af94f9187e071c2658c73023622e463e833f153e31e40e885d512864f342c98c7f16aa31dc1ca93f7028230da54fcaa3038e4c2c45948b98f6e1f1454f48b38fce0cfc404c5410b9e2564478455f8d761ac40518c69154602ecb6c86b90d421f146368c6b0abe53e4a088c3f18a65b0c2428c730a76319a2afc6bb0d62028c63480bb054226f44df94152db21efc3db86a10f8a31f4a7c81d1187e1a7c19f81c70fc21c5423f880918e614f408d89590abe220463f9591187120260e8869f08fe16eca0494e709aa1ba41f28c7708ca22e445a88850f620edc3af837b0f3231fa2afc7130b761efc35089591166202447e84630276157c21c907b18ed31ae35880a318da1aec6348aa301760a844de89bf282a5b643db86a10f8a31e49858c6b29f20d3ca088c3f0ea2314c374854518ce50246394c6b8d622a8c63c81c90d764c2c6368c6901761a843e28c7d0fbe151c2e788f111da22bc23283e529f2539c61f8c73067e2562626d0ed09d6434254dcc6b189e315429e8c4c8147028c3db81d10d3e1aec3588a9b0951309e08d954c953701ccb6c4959924e557a051c0a316f51ad619b90788147028cb6c86b50d720a843db87c512b22a6c2a2854b28c2) (q (ReplayFast.packedGroup 6 0xe3c1a19645195233ac3b092611ce6299466d48058f6e579cad78b31266e33cc15080872b3e1efc3e28c3120fe0e7c3cc879d0afa0adc1678b65100a15042a38cd92b62336a618c7bf0f961f140e68149073a55540c283750492042c08294c926aa30c4aab5321a956478e143836105192a8e5518b30a0ff1f146798b312bce2a8ead78cf5056e0b3c1a1964516ca2a8c9308cea99eb0b3c67a4c3180be03249948c3105d93c8e2c78a6a9ce7151c2c5952a99ef11fc61b8b5e8dfb166437e4c83856e320caed4cf1856e270265dc3e70a8632ecaaf4cd19ce65872591cb23056e33425a2ccf7168933be16a890110e242ca673c7c50a6532eeb0794b4991f014c0fd4ae3856e33c2532c2b7292e33ac7658cd8902f3c8c432446bad762b8a043c2a10f961f1453280870d5e11ac05380a5039a323c1a481212b4a04a440b80cd0be2555c1724c8f88d60a840438a651976323c4694cbb810e299423582a1014a33ba53bccbb14ee150c6734cef839a234c142932102925afa647c1cd014a05c4990446b991e048467781d108d533be04386af14ca5b3264fcabb163e5ba4a5a4c998a8614f46584c85991a32142a18c9e95cf0adc0e38d1f19ee3274655958d19c9299e1c6837d14cd23763f08ae7164a2cd4583871511b9323e53291e311a52d9e2cb9494967b0adc3f0955f2df21cfa579c2b7190d2ab64bf82b713a529ce15b8c8e930702ec05c8cce90570adc64c481999de2cf2235d54d16cd021e40c8b311306522c40c87b7166229940e88983128633cc3e68b6700da021c042954d26d20484671882b2b5e5aec19d82cf08d614f4a8b446b83a21edc34f8073196e0f74254846b02625b6a415c1d12a9a04841508087011250843db8943012e5bc4556951b15c629cc5cc8b2b10562bca5b3c06d01552ab667987e103a20a843e687bf0d42022c0448087010a553483d942126d20484a8d8aac93070a8453287b710322cc46798b67014e260c0398cb720fe4c8c65b54978faa071c1a195911ce6557a991c7b7292e4f34254846b0e120f7497c932308224b7283fd07f0952525a4c1cb670f6e20645988cf32dca5bc44c1838f29064f340c18709256d2d9e40c8b3103a2579cad78cf30f9a0b3c03680ab010e0214aa693690242338cb5d833b16ce150c0398cb696cf33cc40c8b3119ea2d9cb6280732cd55b1638491e3251159ae3ea81d10f6e1f142ea869f0afa164c254846b29ce338caaf89251236506c3af82b719d5260e03987b703a21a7c3e28ced0952150c4c1554b859e545a67ac2b719e9545e15b8cdaa8232cac15c8ab4a80f122415b8cbca6431abc3e687cb00d204c4b6551e3808204dc098954d0155206640c8a652d8923ce3ef81cb0b9e23c449394110e7d2066aa587df14ca025c15087cd0f964cdc8f195a52642206405380a5039a4d54b77807300d232dc0189517028a528240cd3212dde4c84aa595af06864c84b3594070392552c3ef85cf11e62064ad788f9110a025c06980b918f22d92b35c5c52db1501e03993210b8a552c65b863f14ca12bc983532194ca478cad2933705424c8405380a5039a4d5403494c902714c862e296d92a965bc41a194070396552c3ef85cf11f22214b758a652642478eaa585c5066a0d248f196bb2db21c540e487df2dde59aa8f1d1e3280f171475896c8a3c7552c2e296d916261f7ca03892d11ea072c8f1540786922b8c19a9406adb301ccb765407a80e18fcb64c07319d9234e119805b11a55aee16796f4902f1f1409494ab019a205c0185601846601a4109554b80e6552a4eac9d5130956562448d9eaa9733cc53296c899ef0adc67b49318fbe1c4c2a08930a4c315042a38cd92982336a532c07314c943462ca879699a7347c5698ac715522b2c56787df21a129963e28a65045e4ca263fc3a7050929963db8a650046074434f86c90d7a5b8a532c7b714ca07449308c7e993f32146448c8d2c2a320263fcc7f04621894679866b2b5e0d0c0f34a6598fe08c4312863919a619743648a65193e4cce15b8343067e320264fcd1f16b70adc19b8c9c94cb1abc66482a10f7e1edc0e382b70fc24ccc64f8a6506f60e343cc879d16b605fcb6c96010dd642e417d920e993f071c15b87e12666327caa7838f2bb653ec64c5333991e32046428c8909125aea669ccf32b5e0d0c9994c7f8f6e31fc0e892612a3608c445c4c7faa3618e463f8cd2aa37546c1a1833f1585546eaa58d1e98ff1abc58a8b5f16222bdc56d871518fd334e67996f1068618e46798ae30e2a546a64fc2b72c012d7e75a8af694ef327c6698cbb2c2a339a4e1c2b7138e270c53b89d296b72d6c5b18a7716bd553e64f8cf1197629de38a833f14ed546e67987e119da2cc40e58eb12a3553ee38a833f2c554cceb7681e70cd52b8eb798ae294ef072453b4cc9856e332263fc7e12b2929de3ef848f2a352996b1594fb0e2a32623a1c7e12dee1d0c0e1892d14d229bc5368a6511b631fa35ac6b529f62b4c570933314e129d653a838f072a298a53aca77071a2b6235acd1f14ea2b9459e954f0d69275615b89d4adf7007401580aaadf31c5464b56f78fc259c473987428baf06842eb49c7856e271ab7ac2b719355bce15c8aaaade35bc455455af859e56bab78c2b915a91af635e96ecaddf124c663c2b7198d5b9656082b91685) (ReplayFast.packedGroup 6 0x1f2c58a84d5155a2b4c5788a712dce0c7c9b187e10686070c37583b70f2e220c43e857d105a21bc5aa93d316521bf459b44d5962a11bc357811302421f141a494ab0d6a4e049c982a1010e13544a2834319ee072c35e94d889ab0a8404380230226048435a828903962c543ef846f0d5e1f141a494ab27024e4c355949d0252567c3df86a115962b14554895f14c62b3c18f85410e260b946c28ad119ee054c2e7857b11da10e445794de863f567c2f794ed050d0a260e683a10511044e08984d5105629cc35a846f0d5e0c7c15080871032567c556945106761c5435087c5056e071c3f08ca7199e530c1be85bb076e55a44408ce910ce547c63b8ce089ab0a84043846f0d6a044c18f80230392206435782b72666157ca9486ad0d56567c3e28877024622cc45c8f912bb621f42a3886f2dbe14cc64a8ca32a6a514426a8cd691730dec4818b5c90ef1f7c2da86a110ee15042a38ca5192e273466a837d0e2a514437e956919bd21de3ef94d90b9e0df447889591949157e99982b703921abcacf87c519e23224a2884890abe132c0918c8b0a8e320ca6c8b5906f6240a144c8770511206646989c2863f044c35a846f0d5e2064aca8b232a4e0c7c68f44bd87424f6a18fc6a10f8a0adc5ad8cab193a0b541be8f911102220c43388b72a3e1194b678ce482271ad4011846f0d5e0a84043959f0d42546c58a84bd155a2c7c55d8ae115a62bc42dd87e10e2a0b541be9569166e044c4e194510dfa2ca40cc873f0a7a2cbc26a8ce683331c543f08923063e218c43782911dc606641ad41138e2a1f84089812311a63b8c597945110c61bf44918b290a7a1cfa25ecb152a361ad423786af010e0a8425e8cf703961f7c35786ad0d56567c35087c51172270c47988b3128a0edcaed88830a8e22dc29a8ab527f62c624a2c37b14ce240e481828891e723cc0398cdc9173048c45c44bd8d5e33dc56281cb0d5a1aacacf87c5097a25144e188b3159a151ca6c837b07020a244818a6293871ab432e82872c0204dc43b4945959e150447944bd824612f235acaa300450ba64428c7880470a84043802305d21ad2459c4cb12890ba604382a10f8a2994174802308de270c56087e115c629cc415871506762b9435789830d421f1415b81c72b22333c4408883124e22dc39e86390a6a1b441f288b295cb0ba45608a7313862b8c15b8ce1292e150c0398cb49583270c174802308de021c1508ac10d5e0adc999952903921abc35087c519962b94ac88883116e14d41f28cbd01761192572c1c90fbe1a843e28c8901762b945ac85350b1e5ad2572c7bf0d421f140e6839d283e05241ba857d031e4fb476a4ac185d211bc357940705d2270c99982b70392202466049c385d2008c23786af103256545a28b232a4e347c4e186a10f8a2d6c1c78f91110622dc9ad49c39a3e0ba423786af168a2064aca82b716b60e3c67295db0a7e01cc65c4903839a21da435c38f10d50ba617482a1010e008c35ac28d074e073448142e98542021c3e28a6505d2546c58a802308de1abc04382a10d6a2aec67b8ad30d5e2c7c3f086a10f8a0a341ce8a7118f2220c45b914f29691ad6174951b162a008c23786af05422b941bd839d19ee3e4444188b711ea072c3f086af0d421f142e6853507ca3c8c56094b516490ba6a8d8b1508de1abc15086a10fc20ba44e18ae5073a29c463c88830d6a22dc0398c9e95cb021c14682a093872c54a8d82a1010e072c35a828d06f60e74b3895db1106150447a8b351fde29ba35ac46f0d5e33da174cad3159e15040398cd2804711bc357812302421ad41748ae713860d0c150808708de1abc09181210d6a0ba40898ae7138606ac146837b074e008c368847f15c920263ef880895cb0adc0e387e12ce22204441886711ea2b9441594c31dc52b962e785cd0a82151c2be948f19a9008e31c866700460adc0e3954f292e53ec64b48d38242197409888d2938729cc2afc2b7191a322464084890abd21ae3b0886a917323cc35ec54116190ba609181210d6a1af4a8d811d05d211bc356808705421a84146837b117204c4b008667025e008c85e914905fa484a45ccad315b22b3c56285b50fbe31a235ec819168a347c57a8b3315ca072cac646b5854211bc04386b50d5a04c4090959f050e580412486390cce01b49aa89c313a91ad6090951b0542021c146839d06f604c423786ad2c0218e433380230d6912f65698acf0abe2b0a237c4bd0542074435e808708de240a35ed5e72b5e33cc090846b067604c446980730d7a22e2551c2a1010e2a8a402c3a7051911be04382a1050e12f415080872b3e09245b2824903a21edc3e687cb051a0d9c0de846f10092d9699b94c4902f205c7714aa3873e0a32532c3492641201603480cc88df11bc34f44bd8f6e33cc04382a10f7e2cc43ef95e72b5e07244028a65154607341d0879d05125bbc2be88770b9a048c09088f119c611ac493833b09792a8e150808719e6579c4028b312b5e1f1415b82cf06862dd46548b651f2204fc440887d22ee219c4378cdb154611ac1a494ab05a60d6c11a828695470b54a8f8ee32a6a3364089954519d5299659895af0f8a33d45328aa292570484481c28710ef1f343e5868904b624ac04681bc90d71c5419d82d5120621ac43b8ee3186306641ae4a6583921efc3e282b7059e)))) (q (q (ReplayFast.packedGroup 6 0x8da5b2c7f1286d2d8e0e591f696bf2d7c6b784891acd2d761d787210fa12d6e0498e7e968b019c5a24b5983a2174a5aac6590ca2181234bc0190d2d006e00d802901592d3683590730822420a5a2c63508092cf66fe84171c2d1c9e3938534966f0f242669466964b1ac49bf8b25054d2ca62fa85ed0ce1114e0708b2908a52cd614180ae96671bc437687d08a6f1c8c3e886f10a6d2cbe49c82589653030c9ba4b2581860962590cf1116421252030ceab0c520184033937e9647060c9e14b21917e223258fc6e70dca1f4258ec74b2d712c6e3b7837895df2cd41c18aee96331f642c58761282e172238ecf3f1e7a06f238dc71d0e361812583c6b10de52bfe09081d10e4251d41a681391ffa55e257cc34d12952bb61fc93cb036611ea574c663271d2b9e39094f895cb1abc3f986d495c711fc36a4ae182fa1e7256fc20d1d26086c7f54add8e3e14d226dc4db0af52b662fa85fd09c600842024ad194f62ee415b8a8a959733cc2a48ac7aa965042562c3c500ba01b49f04ac3996e33b2560d5af2de129ee16782b914f5051e3f885d48217042c08283b128ce06f40a394c89577561c018946700b60aaa55cca8d059e307255bc217044646ba156c1db05592ad628b8dcf0a252ace2c284b326312abe01d81e9271a03e2556c6e909b92a7654e82cf058631b2555d65b152e0b3c6294aa396820b0c63e4a9d96560b1454e481b8a7628fa069c1c701a6206c1db4a778bee018240bc07500ae017423d419380960f720c8c1930322205a53ac88110fa219c4378c31063929ce3df87b30d9d29c6329865b0ed129be3df87b30da529b632c86510ed129a6090833294cf195432e8768809f013c0b34a6583a2298e3f8869e93a3184c27980d91d89273e02d84330207011403a40fd8206001407e49c58c5210b433749c38cfa09ccad9429f853e083a4c1cc13183616245a649598c162c824a2c60f1a011e16309878492871db483d492b83a2250a26cc72309b1248e308937c92071db4b5b44cb8e46132a32fc72b0cbd23c631a969e8aaf16dc2ab48778b6e540a3adc8f10eb6363c29c8d86907320e419e83451a951cfe43b834512051bf637e873e92070cf469f4219a37608648b248f39f4636f23adc8f10a8e1d6a312c6250c2e19ba478cd7d1afe15046bc48dd91ba4afc20b92ca91bb107420792ea91b7103c20e841925d5234ea2484f909d643ba107c05b041d22e677988889167184c01f8e86915f00fcae4480d917a203243bcbe9067e2f32435cbad067e2e7a41ccbf9067e2f3a417c0832bd920ae27684f726312066a5c83468ff70d1c309803f29e91e1e06c84f3288d1e16307860b233918be30686110c264b82107c62f041d1d9610d95de8ebb229c36e40b1803202c23adc53d1b051d0eb548c1c8e7f2fa45f2854117c51bf693385430a96302a35acbe917c2151c5f245cfa64a13ac98d455f8c1e4b8a294d6ab04e641f413896aa8a4f160c6d245258e2658aa26ac1410b062e4218fc61318810ba638a831a85cb099ca3d42898e2614920ccc0ef0a2906561218149073a0dda08cc243073e0a1208ac82f0f09044e7f7939d299d0306aa285ac813307443db87c51571021e26785b08047021c150802303a2026449582a108de02640118c6b18f6085403b80c103a21abc35f87b70d420adc0e3933302263214b25894316ba59c4440892719820adc64c8b3c8183546c0e886af05421edc35080c12c96250c5648a6702322c341448743022a18e4094c47f0da104663f08aed15662c6c56e8af905aa1c4c2a181990e7d03063f086af0d4204642dd812901822cd4577886b15bd03060e887b727121a8435787e1023207443db80c1279a0654144c5430a7a2bea0cac7130b761f8439f892d1246236c45b88fb0a522c1c3b08ae882531a8435787e1023216ec56c8ac3158a2b3c56387610e2a150ca9b411995962c945768b1b2ca22b7204cc08705421f145328aa308de008c6358c7b03a21abc35f821500ee0264089c7b70d420adc0e393330fc2321453b9591071e2204441887f124e22dc48d8b3d0d3e175423f857d0f061e1c3d5875b0eba1cf430481130176118c23283bf0c3e105cae989c51071044e6668543195d026603b8aa3004611bc04382a12a3607443db938918d631ec0e886af0d42026408980c1073a0a32060c6a10d5e02643db8a7511ba04542ea8b0d0afa16ec3f0853d0a862bec5348aaf0b26070c63c80c115fe540c44141158fc2045408c8adf14de1c546ff8c7882331f8465d955f14d20ba449741158fc22aac55b8195155d044e3f08b2516362b7457c85b90e26046c2a1955f125a248c49788db11f62214293875f18f212c458e8a6d0b2e55f204ccacb15862aa45678ac701825b4a03bccc91629008e23786af0d560a84043959f0f6e1efc3e2802302260d2409094ab02521ad4a4e828927024e4c26a855f063e0b9403b80272cc651043cb837b0afa173c53989830d421f1415b81c70fc20d0c65389cf13a2333c5b18ce118f216ec09f888310fa544c4038d05116e1d943b381150232034404c87fb08c5173e1a487c5295604849c093930b9d0c7e2f8831e8b9f1abc15b95290392321c1a188b929b21504660455f9992135615080870046044c09086b5051211bc355949d06921f14a5582d302524ca43db87cd0f7e) (ReplayFast.packedGroup 6 0x20f43fc8ef7089e059c2f693310bd10ef63818f7f2cda3e7c2e085c3077a18348028167085e59e42198fcf1fb63fa422d84130a3635da1dece2100fe1c0c7bf80370d72074c99f9005108659b47cf83bd0f1e19d44018053009e3b3411789ce8f1f3974003850f2b751c0e71080370d72184c99f884311221c0c3bac4e71fba4012381c92120011bee2e18fcf2cee10340b3948d1f3d1b9617e8f1c8d7309cc800467581b2035c78e965f1fb519ce3ec94588c0757fc99f433b8ec20b5419d871514ea4fdc0c8c33b05aa06422fdc8f101962d122e8c58f038a54aa265c585128112fe2c3867511c6250224bc8e511a9112e38186fb0c090ffe1d886b90fa10b1e3148400839f073c163861908961424ad541cf839e0ffc618444b88fe2d6422541cf889607440e782c70996185423f844b0ba212fc1ff87af0b76065c3d485d314c615f46d08d671b3e0e5424b41cf88fe112c0e783ff0b762dfa265c47f0896174416385fb0dce1ba430185930995180e53287088bf711fc22585fb058d17463f685d08bf7074434f85d314c61e3c2c9870489d3010c088415382a6322a1fdc04107f512fe1ff8c85097d11c60a581cd030d112e64483ff88963274274847f07fe19cc2fd85b51add112e1ff867308fe17ec27485b50c060ffc3da867308e2112c16394c10fde1fac3824673918a13a623883ff0fda1fc422582c70f5e065c3d485b908fe13a43398db70dca15f42c985970e0a2e0c30c8615193a0e546b584978d6610dc1a28073092d1b9623f8b588ce713a41ff87f10b7236d2274c47107fe1fb43f8844b0f6a0b1c23f8aed0bf61c1464e8d7309d20b1c22583ff0fda1fc423f84710f6a2bb43828c9d0bf61ebc0cb87a916b215f42cb8b791aea0e5435944e9858e0ffc3f687f108fe11c43da8aed09d25b7c3dd85b3066a048c0e88b59281204e426b8569173e03149b4452b845e19ca238cb9718d211fc1ff85fb1799112e1ff852b0fda1fc423882c70dd61ed43d785b7032e1ea42dc847f089637a46f38b590afa1b943598335067e52ac6a846e58b6e16e41bd839507062e549a08d628d671e0ca6696708a5716d459084718a560ffc3d982c70dd211c42bb81ab0f6a16e42da85331b6114ae1ff847f0f660b1c3748471099715dc0d085d288e311c42c984cb118911c622588c507fe0b1c3c787f10e11112e1ff82c70dd21ed4a0443ff858e11fc63d8c9907fe1ba4372844b08e231f42994471858e1ba42d98c6d1929112e16383ff0dd232642d9847f192a11c463b43ff993231ec16385b508fe0ffc30c8615193a53fc6b743ff88fe326464f844b18f616cc2da8a1f07fd112e1e483c7078a1dd21ffc6b307fe321c1f0860508964dcc0dc852b0fa1327e63d8b96993b0b1c30c8615097d326663d88c48ba316542e84c9782aa1de41ba4c7b88fe56fa295c7bd0a5631ea301ceb11add13a62f986030e0912fe27484be992b2c7c37486e5036a14ca646c1d129e53216a468c8495db164caa281a30ba517ee3db87b515d90ffe2fb85fb07fe321a645c14f006132262dd85b51b35321e359847508f6112c0d987270c0932166428f79081a3e6a642c41308323daa641c6292b8931f60d581b31a6215ea63dc1ad08e615ea63bc5310a5e06cc3e2847a98db16dc2da85b91bca1f14a044c698b7216dc6d74c538fda56fa618c5bb0b6e36625e6c7f30b6e2f346b685b709222c3a5e6c5b71b752e5e2da8b218b6e36e24e2c76d0af5242e0aa94b28baf1fb42ca85d712851dd6b4c847487c31dc43ba86048097012c1f048c58b7216d46d848c181221152391c6270e46181245fc7eb0da522ee0248ec0913322fc44c481791be242a337d37116e9073e2cb81ce8c4b05fc220454da8520f5a274c41b08323fb225fcf83083e3de2220c0411d810fee045803087c7022401842c788823d1c163900d04520f8a163c2c71dee3e321f1c4411e8e0fec1f18e690b7616d480986c10c1212544628845172e3a92042c08501164dca24bc5bb0b722f745f683f917e111061638f8d008a110480686172b2d11061fd84411176225446088df058e3e342dc85b5092e3eac2138ff70a9a139ca8244978b7616e4ae3444d846201d2220c2c71f1a01141fd85bb0b7216d423f84950d7e11048068617086608c433786730c4a27140988a650e4e205c6e843fb87f62f347c643fb9fee107c25f43e3a0260f8c7e1867d07f624443628ea50c2209cc34c44418b7616d47fb841f0d8e12521fdc5bb0b6e4dc4220867d20250f8e1638f8d00960f8c2859013032651e45908ea5201a20f448b95991c590f8e1638f8d00960f0c2db847f2006404c24b819307c617bc2f98617201a1b047fb83fb1b4a50d42748fe287f7400c2dd85b51fee2d646d38d9b1b8213a41fd844d1fc62b960728030892f404c36282c71f1a141424b957d0b6e16d423f8db91b761fcc2e848c98e3e502224bc2c71f1a3fdc809804b0b7616d423f849707be185c80686c1083e35c46b38ae51add125e1638f8d0a0a404c59088c9092d2c8620582c71f1a16ec2da88bd092a1b0425fcef72019125e2738fe30b6e16e426084bf0dba035436c82ef1e510b1e5e68ea50c2616ec2da8f111642222c45e8497058e0b346204b218b7616d45904bcd88323fda5dcc6e305bd2e7e099950896eb19f422342378c26)) (q (ReplayFast.packedGroup 6 0x3fd40ea8e5706f603e40af83ad076256e470d8ff1006a0a0414c8e9305164eb4afa88431f66204cae042d79fea075472b82fb2bc63c5a135cff503aa395c1bd80f902be0eb40d381af04d656e470d818502c207d2135c1d51cae0dec1d681a7035e3f9c0c4816503eb2ddc5b441d581f2057c9ae8ff481f33fc41d683af1fea03e4ad68f1681f33a4c0ea936d107603e4774860f007e09a40fa81ea83ab3a4c0ea809701f23ba430783cb007e09a404081f503d6210443c826b02b205f40bf8f571fce0d541cd426b81f23ba4134860f007e07d40f5883f109a075404b83cb01023fd421982690efa2bb47ab83550f020b6ca028fe71fae3ecc12ac5651da107d60ea8097079602040da81b9034e06bc0f9c2f5026a1c720eac0f91dd219fc30783bb041a386c01c826d00fa3a4c0f981592b3a202c409936d1086382410181d503d507ce07c8ee91c363a4c0f98f5700fa09b401c867f0c1e0eec10683ad04aa4db4704820303aa07dca4841d583aa0b6416b883703ea1fd212ac3ad122210cc0fbc77d074d07ce13582f926da20ec9d641f18522080a07ccff50c1e0f2c1d681a7035e0ec4afa8fb301f23d5c0fb81f104aa386c0f9818484ab0ec41d695f51f66025c7368e930102097417c86432c1507de01f8e9283e303e47ab83b1075a57d47d98ff50c1e07c41708e1b03e73a4c03f82810cfa0be49d694911076210c9b88813088e02842a883891da20b6c7eb41f181f23d5c1d883ad2bea3ecc1e58e5701ae0bec0f88097010107c633e8e1b050201fc0b080a11016204440a93712716246422381011c6a3ef42a884e70efa16bc7f340f987620eb4afa8fb31fea183c1dd820d03aa0ebc77e8e1b007201fc3ae8e5701ae03e457687951fce058c27d8b6116e24cd40f8948481f33fd41d883ad2bea3ecc10681d51dfa386c3ae8e570cfa183c0f98a951fae00e40da81b9034e06bc0ac81870f2a13fc0fb871d01f209741d240f985ee035c03f8039014220449c580f883ef1e541d68b1d1fd60e94384825d0e5e3a4c56f8eb7267d07ce1d883ad2bea1d7472b80d71dfa386c7fa820d0c463e640f9879515da056412a81f703ea2c8212ac3b1075a57d47d9807f007219f430783bb041a075400987f5112622b440583d9016e0f542238e130142139c7eb840b0aa2116412e8ad904a92c861d783b119252bb61d683a683e7395c70d820d034e06bc1d783b1030e3f9c0b18b6103e62dc23aecfb31fea1f0c0d782390af23f9c7688fd70aa613bc3ae4ae58bee17bc3384a95877602dc371940294c7010c57249cf8f560d7219dc3870675094e129808d18cd25062b384dc91c7036c5dc41ef83de37e246ad41907260dfc6b048c5a4460bf4869480389d642023d7d25724fa13cc85e47a98bf217c4336478f8bd6101a3bac5f50bda19aa156c1dd05591c0e9c993528df70ec43f986b10fa11b961a1838f06111ae633287ef06961d522f4c721129508eea74818482bf17a4adb8f0502be08ec7c383ad0f9a1eec1d783b11f021b3c3618ca919360b5464845e98d72057c11d83ad07621b9411885e917691b96741815f2b6e3c1411d820d075e0ec4797830f05ea32022f4c15f2b6e3c1411d83af07622ecc16a8bb085e311a4a46415f9d060bc470686b90bd20ec41d695f51ede3e1c33e815f04ba0834491867510761b0c42393711f023df47098f6908b2523235cc20d042e3a0a2f4c2b1056e17a233ac6112c2e248a2f4c2f11c1a0ec41d695f51ede057c12e8f871d06248c01b94eb10850bc67c383b1075a57d47b7867d1dfa3d2c74182f1041a085cadb8f0505f2057c12e8f8705724e82178c20d02be3a0c10b8efd1e9656dc78282f904ba3e1c30881e5107e21341d883ad2bea3dbc33e962f0d39057e7c382f104f209940af8e0c85e30bc4797820d043a2e941788f2f0f9a0ec481485e90de650b22f4c3af07622a9419f8a94877f30f419f8c6285e33e1c2f48e6d1c1a09e433a82b105e208c45d242f18cea0ae41d683b10bd209542fe83af04a6009c1788f051f0e39b47068279283a3dbc1df8677041a07543e687bb1f021b3c31095b30c1230fc6228ed3122119d67c385e91cda383413c83b1185117a67c38edf047609941d783b118460eb4612961f1e0a0b5461044a58c42192a227c44f21ea4b6c2799314889f313427c84ed25a50db609083af0fa20ccc1b68df2886719fc34e442f970236b42c78da6877b3a642178f7f29c217a40b3860d1bc20ef4205844f08661b1c7e74433885e10c47bf43bd8bd237840b38433077a3c847dc86b90b7a170c8008675094a3f3a33ac8a51cb517a62178ef71efd113e2178f7f0d7216ac3258905121e2254422933f000200ec72e966d2cd23e7c7ed83f70a363fa2219d653085e3dfc1de935f0f961ee4369442f8c2600fc35c842f02ce378499f884311223e141ea442f8b7a170c2178435094d10be2e183bd0b7e10bc9f18fb8885f1bec7e785c3291a3e7c309803f0d72116c1ea8c411112224c10a8895108a39841a38ecd00b618ac1118f41026a380c3728e5c877b388401b86b9077a378421984351f9e10bc7bf86130eea102c1eb8893102a034404e95f900fe3bbcb338fb8886710bc9c88f7f0b7a170c7e786fb16bd10be1de8ef71bc10ef671085bf0b861c0c7bf966d1f3e0ef47dc90011246) (q (ReplayFast.packedGroup 6 0x109c883407b80e21b0c30480bd081609cc04f807b267d027e1e2805d0816109c21580bd00e2027c02086c30c1210b43688299237218841dd864b00622414044936d23de0a449bd429980760f1402e840b084e10ac05e8071013e0104361815f085a1b4414c800f213a0eec9cb8030853309cc361842b085a1b44213840b0c421ff44828909108e21349b78e1f05220a641ddc073135d0a66020805d078a0fec018808923d9027e1398609013e245c99f903f20ce00cc31087fd120a2424423884d26de387c148906508ce411a04fc6c30c1201ee41f8819107901c605e842b084e10b420583e500e218bc14c8df118824b2c8de8f8325c241b406886c500f600dc491809f108620fc78d88c310aa213424c82d10d363ab487695608533109c2168071017a10ac205805d078a010424d803103ba0a640ee83ba893702241dd8299a59646f4970829923e50eee31781cf2412097c62041cf84e63102038c30b00e20eec06184e7085610b4368842700ba0f148b391932902073c27584f9231642648cf86e90086298c0ee85f3137a564c14243bb80e2109c216805d078a0aac15281dd22ce464c0e784eb09f2028c8c59099048a298a038c0bd00e10c2e12a80bd00e629ea12ac42b085a1b4405e807317ed01c6215842d0da2109c2059167290246743c283d1111a213403881cfa33a01741e282651be244ac02084fe80e310b4215918100ba0f1434c963b0cfa44ac8be81dd01260fec018903900e2034454540bd8856109c216840b00ba0f1436891d520922f443c28c3d0d8a02f40e7821d042e2ed412a83d1111a2134185803d0776126c02095ef2071126e61e8785093609946f8912b09ff02240ee80308937573cb1d8bcd2256119e0ee809300610eee216842717a20c2c01e840b0856412461e878523aa02f40e78217043a2ed412a83d11126209436880d501f605643628b1301a2588481c430b885a02f40e78217043a30b45da425589f230b20e7c0bd085610b48248c3d0d8a109c5e8878523aa102c88a82731e22223442686990cfa2f340e784eb09f213d48e890a123b209548ee41cf817a10b488a8ab7084e2f4461e8273085641242058f11112621141a386c50f0a2234426963b234630948db86990cfa2f3433b85e5111622f444488c71846024c17e91dd234e1bac1b082ef2702507406a91d105061314821855101a238f422b40bd843e0894205842d23aa10ac824842717a21e1461e911904522ed436281cf017a441413b830b07a22224449888b111a231c41287f9109a1a6434d8e1f0bc2179433d86790efa1dfc3c0864722261cbc3988709120213fc28688e5221e423406c84c5007a158c07d40bd885a08a45da8225043e109c5e891d5017a0c2e27c8c28817b0dec205842d23aa10ac824842717a21e1461e822504521b1436883e507a2126c68e888d109a222c45e87f911120eec0e786990d36387c2f085e70cf619e432387350e621ec448088b510be246c18583070f0600f406b85c7092a02f4233449b881610b42138bd10856412461e878507a2222c45e821f044a4754362825d057e09e4132849b204644042e380412226060c36b4c3d987a087c1129116987b467410b91da9863556c2d84c2184c63082616c1352131308601c8c20985304d48464c25860a308e09a90a098430344afc4bd197a2441c10f916697a3089410b91bc979b2f34112821723892f368be821f22150c4e2fe8312957b0b2c1588abc97730b241588ab0957b0b2455e4bb5956e440c10f914c973f1fac36a4b97974a2e561648a98956f089455b4b838d62008a5b8c33f14fd2da698384a5238d2d6619f8bd096430a34044828495f3222c44688198ff221349f5864a858322cc78882c110312b7e309968c95b308a4111919295af043c09c4acd88561b4254ac71f0a6523160e285830b9919b60f3866d250921e63f5946c9023048403140fda7fe03f2405c37b04de09d21c3c0a30d9d0c56462916a8627091c4a44295870e0b54a9a956b2a3d01ee491883f10aa210c409883b108e184401b827901a21b1404f809d05a219d4005807900f60a540e183b50bc219ec0fd8313062a4f3a381c70328d10b5e27f82d68ebb537448b471d837a04dc197469d851e080a2b5c68b0ad61152321c469168910ce32c871a873717dc2f7866a86ab04d4117945728c619c206ec0dd1065064e285819285b72b5c23483df002a005caf2840485b337ac48742d78dd2159427141f383e60bf4182921a83e7431c17c90b483ab1c8457c4165859e2b3207cc20d02ca3d5c7f881d51d2618440f98e1b1dfa3ba413480f91fd62b7c14886c31be903e67f88e9302ca3d5c0f98e1b1dfa3ba407c815f041a4d7c7e4829984d2184410b82910d8a4daa135c5092d7107ce7f88e9304fe00dc0f9820d075a0ec410b89231076210c9b6881303e23ba4afa95c11f6507ce7f881651eae0eb40ac83a304ba0e9c3be820d03aa3a4c30881f31c363bf47748291042e30b434e41f39d26184413583ad02ca3d5c0ac83a703aa3f9c3be81b50372069c0d783af02c6524472b953103e63c5a135c1651eae0eb40ac83a70f2a3fd20eac3ad076219fc33e8ee92bea3eca0b2c0f902be069c0d7837b03aa395c7fa828b04d605840b28e1b2b723f9a145c1892b720612135c26b06f61f0c3dd879d05ae) (ReplayFast.packedGroup 6 0x23c2014c073005210b421581cf04a2119c1fc80710e064d4c9d580ef0dea14b447895d90b8200b4368805d078a4e04b57824302320a14143839d06c60d9402083fb006254fc0e894b11b820b2456a8b432c8a2ce2014c42d0856073c01488e6839f119c1fc80710e064d4c9d580ef2bb20ff42e0802d0856109c216840b00ba0f1416b9481240649dc037885f0062251c1ff90e3270205449ca407188ce00a4215842d0da2109c205805d017a01c432f81270efe2b442378563281206943da81390d3e041c23987430c96305c2a381ce88e749dc167951a88df0f1402e802d085610b436880bd084e00a4233807115a2170409387812d5e009c2058a63099a135c09c943f034a0a9412188050be5119e014842b085a1b4402e84670c5a1aec237847888cf119c239842d046602f421586d115a2550425fc0e1054d119e2398071004e00642168233017a00a4016842b0da201741e2866d081217ac2fb8631296e4d54b57877f15a20aac15381ad034a06ec12181390f02298c083870b1006119c4e284be8cdb55045684473885651a4239937900e623c2239c635005210ac21686d1084e102c0398473240619b456c8c1d06862f22336c6d1039e4524112866c88e751a403988f128d6024c23988c314f610b4215927711e2017431a93ef005a1b44213840b078a20443c094d32d5e529c5cc8aa3044a496c926928b007e0e9c9fa877d111a213434d4aa3a4ee1b448a28b99227e0a0caf7902694f700a4215842d11cf1b441a2877e9187017431a93ef2bb200a4016842b085a1b44213840b078a230ca40927700de217c01883ff275e438a461cc1d181a20442a0853d182e3014087943e900b5204901927710be0ffc871402980e600a237fd165230e13cc84b43ff860613e456f4251a902088c93b4029885a1d4c12881ed009e5894a07935316ba1fc44788635005a10ac368805d078a01bc40894752d5e1e049cc80e3027206940144251805a10ac1e280710032009c532825126aa0734082813884a300a40d281bb036609440388027085a08cc05e940f0ea600b421586d100ba0f1409c8ad114c6550446484090bd617dc31886ff07fd09460d981a5078a00b4038802700ba2b5a016c1db005a01c2014c42d0ea6503cb1280730052094431a880484a310b4b12807308561b44128480580ba4fbc2169625281e10ac36888f126a62d743f496af294e1e1402088048f0b0e9c055828c8dff1fa4386447991e202f45684251817a0aac5684029885610b402e83c5002e009c014807103da18d44789353009e251c9cc9375049a2d74049808f04a254743f484792962112c38186e909c518be317878522d218248b346f98df21bfc30248b5a902310442fc85f0d8e58b242fd2cb0d8a4b8240cd14504e649e20e7d257250e45243c281ce9007480c93b87391b1a1b14986477f8efe2ae23c0c1cd021604e23bfc2cb05922d02337c1a50271193e55182c528dd192e59582c9180917ce5cc8bc9183a2d3c60a8c0521f6305a2b1c2ab26ee1f14a04862c897f2e646068bc915162d3c5ed8c15180a071c25f44ff8762030c04881bc89374aec95444679792307c5ed8c1d06762f4a1f1c5470a72303a16bc42b085a1b445fb4299a4a603448274265998e2c4a03dc803210d01c605e840b00e201ec30583e30d8e13fc0e784670ac60f4420580bd00e201ec1f184ff08ce182c0e786c7093613d4132903722260a6489d82912251099603d849b09f213ac20583e309fe02f4038860b0d8e073c233856327ea000c1329023207a40cc80b862105ae3b44325902f0aa219bc482426580f6126c27c84e707c613fc20580bd00e2182c0e786c7053217cc33f82652b662444489936d108e1fe41dd864f211a1ce409a91028be7566c847456391162be43fc82650c9618848118299220113fe03883e30d8e01ec30580bd081613fc88b86210c962434448809f20760a648968291227513fe03883e30d8e01ec30580bd081600fc7888893111621143fc891711ce192c3109045053246921f1c49b00e201ec30580bd085610b420584ff2306473401f862107c6192c11092770be6224c4228917267e158c84445f38c160f5c27c813521c90f8e2159183007e182c205890d121e224442283e3267e158e14c91fe89ff182c05e842b08161b0c27f910d0c42192c482890d26da211c44883bb22460a6404f903089ff182c0e7449b80e201ec30580bd085610b4205920309364c248bf8b6904e600fc724449b885a10ac901807100f6182c05e840b093646548eb803f0c42192c16c890f210a211414c91cb267d126e30580bd0816073c2339111206a44ec1488299224d119e361860b04f22be404f43bb84ca0eea1f1c60b20fa027e01c83d480f701c4215842d0da2109c03d92cd0d8e027c8fa82992bde41ba16cc2d90ff9027e038842700f646fc310842b259a02f4216840b052245a431787fd04be24144878847108a4dbc99f407b884e01ec04f8279188e109c815829983ba01741e2804107c5027e03d80710d86182421580bd084e102c04f86210c96243448488c3109a119c0ee91610532387c8af4467817a01c4361807b013e182420586210c9624149b688470776109c88f43bb852219fc0fc800b047d0a66213842b22c2102c02e83c507f640acb1d80d1223e126422c80e0813f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30419386fb084618d42b683e50c0e183430986711be22e8c5d58bad0a961d044508420825b03042b6812d18ea2eb2096c02907fa22d49a9833505ae0ffc1d8961b0be6030419387d10fd60dacac3812d084601741e2826f04e209cc16e90610f020ea216ec33527560d8483041e985ae00a41ff83fd0762586c9a985f301820c9c3e887eb0df622d42fd812d061a108c2b686bf051e1c7409a93e50efe09cc138880b203e418482582fd01ae07a441d885705ba0d4c1d2477f826a2e8c5d58baf175a4cfc2a5883f189621545a382d1091e54b435a877e8e3b00a406084230ada41645d246b5839a555a2b6c0c1057a2e52193d3530be60ffc1b5868d064d0dbe1648a96864f0ffc1b588b50762586c193436ba77617ec9ba43278bf64d4c096832704b20dac1b7871c88470104a2d41f5872a07d20fbc1f516ee341a060c02900ba07dc060837b00ea010414641f7884600a41fe88f1116a0b5c5a2879107ca07dc23494f108e70b2458b41f7a6f211fc250815705922c5457b87e1039611ca060c42300520b5c1ff83fd11e217eca539353168a22d43c8961b00ba0f14060847f094201d4020828d02ae07dc2b6833505922c54a968af68adb04b4ac3878088e30b2458540c18efa03041fe82d7005223c42fd947d048e0ffc19394a7168a01749b980750082010c146845508e20e9a0abc2c9162103061fe82d7005223c42fd93530be62d141ff94a7116a0ec402e807500820a3435a86d326e653c43f980c126d215b40ab40c1825a073406046b580ba01d4020828d0bf651f412388b526a604b42f983ff294e2d143c883b12c36128435a946d0fd620140ba80c08d6b2b9436588030fa1108e1fe82d7005223c445a83ff168a1e441f286b50da611fc250946d0c72108a401c78d11861dea211cbf517ba2fe454187df0a96108a35ac2d70fd61fcc1fe802911e217eca3e8235116a4d4c09685f307fe529c3c895872c3601741e2807500821ad4aa2853309620a341bd8803151230645ec8c1b18261d840e3814306be21d4437887b10fa1584b388983066a1e02401c02907fa0b5c47888b526a617cc35a812d2a8a1fac3c88bc117f62fcc5fc83432c891ad602e802907fa0b5c1ff88f10bf622d403a80410fd61fcc3e994a70f220f9435a88030c720a341bd8bf512522f5c5fc8bef0ec2072c73944238392108a494ca8f17d6072424784228d6b1ad44948c190a92300a494c54b0a8a301a401c05d00520ff416b83ff11e217ec45a807500861fac3f994a70f22200c19a93e50e12256c71d8929256d256e53e8d1f178e2efc247877f2a59200e01483fd05ae0ffc47885fb116a4d4c2f9812d294e200c9d54947870639ca494c7eb0fe60dec368847f17de2f5c5fd8b1917e923c616b802907fa5504a4688e7a8da1fcca8348c38ace14ca45ad4932a8258323c8c3ff0fde1e44065885fa91a51b23c8d37f294e1e449a94327802e516a16bc2d7064d2016096871d10074e0429941578032005c0ba8156864f0c9c5fb479191924e04a3a478b83e6426c17d913c8eff38ec5de838317951d0eaa08ec30555030606085b085af0b2c16b4703a2ae087c88243fd97720ff2336d5cf1d150ff61fe8a828c9753cc9f4463f8a960d0caed462d9696312c5fd45f38c621cacae24563a33e085c8ee452d8fc618fc2a58422897f2d2488d8bd488f30c144e844738a961914211446f81f210740af4467956e59645da43ff8d5e256a1fec2b7176d0fe6a9f96ca86d329f415b8bb086cb184cac54327859e2a0a185d5410cbe18b420482ab0c62544214fc6b1173d095654982c917390946374870c839f0b0c5d2419bac3245fa077c32706d102f658a8b0b0a8e2c42016c7212af500a6077842b084e10b4205819b039e109c215842d0336217c9019481005a03bc014840b026a094487180bd09f24f943fd82fd2481073e10a81ce833710ac21686d116260b24014842b085a1b4412a822b17ed01c6aa0958f097d00b603980ef005210ac213842d081604d401680bd04a20c2a016c029005a04c409b8027033601c41d8842b085a1b440f6863512525abc1438247053a0a7c692955d0e0611549b9430b885610b436880bd17ed00b60cd802c85af0b24589402d80e200b4215842d0da201741e2806f00625abc151c245050d066e0388029005a01741e28041026e04c40cd80312a9a3b6a0cdc029026204dc09a809701de01c419a842b085a1b44213840b0d2e0b5c0f6863527ca5a5449494750efe066c165842d084e00b403880410052017409a813702621a5c16b863527ca10ac0f689292d2a51d4205833501de025c368877f03360c9401383b1078a0d9471282a3037a53a405542a38c6a07b449483b1035a0a8c14e93e701e20a1459b830b0f161e443e843658da20b2456a430b8e1251320cdc3b10da209445458bc90fc2066c5ed814d29420c2a0cdc1c707620df406983b7016a02ec43e8d2517fe21bc60a86bb0ece066a16bc029026a025c0778071066a10ac21686d1084e102c05e954104a22a2c5ff80bb06162f6c16b834d0efe2f241be87e101a50c2e1218119050a307c1bd8f5e85af10ac21686d117fe02ec04b833517b60d445328bc9182e0df43f380d284a318bca40920310be438c27c958a839f18bc45a40ef80e610ac21686d129a501c6014830b0456) (ReplayFast.packedGroup 6 0x184c1e292f5004a00ac2ff801d00ea0854118822f267e4a0c8e9883b00a6188c3018847051e34dc0fd825b061e48ec1b083b3256110ee086851283ef02ec21d89db0ada27020fac6010be2139c386880483370c1487b40f583ea07da041c0830c0200bc1e183c903360dec4db89d90ce626543bf849d144220c427385d10a2603cc07a8135144e0e7c17785ca8ba328844ca837b078e0f243ca8a270b5a1744485876113f120c64ca89d90c0200bc2f8801d1432044438680f70b1a1e54878449d8efe19cc4ca89d906f6180401785f1078600741e383c9093a2864088870d01ee16543ca90f1219a43a476b90de893b265450286010be20f0c1e488310a2615f42cf8593144e1c1c50e85b70ebe05044b581c112d6108c50d87f103a230bc24e8033144628544f4940b0176046ca0a48318c0217c4286943916ca1c1a3bfc67313b20f0c1e4877f106204d428a4831805e007450c8111100919ce4ec89b7074219cc51086df0efe20c450c8135100920c61e183c90b42144236fc6010be21c1cabb870c8ce726dc1d08a27073a27e43b0837b039654ac2be8581061628722e5c3c30b96495c17a92208b970c7c7888341111a20c4943884d1c6903d60e283c3078e0f242c787d90ba219cc96b931125fe5af42e586df114e1314477882901e91dfe300802f07860f1c94482f5247a4c0c96e82ef1e220d4c1b0888911e2481a0cdc08303360f0c9498f1111262114446884d104a00fc4dd92b70c0217c44dc8a270e1a1c1cabb8a21138e0c2c3bf92b0938f139c0ac83c9255a1434b3090c493770f0c94983470c0200bc2f892b713721c343838a271376143486282fd0606486448a924a93772654958858f16ca28824dcc3c7254a0f0c949877d1c6a4ad221dc0b912bd066e4ec819b0875253e92b8135219924561a682ec86430f241904831878e20c221dc38d1329066e04183c3078e10ec0cd92c71e22224c422834705fe0c14418d26d026a437a21dc3c307924b3c7888893108a0d1c17f8305064349f409a90e88337020c4ec81d30c0200bc1dc83c3078a0f1c1e482ff060a066c8668e3b217a435c3098f1105de0bb44448891121630cc1908895143a286c84f84bb0c46398421d8830833718042f883c7021a04d42108a192512286c38684b312062872041c083129e45541e3917b0786459430085f1232a183c33e83d5122a22343be884d232e1a6438396970e96066a4a7d1550786459401e9097026a066e1d991488107020c89383c322ca00ac0cd8039007a40d49d89096833722ac0419127078a45c41e49187078e45ec1e19165005617fc1dc819b0506253c12b82590ada242c1b089b9137644e421e843b14f1066e1e3917b206a01fc1e1916511560f4c4498815013a066c50283c722f60f0c8b28435232a5a5cae748ab805e0f0c00e83c909ce50c437f811103024642041c3c722f6020c34288ab109e271c11f4a7b805e00747844a7981b60f4c4449371118e1fd422283f11d65271e14782912222519403989c712cd22ae1e3917b0d0a020c1e491870786459401788911156111c2a9919112b60f541e8803909ce1bfcacd9034938b08bca32498380560074b03495b8c1e4652494c3c707924bec27990de8c3b0c0c17a82ff21ae4be4913929d1ffa0d841a991f904be187499f48f1a6da5012461c7210d712286309933e90eb272c2b68a1490d74ef41eb485f8f7a1ecc3a8480b8c46323a402c3c307924b74401d0f709e64c5a2b0c1c926b1147628e85608e7f0f141e3832688eb0f141e386af094211d238ec71d0e7e268a2cac5950e3d1ea621a84ac864b0c9410847a7a3360bf491f47a180e61ea23c8c3c307924c7498984ef25b11dfe2c08a1c8e7f29742c18a548e3f0f1c1e48ef48e3b1c742c4858f149d1c764ce85811335192e32585910b1e28ea325c9970b162672316c7ef28d9165e2cb830a8bf71c04a65456d8d7615b22f9c3e7295e14fc3d3456d878a0f1c065847c88471c7cb6f4421878a0f24694436b879215142a4853b14b6232452243278d5e11d2185c14b2a450b761678a3c825b032c3d040c18de21372019c34d290d00a6014961b07fa0ec416b83ff018204b401987ef0fa20c9caa0885e81df18b45fa4033806600a41fe812d0ada0b5c1ff836b018222d41d8961b00ba01d402080ef034a04dc0e881cd26fe4d4c19393ab0fa21fac16e830b075209d2185c36104e90b7611a8ba3175a29e45d58b47175e152c2478395022645541b08ba0825b18c42f993e926a65502077c05d005201d400b856d07fa0b5c1ff836b01820ec4b0d82dd01de1d5c59740ef94f2586c1ff805d00ea010c02088b5175e03bc5d5864b0c5207a2077cbad17460dac2a5956f01de06b42fd80cb174e04b419a830b10d503be47c888511da21bc09183b126fe4da49a98421174203bcaab832f168e0cd4ab0442187061d8460842dd8ada0b0c54140338ada00a41fe82d707fe0304b0d805d006655043a1948d080a02d40d681a500ea17d4318804100862c943ab81e905ba0cd4185873f10d609c42108b5929762dc216ec2dd17462ebc5d68ba7025a2eaa16ec26f08420b741618a8888430b0c54642dd85862a148298a8083d31fcca36412d8a96414c625837b030a2d1a019c029025a0b740f4803328b50b7609680292c360b5c9a985f307fa)) (q (ReplayFast.packedGroup 6 0x452403d82310ce204d43a586ff288a28620d0c083000a068420880130816009400e83c703ea4c04226926c83eb020c2058025003a4e7c03f80050c26068401c80830816180401285f1003a228441d8843108e204c448809d266a139c03a81f5026a0d3c385880483eb0074041840b004a01d400983c3078a5b6c11791ad056e3df20ecd0bd046243ca0d0c0050026020c2058601005e009400e83c507924bc48b8926300ea04d410a83490462435c17692f709e63b3c91340dba592103420d92f6819f036455740a18816009400e807480f745c4208919280270ecc03d801303ea177c03d8005000600fc111933f10862244050877d04324ad43ca93248143177c00283d90342000a03dc00500060f1c8bd92a50c2600fc111933f108622441ec84e714f624a2009c3b3000a004c03d80cf014207648ca895b01b5028600280390772074c3098223267e20ec4219371106e204c44880a0819f001400181fb0c2600fc06741fb805600748aa8fa12069033e3be80050006033c0fd8e35114608660028e3507b224640ec884504464cfa0fdc02b003a3e8484240cf800a020c01283b9078a455494e905f03a6088c2068411267e4a9c959883b11ee20dc1178623236901ee00983b3000a000c041802507720f140fa81d30c2600fc111933f1076210c9b8883710262244050807b253a417c20684110c464a9c95991b5045e23da03dc02b003a0f647d084e70c0217c41e4870d00f502de015801d078a3e8483940a1800a000c2be8083078a0f2403f80a1013a111c22281c1090a033c0a083e90d4e119497888b1016e1ada0fac005000600ac00e915512b607647d0903501b646520ecc8ab22a9036e01c83d92b9e224c40a82cf1c4d004e33e91950106000c00283b30bba0f1401f8223267e210c420889113b2187400981a107b1004e33e80db0d021a0c2f085dd07b210341da857d002628842da85c911da0cdc1a188fb0a461c620d0c4e70c0217c40fa870d14f64ada06dc3c92629004e2ca84212685001606d83c907864b3c00284b703b2000c8b281a103a60f1c963808307720f1496d812f026a184433e853124ae07ec41b883b079900160ec80030786459406d84e7005e0a5c1e1808322ca4b6c0ec800301b606841dc83c525820f1c96383c9259e001433e84e7005e004c03f8218800b19f43088011000a12e40f5832910760fa49b88448852f00dc10cd59b20d5004e0e9821907d60f9c00987f511a220ec14b421983a6112410c88ad11520fbc42288cd052f0a5c2634219802622b422441d98106000c1e183c525820f1c96383c9259e459406d81a12d12076440241fb87860f1496083e907da188c30f8a2923764b642b689c483b3139c30085f107720f0c1e4870b0846113c4ef83ed096a0ca20d0c4e707860684866880503ea0c143ca929283430f0c53d813525260bfc92b40db878645940d080db05ea0bf44a740db8786459406d861125b5036e1e483c3259e068406d86e322ca074c1e392c7078a4b0404183b903f65a240f5883b118e1b7426183ed07de076441b41fb87864b741e492cf03421b8c169916503a60f1c96383c52582020c20585f1077217e409a925703f60d5496c861f044e0794190883a83f745948dd82190dc207ea0d0c3c32442068496e43cd844607920ecc43f0fe906861e18003034243348b296890106180401785f1078a0f1c1e482ed05de30cc48581d91b020f34181834d24ad0f361e483c712160f0c96792c7078a4b041dc89e113be12ec1f692db0653074c308867d2ace07aa0ecc3c322ca074c1e492cf078e4b1c1e292c10006020c1dc879525264b6c18286110cfa27844ef81eb09760fb4ab341a18a1a2862001c0830c020f0c1e283c7079212740ec92c1258e4b3c8b28553000606842888513025e04d4298925706520bfc17a929324420d8c7fe952306a60d8452191f107ce24da194c3c5078e0f244f089df2a4615cc1f381ad0f7e11f44ed400387920f0c96783c525820074205802500ea085427384f125ba433409a934b0652488417a80030c1a4b6411791bb03f60c3c425885b11c5000e1e483c3259e102c012801d00ea139c96e84f1219a0ca491080db026a4d2c10a83cd00060f3a194c1350be255249a383290bd10f3e1e483c3259e0f1c9638553078a4b0417a86e303ca20ec9b888c7098e0f9c22143cd8816009400e84e707860f149608075042a4cfc41d884703f646ec11787910c3e0ca41e69220865317c4aa4934706521ae45739336879b074c1e483c3259e0f1c96383b90dc60c8641b867d25b507ee029862303f60c3418793472441076600e80830816009403a8215093a0f0c1e283c903b250c427784fb079a0f3c978931721d20c8499f841110764c4c423822f239e014c31181fb061a0c3c9a3923483b30074041840b004a01d410a83c903b2172c8c341d9803a020c205802500ea08541e381d90b9645ea0ecc01d0106102c0128075042a12740ec85cb8c26595a0ecc40b004a007403a8215078a45c42089193045e44442e5903512b607622e5c55303420f241e18513021a5bea0ecc3c522e2188c0298601005e00e403f933503b2222489c884705da0c340fd41a1878e0f2451c871f2a460c2c2b98a4103421ecc2ea864a893b020c20583c3078a464496b92f508224c741e192d7007e) (q (ReplayFast.packedGroup 6 0x5243be84e703b2289404f89d882930ecc4ca857d039a166c0868a21143a06143ec875f02921e0c4fc952f12690ece51083898a722862190ca5d0a72290204fc601005e027c176810d039a00ca04fc321013d0d5652e838f13c5076630085f10e5e150451d810d03b1099e039897f04c70b244d6424180e625cc16489a884330864120948b132e14ec0e889930bb2254c167899e8483289c10c89950b2e1b7c4ec838f268908662d08994822b0e3c4c6402d805a056c29e8263022a28620fac7a1086d0456016815b004a0864120872f0b3e164c08a81f484c70e344ec4241805a056c2a08a2083eb18042f881d98e0e51120adc421143500b62108a1b004a00b41c68391051a26d204fc1d9060a07d2016c02d0842009410c809f0b3e164c5128a27143a056c28689d903a200cc4f4819f866e098a06ec3c5079203720adc5930b3e0f0c1e48515022b03cc50e8141144e1d7c2be81c30fb6045413c828d136d027e0ac816d013e286206ed0c10a36430a04fc02f003a0f24273809e805b05642108025005e00741e4802d143603740b68a19013f027c2758111218503760ac83c70792056c1c080dd13f5056e0ac83c7079214e41c089ff01bb242c2d4409f87860f2427684f9252100b6210857d078e0f24016809f148a290c485859913fa29343b090b30fb20e244378a9e813f00b42738025078a0f24510853f013e086406e815b0a3640b418290770a1a406a0add033060a4204286901c81bb0f0c1e4815b0a3640cc06e906882b70f0c1e29063205a03761c887fa813f027c0b080dd078e0f240ad851b21ba143497e415b878a0f1c86a850d25c903760b0853f09ce0f0c1e280dd0a36056c2869091033e43220adc51b09ce0f0c1e292c500fe0f1401c83d311124dc422385dd22f209ec1c688ae81bb14fc27383c50792090428692f302c2056c29f81c50a420f0c1e492d500fe16e41dc803907a622249b884470886179c1f8846101ba1fd2120c16107860f248659095033f09ec1c687fa813f14fc0e284e70afa0f141e4809f00fe05b401c83d311124dc4463844716ea110c2f28683033e4a6c22d9423255e28943808a26833f139c28d84c501b2430428692a082db0f0c1e283c92522146c947402d944200b4210816d145225dc2b682b7139905b6012802d033e21d415b816d071a257a0b6c16d016a1f9c0e281410afa0f141e38241261e11fc23b896e848315440ac80f32d4a511210cc3c50792416c28d905c82db086404f853f0fce07140a085b7055e0ae44198807105223b40b684d5118a01fc01a809d101a126210cc3c50792147c290929a833f28c42b689d4816f16dc0cf883311fe239428e402d8aa205642be85ad005a288204fc3c5078e0f2494c851b254500b60a083c30792071451287010a2a03cc3f389d9071a4c3c244896a804b108405b8a190c0217c4012872f005a51143ca8706805b06044ca89d9004a0604079837b0afa0d0c3f081c3076e22044418861105a1b9410c82670a82090404f8a54804b009409a802c86533e44ab08c7914b629843e9892a84cf0f1c1e4945d043227f44858a4284830dec2be8793125616644ce8a4f0433070c0a0816a805b009419a86010be251143ca8707005a51d410c837b013e290c52a89f12a3e218c43e8f912ac2293c2d0899a8433276401294450f2a18042f88707005a51d419a837b0482098c52682192a3d098e2be964503f624ec49f8867110a547cab08a450b422662120c57d13ee59140fd89f3127e16844429561131d08662be88651236289c0fdc75f0fb61e0a04fc3c70792242c2cd83a6805b511430085f10f2a1c1c0178914804b276405b8601005e0f1c1e4821903f60bb4177890b004a292c0168721013e00cc0e885ac813f1434abc85ac804b180401782ef06c20d4c17685f1078a0ecc3ca809f0e0e0ca4012824104c60d5413390510606406a1aac3c5078e4354181925e84c7478418190a484830f0c1e2925106064322012c025078600741e283c7212245748b69121205a00f403f868504c60904427889107a62564205917500ea08bc0ea432987860f2428d832906aa0f0c1e383c90606407486590dd04ce429a1d9c601005e0bbc1b0835307860f1c1e483b30a364bf4840918f2402099c96a43b387860f141e392e520ee4b148bc91fb04cf01fc01b861304ce1a141ec960511110d568b19033224a50048c6432987860f1c1e4926b228e41548f2925500fe099c3428241081e1fdc78841fb93b2286c0fd83218a1a0f141e492390a3648aa10cc9d90c0217c40c0817b0b42166c2d294450e0e08640fd8a4d148a290c01989ef052f0cdcb2242198c0200bc01982ec83f70f141e481d903ea0c0c906851b242107d61e283c9226e146c89941d9878a0f24858851b215906861a687212af102de273802f078600741e480b71e12234a05bc4e70c0217c4b2640a183621f4204fc50d14f5020e30996b080f70c3c47188591092202a009c40d08b6027c9d28e12800b4a7420892b2800700ac00e83c90106000c00280130342028410a80b7082201ec93e914920ae3e844c1924b08f2076203dc21500560f0c00e83c5079208c409a807b169a4c4c8798fa113a20c1495940b7878a0f24978917124c602dc09a929d08f2435a0d0c013000a020c20585f1078617e41e283c90342) (ReplayFast.packedGroup 6 0x974056934e82db1fbc332874e82d71f7c2e4415b8ede0e7ca2041498ec2072c4a34147828e125c2654147896650ca09dc6af0d9d04563f6892a81bb2e0c36740b783960d0c404409f871e0d0c7c84033868a312a001c025000500be21e87f4804b108401283c3079200cc08a80dd16ca267404f851302da03cc4f18a5d073200bc38e8a4f016e20b449e81fa816f05040b581c112fd00be08a802501ba2d9405b8a59013e05b452e8033133a278c1cc83c90786144c0798601005e0f1c485857313fe0bbca3a89f305aa42cc43988611a660cd419c940f0cca26b205bc115004a03745b2809f02da29744f18033133a05242dc8601005e0f1c1e480b70fae04ec485857313fe0bbc3ac947513e61c5c677413b822a009406e8b65013e05b452e87d7016e00cc4ce89e3073205242dc871d149e05043af940b127a24d443d851d11f5027e00e8033005e045401280dd16ca28ec04f813b14b9027e08a802501ba2d9451d8033133a00bc00e871f149e161c04f413b8c96027a06ec0dd022a04ec0a38a208277052429e811502b60ee206ec115029200cc017801d14b6051c51f811101b904560a48033004a18042f883c30792171429c8541022a28fc78089a10a22144c0798d1f0e0e1c7c529838d09aa20a443f8329068201cc4d84115829214fc29c8033004a0f0c1e4813b1326265c039851302da262c079898d134604541e383c903965b441a088812c8a21844cd830912160b4c4c8947505aa263a09dc1490a7204ec1ca838d13ca05b44ee413b827600941e483c303b2144c07981c50b06067c51341c58b0607143ec96bc83b30e240a4419f82da052429c853f140e01cc4d480330c0200bc00e811113ba07640cf82ed069a1c845748973059a28f20ecc025078a0f240ec851b21d60bf48c441d9a1b20bf48b9419f804a0f141e492370a3648a20b6c0250bf504ee0e2816d0fce04ea0b6c1490a72171401283c3078e0f242888a3912161c7c2b989fb0642217c1a689dd2b1a27b209dc1490a72009409d871f0e0228e209dc1490a7e009430085f107860f1c1e4870d0a26287448595230ae605b47fe813b0eb2163ca3a8a1313ca280c4fb807305aa046c38b89b306ba0ce4902887282db03cc1e383c91216548c2b98ffd02761d64a3a8b91104e20b4437893d0f062794501953313ed0526019802507860f1c1e48999029228dc288851301e6277c0a38a45038a05b43808a4d0b1e1f641cc96bd1486242c4fe8ffd137e51d416a89ee82db00cc4cc8149146e051c52281c5079200941e1851313be03cc28886010be2292c3838f010fbe1c7c52181410b0605b41c6930e82db11fc0fa873f0431051e1e480250786144430085f103a2051c7d78706829300cc4cc80250c0217c41e383c909ce052452281d10baa051c3e987b30fda070c2b98a4d0e0a290c1ca859110565af20a4c4e700662664017801d0b1a027e088802507860f240cf4033804a0f0c1e4830b0066027caba816d148628dc522857f0292067e99690cf09da4b420a4c09f00660094aba816d029201cc522830b148628dc2bf819f13de26ac4ef8339026a00941e183c924fe13ac92c419f80e626ac1a6872115d20b2c524416d804a55d4019830b02da286401283c3079214e429d8a4f13c6282c2598073135a067c1a68341269649fa0cfc9ad004a0f244f98339033e04d493f419f87860f2409a934a82db0094aba830b07860f240b68539265a293c25990cb09ee4b420b6c0331431027e04f8a1a82b728ec4b98c2f05b903760ad80250c0217c41e183c90a7a234c52d94390e09027e019815b004a0c2c30085f107921c2c50c853d14b6294ca1c8ab314c100ce01283c3079210ea012c421013e07dc7808a1b004a0f140ec8a0b06d628ec4f183b5030605fc01985a50b3627cc52e8355149e067c0b680dd081e0bf48a941d98482027c21081f71e02286c29c853f140e0764131847f0e7e53f20ecc9d703b20d0446189a484c715f43f381cb0b9a23e444289d716c65644ac485a51425090621081f71436090429f8a0f059e259a120c09f144107d61e183c503e907de0fb8a23059e01cc165895483ef0f0c1e2807303ee10dc331826683ef027c0158025003a02ac12085a5079a15f4039859b012e11fc24f826700660a5c13181c70b9a4d6447c80bb03ee221451989eb066e564214bc97f1312257c4bd829712c5099e04f84211436099c164897f0a8226121e6c7e70fb62972133c09f0842286c4d6854113610906120809f0842286c29c826687730ee4508853d140d0ee62a1881a813f009430085f107860f241da817f0b42522c04f8a18876b5bec012403382fe05e401943b3a4ba13ac940421992ee122451441d993ae0cdc4f3415b8a72150451f4149946e0dac50440b9883e4b0a05bc6a30d4a28b42b689d2804b00940ad8a210a7e2814039896b0592269a012c025185e288c167896a804b056c0128a050a7602dc2cf8a18816f0b4c50285430afa05242d08593132a289450e8a2728ea27a44b5811b0ebe05040e081d9142a15b423a89cb14461a9405c87d7016d07660e080bb10ee24f41ca81fa8293281429d8a18813f1c3446940258842009450d402da55e13ac94b4025805a108401282190766027c4ca85a5144d027e0168025084208640a48115004a00b421082190766)))) (q (q (ReplayFast.packedGroup 6 0x6dc0d48139046237ec0f08bf48aaf16f42df84f1890e37146dc8589170d121e2da8b8d0b022e1213cc55b0afa06c40d480b7030e159c2de85bf0b8609e42b6855684f302dc6fb85bd18be057613c8e64816f16f40ae8e651c6602dc1398c5e816f05743e087b90afa13c43cb85bf0b864f8c72880b71b76154c2ca8e54816f1f043dc857d0f2e38cc73285c10b7e170c1398c5b18ae317461a84870afe02dc62c870118c513c60ae8e650b7a16fc2e1940d1b2613c43498da1090e12ac729415d8afa16f40ae965f0b32167c6c98d1b1e4a0bf4750459f8afa05742cc965f0b4215542df857d02ba166427896470b7a50342e1853f0b8e167c6ba807305ad16d62c1858f1b7d16862de85bf0997132c69045998f821ee43cb85958d2e375a2aaca351e3105762df85c327c615f43e087b90b7a17042d9815d0b2a16647df85a10f2e1e74380837b1d1a16d46d88c5f1b3636e46e08dc31a3609a42aa87dd0d461c4c17e8ee512023c34438836127a6356a2dac5990b7e170c9f185b50b8e3ed22dac5bf0b864f8c2de96928b4316fc2e193e30b7a364ca0684f10d26368424396928b3305742ca85bd0b7e170c2a98dbb1b72366462e84870b3236fc2cfc69309563f4a2ccc5bd0b7e36e42e08daf0afa1f043dc87970e02346405b8dbc8b2b15f43e087b91fbe16543cb87011d2216641398c348b3316f4181827318be17042e18c5b18ae318463181cb090e2022059c5bd0b7e0e8c2cb82fd1e2a0d8477382690166317a2cbc5bd0b7e59ba2cac5bd0b7e170c6c9940d09e21a4c6d0848709563f1a278cc5d0b0231920aec5bf09e216447ef8fe50b7e1644748859509f605747ba459584e63162278c5bf0b864f8c7d884f1153916462a984f11b4916362df8e511caa3b5c72545759cd615ce79582fd1d4d15b62438b890b0636ea290c5bf0a42149e2b6858d0a4d15b65c2857f1701159e2de85bf0b8636646cd858316fd155e3d48e528a470054b1c45218b7a2e1c2de8fd11b4d147e22f845c8a3b1f143794513869a1c840ea87550c56526a288c38327a9136e04781372d15135630a874b1b01132e9938d1a8987130c4b444c58fd61b3a261c2b7003512ee30a870c8973343468785391a1501960328eba896f11240c3425781261a3c12b44b588aa1a2c3ce449d83da50ac315804e81930324018449786f206f414e94728383166c0e04493814e0294095447984e60c7a006c001001a03fa0d1c5930baa068caa2418d8742063223bc34319a25642001c0030f0111d600186f888cb000ca924433800610ca189c003062511860018a628897000c22543fb80060fea1f0c00307c1113e001872282a7000c0a9423b800608ea226c0031575112600194e8888f000c5334443800629b221fc0030e35042e001810a887b000c538443b80062d5221bc0032731108e00194c8821f000c087442180064fe21f8c00328a10fbe001894887db000c9f843eb80061da21f4c00326ad0f6600193548257000c0954031800600c21e7c0030c090c26440887d10ce21bc18443c7878e4d321e6c6f10ace13921e4c003270e1a3422543c784e209cc84543c589f21fea1e1c03907a502860d780a083f70e540fd40138c1e004a1dcc39f29a90ed61bd878a8733170464a4237807e08da1c4ceb516bd009629f802486ff00fc45043598de225021abc5bd0df5053e0a784da85b7109416d435580060a3c00d94668133026455f4339868657ca194c7d52d590c6633296d48617006c157830b00360adc4ab43178fe656fa156c7f3279907060a581cd2a75006e0e089c9055a006c1bf84aa8383272418c81c106720d5c244837f1301070618c89c90652077c0ed81dd2b0e4eec15287c50d421efc4c080b5035a06cc97783790fc6070416289568383072c4b289610b6a0d5418b8389130e25740e0833716c616042c583588713072c1d0895d12a20cdc16a813f16c621a42c6858312ea0d664b8954512f10c5e0ef81db03ba485c8f4831723650d560ee837b05090ca618c835513920d64167835303ba0d5c1bf89af07120dec1428328871302ec0e482ad03b60774ac382a50f8a1a843df81ad03664bbc4fa8389066a0cfcad28a5f00e6523456e8a0d0be6291a1c4c7e71f222d8c441857d116e119423183e5087214d42bc8a4714a21c5c08d855686b3272416781df03b60774ac393bb054a1efca308a0086af0ab40ed81dd277628ba18cc01b13920dfc52b82cf12f90c5e1ab8359062e0c649e7437f83b607749dd43559392076c0ee93bb06a90dae58d83a286ab0b2c16489808673006c4e482ad06aa0ce44be4355803627241568493091628aa17bd135228a0bdc8494339890e25b2194c9bd06fe2802156c0cb0d760ab20a3c717028d006e4e481dd2b0e006c955832880371edca4181dd00360ca6812959f0145006e0ee8fa500350c8688e915883f716240fd430b83ba0a12184c9cf06390bbe17784eb09da42da177d27d217613e492a42dd8d76563a166ca8d150e150454442978c5608bca17426781164eca131d4551bb509066c88b7d0b12362a10cc6210c1a086c32641f7807a20041eb41f5a892234c40141d9871e2e320e2c0030ee61ddc5aa41c192c225744c389652b1a25d20cfcabd15a100ae2bd85750eda16c2012c6a920f100763f795d480070094015801d0006) (ReplayFast.packedGroup 6 0x154e78382fd1c95115e76d8030856b0ad422b45218b82170c163451f9c9a0bf478544ef9c2a17042e1960d1ed9137e10f864c88bf3f7c7d3845d8a364f1a225ce711d423a247428dfb1d223a54490851b11710e7e2df85c10aea58a47f2435f9ee2599c77042b98cfa19fc74696671ce9020e7b094b901050a56412891884db586c7ce418b843e059a0c3c5bd0b82098c603416d800e38620b4c03b0ec905762a18dd8828338741388e948167072c2a0871308ed02c678a851b1e15026e2be87c10f72026c3ce809b016215f40d481b10b7e121ca9d8588813702c404d85bf016605041ce83a10b12591c2d081cb02ba36fc6ac958d1a8a06dc0d4810d069a04e20aec09b02820e842c481b70352057419a94e482bb02c42c0809b02820e841bd96470b42072c3f3839d1ac21d9c0ae8d4d01660edc43e886f27a60b4ca3a415d8e2e0cdc16a8a75076d0506059857d0f821ee429081410aad02ce1bd85bd0b7e02cc47980b10396165c28f85670f961ee42df85410e260d0cb1595db0c7211fc366856c81670dec058809b0b7e170c1d096470b4216d40e585410e260d0c23b95db1b42122458b40b18b7a346c0598d5b016205a40ae816d1b8505a62de81e08163061c2de8d1b0166356c1be80b10b7e36e42be81a90362170c0c58f5527c605a20b6c1870b7a16fc6dc80b31ab602c468d85c30b8236c404d857d03620e842c48dc52b1a351c14a816d0aa609b49f1948e82db16f43e581bb26ea33143e38ee705720ac41488dc117ea0d2c332804f02d909b62be809b030e0e842c4829504da3f1214ac1b10506523a136c5bd143e1f3c3e587c103761ee49ba8ee50d223314148844b093a3afa0c3c5bd0166356c68d857d0f821ee42908557170e070c0ae81411b8505761be85c10b7a36c438983430fc259c40ae887c82d3154c7a940b38b7a02cc05bccc5056e2c42059c09b0f8206c40ca82432842155a058c5bd2cbe02cc6ad8d1b0b8236c4058837d016e370c38987e102ba21f40f083b682bb16f42df8db902861d9c2e18d9b037616cc43788fb06be1a8c35482351b8251f466240b7acbe02c42de80b31ab6346c2be87c10f7217042df80b71b8a05743cd88eb155905762de809b1a36597c0598d5b016202dc6e2857d0f821ee41d0852102831c043cb40b78b7a16fc6dc85c11b620a54a3a8d468167026c3e081b106ea0e7c1ce8556816306dc2de87c7066a0cbc6a383371a35026e2de80b71a3616fc2e080b12c5216f405b8db918be170c04d93e31bbe09cc22f40b18f721f042be80b10f2e162422e8556816317042be81a9036202c40598fa91bae1a5c0c340b38b7a16fc05b8db918be050404dc0b302ba599c04d8ea104da39d20aecddf04fe117a0a0c0b10b7a16fc05b8db918be170c9f18ddf08be09f40a085531eaa3c540be82fd1ca905067a98f0d02fa0bf472840b39c5237ec70c82690aa63802058c5bd016e14842ab87011b86317c2df85c3016202ccb3393e3204902c605b85bd170e148462f85071bae02c40ae81411bf505760b1815c828358dc6fb40b38b7a16fc05b8db908be16f42df80b71b72377c62f827f170e05043e087b90afa155c3ce83430fc205a417e80b30aa63c3222fce8d0aa63a4222ec10d0ae907860e38b10817f2c5c2c08b0e816f15f43e087b90b7e16dc13c858308be078405b80bf1d1a1e5cb1a935d1d22164471940b78b7e16dc0d8857d08ba09e42c1845f03c206a405b858d030e137c2cf8e851d2237ecb3384ef1cea31641368ea083c316e42bf8c5d03c22fca2dccc5903c22fba2c6c57d0f821ee42df85c327c62b842e085bf0b8a15d42dc96290b1917162df96350b3e163417e85c52b521bac78a85911e1917160db81a90e9604e22dcc5c10b7e15d4b1485b91fc902deb2980b68b7316447e2445f88ba117c2dc80b68b6f117422f80b70b6e16e603987cb0f7216f42e18389094e529479c45b788ba15f40d8948f0b6e0104b1c80748b6f15f40d8948f021a16fc05b87cb0f72170434b8ab51dee10c436a45b5aac6372a2cccbfb0b022fca2cac01f00e9117e19a80b70f8e16fc22f85830b3215fc1a18337068236ac6a0859517dd166619a87c70b7e0d0c19b83411b7a35145f9859582da075433281ed009d160e68c857f1a29117e19a81b70352539222ec45f016e15f42b385210aae11742c18b8b0b2a0d0c2cb459588be02dc5a985950716165a2cac1cb08ba15f42b385210aae160c5c587130a821f2c3dc962b0b2a576a2c1c7c10f8e1c04475957b003a0dec19a85b716f1117e05b87c70b7e05642da858308be159c2908c5d072216646de87012af6007419a8d6d0b6f14fc82045998b7e15043898d190b7e31743e587b906860ce48fe85958c722b8a05bc5bf016e16542c185988b1316f42df82791b7237142c28da6816f02dc2c4459f8b7e3a447428ed71d1902de05b810d0b2a2a742df857f0b3336ec1628c5c8b2b16f46e085bd16f509e613c858b0afe36fa13ccdad0b02369205bc57d035206c405b818704f216265a982c5171109e62be81b1035202dc0c385890a3e16fc2ab82790a42160c0b185950e0236f42a08e1c8b2b15f40d881a9016e061c2ab87c10f721e5a2c4c2790afa06c40d480b7030e16f45c381631b8238a42c486c302cd16262be81b10352061c2cb85bd18be)) (q (ReplayFast.packedGroup 6 0x1bf428a84310daa067a0c5c0511ff1050615c81b10f9e06ec40e400f80a215cc15c81b10f9e06ec10a818b001e016c2ed4051857206c404d83bd0ab21e5418880510282153c13684d502ce013c2d58e911d2a3a14279803d0c160f5c444888b112a1fe422e8e892cfa17ac1cb426d85f6014473c414180a20ae404d83bd0f2a0bec0a085090c321c343758e788283014415c809b077a1e540d882fb028208640b384d51cf10866205841d09dd05060288e94816309fc18f405180a2013c0b3821b0812026c1de85590162050410c8e0f1eea3dec13685eb2cfa3e247b6892317261172136c0b105f6086478384091c1e0ae404d83bd00a2059c0a0804f043618342d587951b021cbc3ae42198572026c1de805102ce02c40a0804f043618342d587952cca156417d826b0a121864b36872f0e1a193437589051e2a3c6428f889508b9050604d83bd081613bc2848ec8816301440b383cb0162102c70a841d04d902c6028804f02ce086c204831101360ef42ac80b11fb213cc0a0836481630f2c028804f02ce086c3068409062200ec15c809b077a1e542ac8c0907ae0d9444488931116225442287f904321cbc0588d810bd659f422f827f1c32117470840b180a2013c0b3821b08120bec70289231e490146188803b0572026c1de87952cca06c42ac82fb0b861d2c30a8b1d09aa09ac38384e71e2a3c642a980510db2184c118948d15ca02c420596308813153415c43118572026c1de87952cca06c417d855b09aa38fa15cc1b106220ae420483052d1d10262088311009e059c15c821b06c23d542748f591ec613b42a78f4d083a09cc1b242b985723a821cbcd810e5e137a15cc4111d2a0c4402783611d22059c04d83bd08121424742841d0c16148401e84ed07ae222444a845d1d12170c2e0960d08563a3c446884d1d020ae43608695072e1a62204c4111d2a0bec73c83110a420d8402781670a9e3a1420e8ea10c123a4474a84ed0b5617042e18e85081200f41eb967d2c1a222c2f5842b0ff25524747872f0d82191a188c3110a263a52188c3110822026c1de85570aaa142427385c3291a0d84204803b060a3d547a88f4d081e1174309886a88133a447448ea11d0a103c22e860f007a21aa188c1b10aae157420483111ce1155e208809b077a1554284850d09ce170ca4681b106c20bec7198e591c9a395471f8e4b081e00fc30983d71112225422e84091c6d1556208861503621d2c17d95490aba04d471f45138822026c1de85130a1a3d641828e588a2718540d8874b05f6552478c449d81360ef42848f7a88233a9c7b3830507870f0c7354409845a18aca8643c3826a06c21cfc22d1eed0d8604d83bd09621564b39839e84d3597c79541b185023d2414082fb1dfe026c1de81b70b821f1c2e186eb0362059c02781ed06624d1c17582ed004215fc73e879506c2086c76e83c30bd618642048f311e8a3ccc1348411063d0f0e3dc87c72bb906c60db81a90272185414082fb1dfe1bac0ef809b077a1f3c3e081b70f7206c43e39665268e3ff4286833106ee5524386849d08ea093c117851285f70a041e182fb05f239f409a8e328a43026c1de85bd0b7e156c003850d2d4237ea1e1c2d30a421574290969d0a420bf407982d301360ef41e181670aea156402785551d2213b42ab8e8901360ef42ac8e9109da1e542d585c10b865a1cb3e960d1d0a17ac2fb840b007a182c1eb870711161cbc3fc864d042a00a22abc4170aad153e04d8e9d07790f0e17e80f305a6026c1de85c30aea15643ca8b1d0e9618542aa8e9109ce14243838e850a9a37ec118948d15ca3a242058763119a223c1e1454d81360ef43ca85bd0b7e060c2d6452185a60a0404d83bd09d21484721855b0aea38cc2ac8795163a1d2c30a8e591caa139c28487071c9600fc30982d30b8608c4a468ae50a3e102c2a687628a43026c1de966505024022274ce47050204d479641878b7a17040c3826307c70f8c60c428186820a02179ce910a362e3a140c2811d4e0a042c182f301c6026c1de96730a420bfc7f28dd51ece06047fc851b09d2139c2858f8f0c2600fc20783d7111e237c1a1854e85e7159c7954281866a06dc0d4969b0a42013c19a87c7036e0bcc198862b065a185419786eb079e026c1de85590f8217040d885891d2a3a447198b8f0a1a59940718ffd0a363a04acd83771d4237ec1258281045e2ea22c4c5c10b860cd43e381b705e60cc4a34832f0dd6026c1de81a905fe16342c885890a1a04e22c8c09b077a15642e087951eb23d447aa851b17e1163619a87c7036e0bcc1988521045e013a179c335036e06a417981388a43148419a81b7035204e22c4c7b90f8e1c2425d87548b073a9c1818e6a8a430cd43e381b703da0cc41798ff9066a1f1c0db81ed06620bcc2b385831d4e026c1de82ff1e563d9c071953103020d8477d825f09d2026c1de84e70a163e3c1b2840b081e14847d64583866a1f1c0db81ed06620bcc2b3809b077a59cc0798167000e1ce47178fe51e5605fc071932f05da139cb2485f71f1e59f420e90071f5a205ca0942f3866a026c1de93472cca57ec73c82f31d01160679881b70f8e0cbc78382972d02238a2bfc57f0b02390c17f8e468b030c0c1828f2c8aff39f471983011d0115b6748939b1c65159e17a8ea68aaf146c22e889b1d65) (q (ReplayFast.packedGroup 6 0x3c340c5c0e308ad061e004802f007e55944449371112a003c3fd825d01360ef4790808302fe010403e845b2d2220bc0c386d71d51061e0178009001e1fec12e8f2101061f2c0dd81b726ea026c1de817f28ed020e0178613001a01f400785c30ab63944a4680831c99002601780090c1e3a82004cf21001a01f423f802f01360ef40c381670ab616acb3b96731d1a0f4444488950316002422d83f305e63a520c5c02f00fa11fc0c381672cee00341e8888b0ff216ac2ad8e95044204d473e418780fa00bc2e1948d030e103474441878b8652347908041001a01f4017800f0f96061c14b81b7061a3a247468e3303620f4422d888910ae4dc4471882f1cf239d407180890899061e2e1948d1ce23a24790807d005e3a341e893bd2d2103f66fd80fd1c51020e0418d2f1ec2103422d888b117a0a0207ec02f01360ef40068df7001e34bc13e8e0b2cca38ba006c00f005e00f400680d909e605b415983d2801b170c006948d02da00bc01e807d0796003c04d83bd0316183c9fa888926e2074c07e85591f2e3ec422d867d088a00440c38c09288d03f60e9802f007a05b40c593f511123f147f280fd04d1074e017803d02da01f40c593f51126205421c8f2103a60aa46108e2e83a73c84b33802f007a05b403e818b27ea224c40a809b077a15647738c211c31062e04d83bd03a6405207ec0d700fa170c006948d1f5a116c0b6800f112a215c9b8969101fa3b640c582de83a715647ef40fd8bca178c07e418b861a0a5a07ec44500160fd2006c0fd005e00f403e847f02ce59fc446884d001a599c79081d3043600bc305807d1cea37ec0c58ea083a70034790843900fa11fc017803d02ce59fc446884d0c16013c80a8e2f0552062e36093a2801b00340c5804f1f89062e0b3821f01f9003603e847f005e00f40b3967f1126209444488950b5603f40b6800f043e00241ed845b001a0fd207ec0fd02da00bc01e83d3110e13cc0c3c09b077a3fe42ac8fd881fb224c41280fd005e00f4079800f01360ef475385591d2213cc2b6416d805e01f42e085c302d903f603e802f0b82170c07e816d8816103420c960d1f3903f600788b3005d01f603e816d081603f20b6c07d005e003c0b68fcb086a059c30581871fb21e1c04d83bd1cb2001c70e8e9502fe062a0c3c07d01360ef42ac8ff882db01f407ed3911f9501f607e81d3030e01f428d8fc701360ae41de40fd8f961ee407e86cf2d0903f604d83bd01fa59cc2ad802f02ce182c0c3840f057d03f60b6802f02ce182c0c3807d0a36103c1e5800f01360ef4748803f031605640bf855b181203f20c5c02f001e026c1de85bd0b7e16a405784e704ba1fea0b6c18700fa146c04d83bd02da156c00396731c3105b60178187081e01f428d816d0432059c0c58ea7005e061c9db820a8433059c04d83bd0ab2013c1608e908317026c1de8e190ab238ba0c3c02f0432059c20e8009030e062c1608e88830f08640b38009005e1074b0d842b030e3a3c160c02f001e086c56f42198b8652347ca81d38b8610d42de84a6831700bc1e5809b077a062c27582c0836f016c117949883530e545b1416d805e0f2c04d83bd031613ac604855902d9061e01783cb01360ef40c584eb0ab23f1a03ec00f0b82345a017c07d005e593c7ea807d1dee00bc0b381870d8240520c3c18700fa3bdc3dc802f0f96593c366966d0b863eb42288fc52c12374c28d8fe4830f00bc7fc4169a77e4ea207fcd0f0a82343203ec02f1f1d014629f8ddc805f026c1de81b70b7a06a42df854f00fa383c01781390a1a5a82017c09b077a15642a78f75001e04d47428f7b1c960364604803b2d4e4e2c42081870a9e3dec09a8e4b18123a14007809b077a15647ba80d92d4e207c463803b03a601f47078f211ee20f042e085c3291a18543a58f6d0a361d8c2608f072a92348c028802e80fb026c1de85590a9e3dd40b4850d1c96036401a84e700fa0f0400781b7035204e407f881f27163a14463884103a61fd4028818782ce013c10d891c80a3013424e84e701360ef42ac854f1eea170ca468f6d0ec6014c028416981360ef42ac854f1eea003c0db85bd0b821f1c2e18f7b02d2392c003948d0c2a3db428d81872a9204d42c0832f1e0e3cc442e8297113a233c75c876308ba0c3c2a28d52830f153c7bd809b077a15647ba85c3291a3db428d800f0b7a17043a58d2d030e349c2a284b8830f1f1c57484351ba63dca0b4c00f0a9e3dec60485c101360ef42ac8f750b8605a4a468f6d0a36349a0b4c54f1ef616f42e08167009e08640b4875b00e6061c10d8e8482d3153c7bd8167043216ac027800f0e5e05a4742407d80fe01f41af42c18ab23e5a15fc00f01360ef43c38fc7057315647ea428185820afc24c426d907a1fe4ae941b181360ef474896731c65062e04d83bd18123e3c73584eb2ce63f920a0c5f70e150146783839f1d71003e00780510785003e1b080510b8603cc7f2818b001e523477b85150282146c7d6414180a20d847f284ed0b7a17042e18dcd1bb206c46bc84352caa05020d8c5c10b7a37642e18dcd05720dec140809b09022d8a0a0c0511fa9003e00787cb0f72050423f86d500e616f42e19338828301442de85c300e6594c2568fd4801f01442b987b90f8e1d340a081bb0f960aac007818b01e60d842de85c1030e) (ReplayFast.packedGroup 6 0xa5a12cd53d26fd02a613482c3015208bcaa040a9815209641348669055e13542548a648153097412f8269058609641a7822f2ae601040544259858a097412c81d105420b0c261826904be153c11682ab0366030c0638e410846043c1d587ed0baa2c741e3454f858a0abc12e825903a20b0c134934f078e1854039864f0542130c555866b0a9218ac54e82ab01861082162c25903a2097415082c3098609a412f8edb129a390403683d884b3097415082c3055e09a412c822d055606940d980c3018e153c32782c5055e130c134825d269e39042a3810f1539153e161825d054209a412c822d0556030c0d981a504be2534720425985860abc1348259045e01ccaa084d484b30abc162825d0c9e0a8416184c304d2025c117804100e60aacaa082a715561dd405a84ad267252ec12c951b10310b0e9a482af84d208c412e82af045e4dfc06194f720b206cc0d2866500da39041aa80e3289e0b0ca8d454d8d220f3a043c0870b5914dea2995708a53184c2af91a08a43137c87c451f837a074c28a42e7875a00bc03e82e689c31f240da853489731dcc1bc42dfa2ca10348b842538972094a054c94d015109a613482ae84c7074ca12406580ca101a006c26300190af63c684e084d309a428f947d01860974a7b902484eb136c017421180be084200ac01f002909a628f82df28da1fcc3f787b504d200a413a41cf84ba073a13ad4e704ea4d3a0e7c2bd039d147e13494d28a271fa40d845098d620a3c00d83b10fde10fc01741139696044c5eb44ffa28a450422d914289df1fac1d24269984e21e46138269277607f4100947d00be06cc147801b04be0974b4a800307550b9e3b983ce84d3309c43c8268802b0054173426984ba097c1d283ab00da09a4aa0807311ce309a1cbc397232d13a63f984a30da913863c9802e89bf13e427b92de89b71ca439283ce86cf0a3c00d83b1049a0d9c13844d5895a4ce429444c18d1600ba162c2c5261509a6147801b053a093413444b986ce003a24ed541094d1266223879c892f02340664481a49e4af439c92b688bf1eec3e686ce88bb117494a8417251d1176207841d253d0966155846503660234a4f8258864b18cc19242af85860aba190c02b0b5109c61ec800e84bf09c416f825e85cf008422642cd835a06940c4427585860af4166426182f205cc007425f84be0984190427380ba2d143a1427184be09d2137c8990931097e137827304be47ac13882df20c1073e0e78a8284ef0b9c1e7426987b209a2130c26104ee44b222bc1370262082a228c07315210abe1578ab08553023415440ad841602b2225c0e30061094630c850304a102a626180a9088b0f6441041e380d20734224818880ab01540f14411a9ce0d7a204c7b50f8a1b4a1fcc67d1a210fd646c881e87db33cc671854315850f8e181918487b71f0c2bc43c984e20f221e9c2b715f90f260688037101e0f0e01b8e2681ff03fc68f43c1867e34f20eac94b03aa189c33843bd950212245ef41c5875a071401740ff81fe152c2a18d2c873f00bc3cb8aec872f43dc17e923c86db0db418182f5215d0db685c82fd241d0d8617e830324250d7e6378c55189e15046284347a3a6085c8c842fb82ce00c20a8c151029a00c20b7d075090a123c5fe40fd808e04bc099820b05f602ac0b780fc862323749644125824a03c2186c3b1039a4da4036844883e707cc8ad42fb8986082c02384230155046e2dd85430236232ca5642f383a2048c09c42df808209749f942c1a89e197c27042bf866e3e4215cc0cb23810ace047800e82ab05541bb837501c25b744854007800e125a032c00700c90aa600384da8503001c1e4427d800e13fa13dc00707f109a600386b48007001c0014253800e094a113c00706d9088600385368433001c6ca410b800e042a105c0072a7d074e0038b32837b001c58f41bb800e51fa0d8c00716b9062e0039394830f001c3ab416d800e1bba0b3c0072ab903f600393d681bf001c49c409b800e0fb2041c007270d01f600393d0809f001c06f402f800e1f42007c007037900361f18c06801317dc37683332d86526a003c5c301360ef401783cb00fa003400480970072001ca46800f010638cc7449673081a004c02793f51d1a112c4449667036e4db434e8e7481073a84007c5c3001a0024003948d005e01f401c800f0c26020c726840d07aa224c4228271068d020e0178009001e020c1388d2e8107026c1de9673005e184c0048039001e05b41ea8893108a0d1c9d6827b010659947ac84eb1ea9020e04d83bd2ce6173c0174009801a00bc00480831bee58fc70e4083801a01f4017800f0b863c84041948d01fa3944726840d08b6059c4598f111126222c42288bd05020d1a0b3c00d1c6503f604d83bd0b7e16f427396a08107139c006809b077a16f42df96a10ab5013e006802f036213ac74a400980fa11fc017800f01fa3c840048083030e059cb3b82c115be013c1139008830f01f401785c3291a061c20684191f39061e2e1948d01360ef47908009010659cc017803f0082003c3e58adf2aca222442b81871f2e085c75e81db00b60a5c0db830d11c6062c7854187801200bc01f95651112215c44a809b077a3c840419673030e3ec40dd8ebf08ba3ed20ddc09b077a59cc7908fb10082003c3e581db00b60a5c0db830d11c6))))) (q (q (q (ReplayFast.packedGroup 6 0x49c26b431389860c4a0efc1df0895001e1d680068acf1a242b3443f8fde10fa0aac77902a912d604584b48ab30d0c2ac4301826201bc056423b80d608ea17fcd21070633fa125c24b05fe456c180909a8497493c12591508bff16942ff42ff86060bfc8634697824250fa0cdd2b70336465a34acb17059e3722349c7a721f11a4602d81028d1b009c07884d108a9189e0ff84368ad30e5c2b486fc88bb189c1a8400588ba0014949468b95ee0b3c6b842fb9d2e058c71842a989860aa424b82fa85bb550416e46878762067a342c0c508f5193e0a9857a86ab09141aa42dd8c9e0b72341d369041611249e1468184ea0d4233ac42b095d0dce1b995d68c3b33d4b724373a8d60dca1f7c3ef29520d521b9c61d168a17ac1b9444f889e539a0a6c30b2bea024c0a6467382be0d94650465f966233cc2a38ac6897f2fac25f8be486ab0d54152464f81c24f22319c63305920b2c581464da8d62d6c096416582ca34aa325cd1d0c6f0b3c564463395020b3c5f3462789b617da30ed46b168a0fbc53b82a4830b06b40d281848c0b0d549ba4601875a03d2064c5012811031606280c880bf017c23d45ff821a06322fdceb1267a35c22fcc7b70c6d17de53483508beb152429d8dec89d713ac7f045f38c42180a060c76d018117062e0838f06fa35920aec15d0eb50be695c919b05f248fa2f8d2b7247a0be48cb40e781ce0bb20aec05102b917a60bc817304f517362e68698827704ec36841eb8cfa07aa2bdc3e10af5179e1d88a908bbf0cfc1a183371a9d04ee09d84a68bbb123c5fa45db868653ec67d433f9a3e0cfc67e45d987d61e62260c3371aa90f3626d894a85670f34260408d811a0aca260cd1f067e33e2201cc350686318a129d2e704a5100620084030bea20d20a3cb1716162bac56d8b0d028e2c3a04ac4c10129126626184988ba302a461545cf95ee0adc65645a9812616a21dec0392b7905be0b783bc8b9b228c1ea45c986aa003a2e2c4d11d8d170e10580aa83d71844b0b81ea89bb074c26e43c78d621682140c281078d12e625c828306e9155e5e08bd716962fec88d8bf48a7f1ac4232452f8aae2fc40e489308327064c2ea44bb8a1a14bc04143bd877a2f9204dc1dd01350a061408c0b0a76300a140c53f0a8a3002032c62900c9026e140809a8663136c198409b8e921d1c04d81bd097514be37387890975018e9c993530a5e14c4319806282c3408c0b0908c8b83340c1c18d348b7f0df41c78d608a4342a489782fd23bd139629084de876b2cfc1c18af083b307645b583951a4107ce1da81f283b30e340ec41778a2e139428a417182ee05c400745bdad5e4dfc54845bb8fe21fb438445699bfa089410f911887c7085c8e14315862a0e5a075d1e3074d039e07580e707c60baa272c56909c916e60548223063d130634384c0891716e424544d789ae2a522dcd3df162612246ce41998c1a3922071c0e30331021e04385148b6f5b6c2db925b081e49922dbc417083a49422d5c03f0b5516d63818225042e46da13ac3af04e916a603885a88b6750940fa459f848e167a243c039090d16ae01b803b2031122e5888d9b091637022d4cb5b192e57d22d0c207086d167e10483ce8b2f145c28a859309c916560548b968b23075c9b095c289ab319462f8c3516a6446c62141c58fde071211dc30b0475042e0e6810a87170e2c26a425f845e097a004c6f500111196ac38464870f02a41c343138bda0c4a2aac0a92b650fbe26183ee85a302a4168421d843a15522c6c42728bd08de05482368b1310b4641414f8ee2053a296c1cd15891236246852c8b0f09fc33a40a38152028a2abd48917e9092e18290be829b00c40a6824a8a4313d429044dfa5ba137c869454d89861532047c08d011e062a157c2af24f50fa600b8594865f1bac2ab432d865e0cb41f445378a6e19c21a0c58706860d045fc458786822f022c1c28723c6096a2c0c5b10b5a15a428a44138faa1aca1e6c3372ce90ddeaed8bf484970c2c125837685bf0f3416f917f05ea48ba16fc2df05ea489c2069220879b104c1e682f5243e103c912441385be106420982f52439087610e820c82bb05746f145558aaa08322bfc7ef0e9d15e65e0838f17f5088609194e70f9208822bacb3d072d15ce3ea873c8adb103c7a74277812e117c77580808497092c13b83748acf17f434682c5858a00ba2afc12b0a6515361f8854c8abb0c2c221874b288101462a2854b00a10c8e19185168ab7111c01745598a9631cc04f45398a7230ea2abc6e901e10c5670b840f0629155610b8e7a8aa73c0c1a8454f837a56a21a0c341068a347a29cc39516a1149e3df879c89ab0e3c1c68b5686d70dac1d5407d8bea17f4396807c87b706bc1ed439387160e4c5b741ef83de020220ac15311810c461768f5c81b7149c6dc8da70b0e2e1a05cc3110172036c960841525b102e646d8413017108861108727079d0f46305900f07a1121e01e9016841f1ac4107443f887e07121f1c3ad001d09beb48845b04dd013e1ec8031009e04e216fc2df082610648ae43cda2de4582012cbc517762ec45e3802517850f1e5f18be10a722f92191c3cd0a290b16313872c8483121c12042c39ad635d46848d73016635ba157c3e321cd0a8626d94aa839f06cc19182aa815302a40e74269808201d212fc0291e06) (ReplayFast.packedGroup 6 0xdcae68212857b04bc08542b38d764de45ad937485435504030429389424e0a124c5d30baa1fcc25442058a7658520d1c66709d1060e01c8a1729ad05762d5848682ab0a1c5908249074d04468a585cb24b103a63db8526812b1b24041c0830a9d01f601494e6803f007c00b93c480b3164c26481a30baa1ef4976402d846200b4333866500a250f43f981d10baa130c32e86550d7e04440aa83cf0cee03a402c8181025e08bc0368205065601f40af80a9012a112c27540958bbe3d0c1de8e0680fb1cb403e856701be0a1c1d440598cba130c32a83cf0cca04e40d581b3036a047402c812100da00c43968567012903a6a12942701d204e20aac6670cca014418b802d0fe607442ea86c902aa074c0da8e4100da51c20aac6670cca014418b943d005a1fcc0e885d50d9219740aa87c90f8606d4720806d0896060410286f682ab17f426181bd02da0a840aa8dab07660acc68f853b098105560aa8d690a86368a0aac53d076615241e041118cce19940288317287a00b41bd87f303a217543648c8d058e130c32e8655012e19040c182832ba204441e793dd02aa020409c81bd03a605b40d581b3024208bc03681f50c9e12e463f82ab057a1c440ae87e1058a0c542908d7b1a7632c46ab82932d65057668f83151afd055602881d10fe617540c196212c7904460c196212c7a58842fe9425012e130c040813903560484220857b0e5a037c2d7402d8cce1994028943d03a21fcc261865d0caa00b41e7815502ba044404b808905de020409c81210acd055632e84c30caa00b41e786650cce01443f9834902ba0444044856705de09da016c231005904461428154805b130c332866700a21fcc32a83170cba04442fe943d03a217543648c8d058e0854016815d012e05fc12580811a3e074c0fa82c59a16150c693415581522a6a016c5d90b5e05541f080f504ea17147b282c5005a02a41d99247227e49242078364805b00b419f41118cce199402883170fe607442ea86c9037a06d4720806d00a21c242d181112c420576054828d153501460ae875b00a217d2109c037267d017eaeb805f042503361068ef10c923eea010c019004201d202bc05701990cce5b082b714d50c9e28f859686030b245938afb0a862cb217bc3d31965098e13181f485df4ecc9da9482858b074c1ac82c4856b1e3c1ef42b18d860b42154c7b70f7e1e6213dc2ef0f5d09061cd95a881430d041bb409188fa024412080a084b342e492984f324e1095629492e28097186402542418ae211520a0c5eb028108ee45a864c841f1eeca85420987160e4429c417b86da0bda0bac4bf177d03b607680910ade0ad20b3c5ef07bd056e8f196230b0500960128bbe829b2fe42a18bf0824b1a94112821f2225038e054835e803b0904a9c8d890a8637bc36d8de4800f04d400e80e3186e001c3f5851509861b4436993a70ca6196c35581b72dba1172071c6631e25001e00383511e06007421686d080130da41584007801200740ad83510242145428b86d1081229bc3298a9101c60eac1d2817502f6166cb14800704b1038e12a962927025b7412795e880130d4409085150a2e007426186d1081229bc329865b02ce1edc0a6800900de04dc2d080e301da17dc09280072c660a1a004c01d08121b4409083af0a2a130c035806f036e04dc004842d06660d8c071938123c61a1413d414d8986007428a83510242059c3db86d10cb610246178517029a534410393810bee0a34142859f099e1a742d6414d803a1b441d78515050a10b4368865b0ca629bc035806f026e0aa40a6832682cf1b4432d83510da64e9c00483f082b7196c30d401d82b6007421a87eb070d00760ad83010a2e128c0b385ad003a14540ad84c3076a58a41078435039a0074539956d00e617dc035806f02620d44104823b0892001c1d243b580e610ac2a9420f82b611420b3c5170a2a056c251859b08a20ec42e4415b82ce10d400e851502b64e043f5956d0d9e2e0c10785f682cf10d400e85170afa145424f84a308fe139c19a840b14e655b422f86bd012e16040ac859b014a029c0b9817927c617a4358946d032a3e2c21b87d32702035426684d302ce02d403984970a9a0ed45b180d316210ed62e0856106fa0ed457a454d8d4615842e080d2892f0d442fb8209092e153430392dd03ee43da2f4c51709860f6403585e88b031af428b85810d623b6c9e145818946160403995d108be007424f8351024204dc13d46bd8a2e15f4251847f066a1af4039806f04760dec5b1815717e91af600e85150a2e128c618807306a20ff403783c6803b198c00e45c9826e04c403785811862172200ed56d003908ee0e6823a8abf009c266855e8be302a4552439383fa55020cdc5f126a2066a1c8c39107251ae60519071076200ba35bc0a92be10846a3e8211054d09560f980a904a90c0609b809701020c0235acaf315911ace38784208d471a8c68f46a78d7a2c42352d199042e47622fcc7b50bf116c615b8cc2876b0ed42a08aee810f021c2d840bf817e2c42092c5a1024a167a351cad30a822b3a1b4c2c906d10ac653e82b115511a7605380a5089200c4092c4d30249023e047810e892f0a7424b4489891215046cb46898cd21d4a21fc659087d0eee10f83ba8b8b554412544b98ee612e226bc59b0b89112e28696b8824f)) (q (ReplayFast.packedGroup 6 0x44f410b92450c220004916800b1076241411b8923244641349af82db248648ac91e801b8d86105cae9400b800248b4024913d248a184400991a9042e02a49b68847118e3df491582db2b9611a491191df007e19fc10183bb047e4134921800b00224f8c21486030aa210042f18519098e48e42b2923f247a13d42e5400180ce4134024913d248a184400991a9042e02a400d8237267e488c000935f2486270c8f381f88037019c82680490036491400991a9227a085c0548f27107620fc9b68847109a075c7be89c323be48ac921808905c21624a46802908da14b2033d2450cfa44f430880132352085c05489230b0e20ec41f86c326e2213492184351c71012689e92450c22004c8d48217015201248268923108620fc409884d00ce48b41fc83c280cf44f492280132352085c024904d1246210c448883b112a0a448ef95cb01c248ac22c8e6100ce488c4a2923c80cf019c77b92428093004c8d4829123be0a3c024922d0b520a0c12b4049a48a0124921913d010620fc42689c2810744f49228611002646a410b80a91e4e512c0f140798c2202a40b482368093004c8d4829123be0224147913d248a1844054935f244608dc41f884d29ee0a0c2d4922d27521afc15d95e68027004c9218173248a01e489e80132486089430680a90126012491580832466034472d9611209a00ec452890f216a48b44228135117607940be933a8107024c89e80132486016c112860d0862040c11592150116413406f8082811744f4054809300b610c4081822b242a01140ed8f27270a52f407e85ed216a054c01d830303d648b2033c417247901260ed80290456024c0459233084a019c31a8407168a11b49d595d7061a0dcc024922d0cfa44f40099243044a02a49d0858726762cd4826408b809248b489e8013248608940548e1f1222246421381088093019c03c81db05b648cc068904d0092022c1fd8441084e0ad40959505099a0242049d13d0026490c112860d0152488c01f837f108620fc41e8891109a1fe49d496e1245a48ac1ea80132486102c20d8643246501e689e80132486089430680a9248a1b0c03c922306fe20fc41e884d0ff24ea491696e12456024c01440798026490c92286c300b603140f6913d1e4e3ca402280750456485403c904d01fa42d41818ad52ada15fca55951a80f31b0c112860d015200dc48b82e50106161c421883f0e6e1ccc33c867b102621543d8809d0562214403c829a82a7022c1fd93d9088213441ec8090812708ac0099243248a1b0c02d80c5227a089430680a90c6a101c9d595d706e60a3c04982d110a620f448b81e52896413499d93b1216904269b88845168a5a0c22c9364818b44f40099243044a102c062922308f24912062c109018a004c9218431045648cc91e92150d121b1c39c8b408213031489e80132486089421881091515031600980b188621b42009c22f0052004c062923c8027004c77b9223031a413489e80b12489004e1178029245618ac40881b7051e3bdc911818700b6063482681db227a3c9c1119215026a04dc85a923d04be491427c894511124db410191df053a003c009802115ca05dc1804013a45610d403792332aa6054c009965d2459063605481db227a3c9c0c6822f1dee016c02081bd244623dc2058613007e48cc91e820f0446485409a8457216a491401884f90d8a03540fb95bd02b219fcaa3828323bd083e89e8f2706ca13e40f1c0fd216906360c6840b037906360c481f3031a42d20dec22f00b609a20c6c0a9227a3bdc91183c52479062679380fc830f51d414b41798c1a09b4a2541738d864912084c6c72465037e39c923c818b48ac20b840f2486029677b9222812b107c91e40839246161c41e85e12c0501961d080650f3e39140bc817f014a029c041830b07b23902032c08300e60192048c1050ffd019630a808307420c2c03287e90cae1d2c1f5879d058e3912032c065012217fc120409180ca02442d2824081230e8418580650106024405381e281230434120408385ae01961d0830b0fd6019421e879d2882020cadc828c81071fac1d0830b00ca10f43ce85a52882196c33386632a021fac1d0830b012202543404065a916037c1d0828d018a04242d2943d0d5e1fac1d0809701020194041944080cb031408485a5287a025c040817902e6029435783a106161dbc3b5856b030e003c23e849300c9061e06595fc82131abc3f584bd07420c2c3cf879d031a18541f584b50c520b3423e40c58fd612f41d0830b037a18540c480e90f3a126422183eb0c52083c14680a7096a11f40c381090189083ea4580df894e53c406f41bd87421e7c0bf828c831305fc72241878c2a050433840df9dee06dc3f583a1012215741188351012a0ebc0e68121026a510c02b800f044e1ef4a71872528821694ad4409581220e8418587cd0d6203a415486af0d561ab423a835102423914052805704c102461d0830b01221f3435880e90d5e0a340bc8173014e029402b827081231fac1d0830b012222fc367828d0cce1264223817f04ee169404a944081230e841858091058e0a32048c4c50fd60e84185825d29161e7c10794e30f3a18540de818701be110c1f5843d28a61c2c31484e70042073408683cd2cc6062441c81ad0122129c1c4914524a60db469742c782fe029c0528444858b) (q (ReplayFast.packedGroup 6 0x2114426890704264ea434c845920425784870403f800202bc86d803f016202bc86d803f008a01d410a800121fa426c30686bf0146408448b80c91079028e05180af21b600fc87f94bd019a19fc33e90a921c20b8414181c116b5033605790db007e0004022807521fe085487e909b0c1a1afc2aa891301931fe402495d2814702bc86d803f008a01d4000956d0152028c1c386f30fe6104487b40c5a152095c87040af815e000456640af805202a4057909b000243f41ff80c521a643fc36886f3010a0b6c25390e108b2270c488891926e221149b29682818b02bc84d800121fa43dc20e80a9063d02be00090fd044a426a01fd09b21a6000487e86bf007e183405482252d06536cb70409d8c3e225c3fc88bd07e6191c2a0849480cf000487e40538b2a08540578905112a000487e809d21a6109c86d861f0862439c205909b05b2019c810936708b6014a057c00121fa0274869842721b6187c21890e708161ff484d409d8152426c00090fd044a102c18f909a80a7550c8704049882e43da000d09b0152014c0248ef721a60004873802921b6554c20681b718720c7a029cef721a6184c01f800121ce523486d840d00a643841ea888d109a02a487f86c52751014e00090e71dee434ca4690db081a434c01f861321ce0f54446884d015243fc362963b01c242a2024d0ff045e3bdc86990a3046e210c448803f0002439c02490f68003000477b90d28003014c1188001086a43dc04e90db0b120bcc257409d80a6426c11790a3046e20ec44a8001081e02ba029c001086a00a486d80c90c65000621a8e670d961b240548ef721a6031486d8001045e0a5c02d80212136014c85f834d064a43dc781802f081e0c8c18f82630601014e869809d21ed000687f8ef721a61afc851800121c201e484d4001886a1b2c36490ff1dee434c06290db2146000430780532135032620790f680a70fa431180530152130c10b803f06fe180c41d828f05222254854868f04b610fc87b840f17d255fc1b240018c46014c05486bf1cce085411886550cba426c85f837f00f220ec87088471016590418790a9000205b4a1d40c5a1fe1afc01482f1213608bc8708079214502be21a84af0952116473090a3052e0684295409d8b7200a420790da812b109416d8e3921c102163f980dc80970adc665401f801a03f200ed5e7059e0992006c097003a3284006804b0f76069c2ea817f015e2c84177400d803a56dc04e80f9009600740af800d0f76069c2ea801f012a13aa00fc1a70f76012c2ea869f04ba00740af804706fe20ec9b68efd02fa007c3e681b90f920ec41b2840b083a189425495d1019a11f456380c91d5d012e07c8097003a328410682170152012c0af801f001a06d43e480c52b420254275853306ca102c20c840f01090316025801f036a1f241d880c50a66140432f40c59662338c2a08cf2812b0394330404b809605f400687c30f9a1eec3e4839e80970034025801d003e56dc17c83b11581012e00e815f0762007c025809719421eec00687c30f360252052c4f501f102560548b310c3a162c2e5404b842a007c3434047826a087200ec01f0762067c03987bb034e064c025800d008e0f7407c81b50f861f343dd81af0f92141428585330f2e15dc0868601073e00747ad404b801a1eec3e4874d0c2e19a49c2404988324fd200fc7cd0f761b3c09a87cd0f76012c36980f9001a011cad18049003e10d427082ef043a1bf2025c2150f9a1eec05486d326be025c650815f06fe20fc426800d04aa1afc80893a92c763f04afb8ef8801b003402580518f9a1eec1d880258d9e067a006c00d0e96011c025804909c2025c77b8ca102be03e41d793470f9a06e41d8821d00a2025423d80250cc6067a012c3af076205bc79b8f0f05ea009204ac3ad08fe10d4140810d0e022bb407a856d02e901463dd81a714ca175400f93b4801b03e402587bb008e025c028804909c2087400683e905de1bf2006c051043a03e43dd81a7081610d434f85e7001a097404a4051875e4d1c10681ed0f9217da025c05100961f0c3dd87c9014a199435c40a580a2029407c86150f9a1eec0a0870b00e619ac1cc802c814b069c3dd850d0baa06d43e485070a66014402580a50cca1f0c3dd87c90d71029607c807301c5027673681af02fa0daa028c20d03da04d4119404b842a025c12e80730096057c650805109ce172a042c589095e3e4a028c135041a07b41198069098601cc025815f042a097404b8ca106fe210443683af268e1f340dc87bb034e1f2405285d501a20144042847b08c20312028c0f9041a1f24a4694e700a200b404e40d1834e1eec2ea80f900d2037c1ed80d11da212b4a468d290059037e2618267020a0fea068c7cd03721f241ed847d1da20316a048588814b08e40bf82e10509027639793391e1e08f479b404b8a1e012a04ac4e70a1e19ca049c039027902460b0910481170084271408985962cea041d4ef1265018e0318b7306fa2daa031c381071a33fa02fd4932aa6017a009cb0515fa1504580400b87620a8445a81d300c500060059243000248cc04a8013227a00dc826803b031242d2009c0132352002c9218621227a086c000923300cf02a40cc87fc8017029400991a9227a002c7888893108a08da024c42d28b5002e0009233083248f2000c0132352) (ReplayFast.packedGroup 6 0x443c0b184f701b2146c1fa80fa802300d430f84170c12251427c809b07a2223400886790cf61cd4398884d11f62a7c34d401182c6004203fc24307dd01461218371035a020a023c06900da054201cd3c3051900963589514801b011c3e687bb07620094006803907620d3c03980f90b9e117c565400d807200343dd81a70f920ec40238051069e01cc07c85cf08be33cc1f6854b281257ac5984051808e014201cc00d1dee00e2023cef7001900e610681ed0f9a1eec1d882330049003601c83b1001a01cc2e7400d88de003201cc00d0c720142006c00d008e0a3404b80de801b033400683b1003a0ec41fe86bf07620eb40238081012e0a1cafa815f007202a410a866500fe024c2738709011d024e2e5866d1d3d023e1068ea3202201e47e0407f8cce08543e687bb0da61afc1d883ad008e020404b82872bea057c054820d0efa019403f87950d6a0ccc17d82370c26172c41d883f01ee4dc44268e631c72393a03fcea30152083411b93c12021011e1d885d0801b0334054800d02be1f0c1d687cd0f761f241d88047011e02942be82550f2e0e7c1d28159050e57d471580f909ea172c049807f1d150296047800d1c56057c0478047015200341d683b104aa02940c083a3050e57d475183ad03020e9c3be80a9041a08dc41f884d1f8238d480840a58f860eb43e687bb0f920ec41cf87971d2e05641d282c5050e57d47db408f808e02a4b13815f041a0eb43e683b1011e038c0528e97046e184c41d883f26da4dc4426831f08163ffc0f88eed2bea3edc1e48e391f9902960af80e30072011c054800d041a07b43e480a50b9639dc06b874b046217da06bc20d075e0ec473d830f01ae2ecc15b8a7e81af39ec054815f075a0ebc1d8846b0d7e19941df8e9f050e573cafa8e8a814b02940af40cd82be02a4066900b04723fec74d8047014a172a066c20d02be3a6c11b88431046397c07280a9075a402caf18f1f01ae0bf406683a70f2a3cec7fd40cd82be00e40ac80cd0201039606f8e2281c707bc06fc00d0101037603180a081a717f41ec825b08ca0aac0d6832e81a3140c3a240cf89be139427d931e81130b24044403f8c1200fa066c15f09f203e2064c2c915d5031609b869e816b1afc16b40b181520dbc5d140af802a01d2056c0190abd023e11c808e80b71fb402d40a38d62068a04ec3cb02b9026e30785cc812b185404d408f8976112a046c1dd0b3d01762df82fe80b71db48684055872a1f84ab0841311021eac49380550109015e2c9943680ab18e439e40538a3a0c6201bc0650fd604ea009c10d08890026539956d06ae1b4435880150762130cada84a70012023ca3540098026011436884312ada29cc26185eb0c32510400486912d2a016c12596011a3e02a40428b830902129c0658037056a03fc11d812d03ce070445d828d077d00de186855f086e0822004c01314e618642f785ed0c0e17ac02286d1086255b4261805700a600249dc805d2b8a11b42af8095006207cc59086b6801355b4a7386bf00120d4410a805503e6066c0c780a9006e456c95090c7257a105c0bc4037806e467c8bc918f082e146c17b4037860a00da02ac00906a204c402b84e700d20854539845f098602a404286b701fe0a3459082850b86096c018815908920dd406a818f00aa00dc067919680ab461c02a90e880af069409b937f0013092c119800880271b44218956d0026069409b81cd03a2129cada86af0bd617bc30c86cf0fd60eac1d394a72c021a442c680210012539c176856880270114368843108be004c0d581b30262047c08e81bb00ae023204ac0450862059c073408dac86580202bc6b128da181421b836709dd004e36884312ada29cc09c83510456004c029c3570939004e09c835100d20cd41bd80450da210c423f845f2ada29cc2618057012a1abcada86cf0bda17bc30c87d30fd6014c04680970416170c0188b2302e20e7426b855f016a11b4175809d072e15d40698012813b03fc265931e811b0a1c046803102b6096cb3d855f02a203c427e84d109e21a4c07f931e80a704e419a837b08fe130c1d58253015a014c81283110afa157c1af85f115425b0455340958da210c4253405788be130c3f98293022a4f342e183a7075605440aa8057001d019e29985310c621012029c1cd096d01263f287db1b91006e27385b2802300d41ea8893104a060c00880fa8003000487e80a90092006c869909b044a0c7a024d0f70036434c20e80668037000401b8e6721fa006c8108053012a12bc254809d21b6012402980370d150276261804500ba0ad4236812303a21a0a04ad0e721fa014c87f90f70d8200dc20f8d7080a743f484d860d0816014c213843104ba436c87390f721fe00fc8708095215219fc11294be812b187c12e80e108b208943fe8e5b120a22549b3403f8d82116c70f809d1225006e87e801b21ce00dc87f86c12bdd006e84d90fd0c1a43fc13f803f124620ec41f883d26e221343fc809521b643fc87e909b0c1a006c87b403f8862426c87e821504361a4485140378146426c00090fd007e016c851821b00ba436c30f804d0c1a1afc87f80af204200dc2c3827f0c0619fc33e828f018902be0518523007d012e0258b168147097484d800121fa00fc02d90a300ba436c02686bf21fe012410d860d094a24144878909112a)))) (q (q (ReplayFast.packedGroup 6 0x8600d800b0d4e071c1648bf512622fc200dc01d0fe6006c25193a68037323400e87f30d62002c397801b0d9e02bc021829706a200749bf81b3287d006e010801d0b2a0f1c00d80430d2d006e006801d0d621fcc01783530432002c39786cf00c22b9401181cf0a6e185430b8f03026a003400e87f30d620c9c00d8470805f008c00e85950d6200bc064402380462f5c00e86b10b2a00bea5380c7048609a4143402397ba0074358800b0e5e130c0118bf3005e0104594804d17f60e0c025404d8fe6016c3b6861504e9012e02086391506071c5ee87f300161cbc5fd804b2ce22204493832917de01640a6852517e1012e3978340808307a400e402f950600742ca87f300162f3ca368353038e18e402b8bef0a9253ec1c1806300ca2fea011c35315062fb405d801d038e2f743f986b100161cbc2a88143004620e45e7811b17e20744124857d0d9e2b940308d290962022c63893cd11d2018c4429670804700743f9946d001a00742a8835317da2f743f986b100161cbc2618b2915ca0184017867109b609d49fe81150a9e50f4011402f803a1fcc358800b0e5e02a430a861700461cac0a68bf107ce00bc27391710b964b02017c00d17e215445f784dd09664bca011c00d0aa20d4c397802f29ce1dec0a68bf1022a522c38980c117de018c5a5932b01e607d2005c01d0986008c020859505ae1ac4331804b0e42002c02a404b801a013402587db1506071c011804105ae194432c87ef003a1ac42ca84c3042208d404a8247048610cc2848bd707c20e0c5f994a310de21f41db83350ea1012e026802300820b5c32886630cb21fbc00e86b10b2a012c26182c915ee01741088adb046a091c121833d0876142457586f107c20e0c58794a310de21f47c8956102ae29ac9e688c916162c3429d814680bb007416b86b10046010433185950016130c3908055838a1fbc9d38aff094d002e32c84c30ca21fbc35881b107c2198ca3595410c9a002c046404d80962c5c1648bfa80970104011801d0986165416b86b10cb2194422185090a26091c1084023804601065fc82c91629008e16b862d003b00741fe80410046130c02a807f00961ad403a834300aa013403b8333055a02dc059964500ba55b4a60806b161901de03a834300aa1f840268c79110621fc47a891b03f6017403b80b702523fba03bc7f300ad015603a804d07fa010433380810666070c03b80b703a204546468249009615f435a834300a901de040833307fa199c2e7863900ea130c02080230a9601dc02580450e220ce435a407787fa199c2e780750c7201da040c3fd0cce173c31c804d00ea17441568065016e012c03bc5590d6901ae15b8cc080bb16c4587404d801a013403b86b500ea130c1fe8041004601ac31c86670caa19742e780810096020c2ac80b70fe600bc173875907c201741a18741124a24bc48d8885283659c42c281c7161d020e03a808100961f540358639009a01dc38884090e7611fc49688f5010602dc2c5816a810701ac31c804d00ee01d435a808100961f54388873b125a22dc493840908fe1ef4646833908ee0ccc0cb81c715622c2435494df11fa10e43af8b67161d02061fe806b0c721ad403a804d00ee1744261804100460114032871106720cca035c4c307fa0104011806b00ff55b4022406b87fa0104035804b009a162c03b86b500ea1b4423f816b11f2221404f407780ea0ff42a485470b9e31ac05b4075808201da035c085016d013665f8b0a808b00343f5855b0d9d010600e805307f9006600c82e3065900fe2ac8ac8807b02a4a35824f0726091c0318c5f18c631241df952c806b0b2457b4011806a00442b14035842a02d40068467006a2f4410a91d5002204d4b6b84f9007e18bc037806b005200f42078131026e130c02084570062035404185c28083119c01a8215187a00a4008803d23aa2f442078131026e04d4054809d01360ff433e8bcd04fa01c201fc467042a00840148011007a475401a8bd1081e02c431985cf2776090cb31956d0c5a17da01ac619006a56d201ec3e322e900d68ea8431209200f401a803f0f2a0a7c62981250b8e022201fc215086200d4aa08467007a412430c80450da25abc03f848b074e0314aac85ba807b119c218806b0c32011409b8135098616d401e9049042a00d401f807f187a1b443628b98807f082414f96ae807b112414540358da22af2008c4670022087c11286c3222d00460068215043e0044112902308ae00a488491d5006a02a401e80410862443461e86d1007e442c038819e808300f410f8011044a408cac09118807b003410a821f002208948118457026a423409b802923aa00d40548bd1007a13e40208bcd2b9e445a020c00d0c1613e401e83d71112225402091090c3e020403a81bb009a241c1fb84590a32146c076910e81030104261806b00620354040408382b207da040c1f702b24f0a01ac417221100460088097043e089404080910069020609a8466806b004404b821501520a345a981850b79004610f822522320854054837b187a475410f82250052442473786c30452440c09a908d00222f4430c80350d8602a4041872f04d603440409113221e17940b184f701b2155414a80fa8107187c20b86090c8e243448488e1109a1a6c3be8251221e13b4a0940818c3200d413580d12226) (ReplayFast.packedGroup 6 0x2c5838073003608bc00a80cb0006062c018946d0fd602140fe8215015217bc19795b5010e546400080cf085e177c088401b803a002c0038b0700da01cc03484c326fe4eecaa0853f046606940d980e10c72195432e801b0626090c1e783cd09b2053c09c8107021600b4031801f15922b6c58a8aeb161e53ec3b38190803f007c6cf8db51a9635cc242889e803f071ca7d85db0a4a350a00dc01d000e08cc77b800b277601b403993f301522a6400e954118922e6c62b800b000e08cc03093bb01c22c1c35f8403003649a414c84ff24f201e48d5401b801a02a400e800b000e2c1c2019541277603849bf80c304661ac435f84c3094e1b2c00d854f22a246c4946926f00f2497200ac0852a0d003e01383548017002c008801d003e0a8c006800f000e01cc254868b003a002c03484c3057a04cc097806d042a043c230804f03be541403381ad116a02e411780710042314c5328014804317ec015832101b647249189275260a4ba416f807a801f00340058011000e0074261946b0196550412281ff00da04cc027400b8022001c00e84c3001e07440398069001612a4a3580cb048a0034036804e80370744210400b800e003c039801d05e622d434581d1001600442618a65002a1accadf4015803a554c34a8709002a0b3c68e8da91b8e36cc2a49496802b2c4c5648b150036560a007c013095e003a009c073000d003e00586950d1617ec009800f000e00741678d1d1b5237041c7863f0a8a371caed8ae7066e3522007c007003a2b245858b11071e18fc2a28b152bb62b9c00740138bf61a2c00586950022001c00e84c3004618dc1678b11071e18fc58a8ae715b60cdc03680150042009c0098a6a804717ec345800b0d2a0044003801d098634746e0838f0c7e371c573806d002a35240138337002600845c4400b805218dc008801d059e002c1c6837d14d63fcc575400b8016045401482cf162218dc00380730d1612bc2fd863f00462c52014c00b022a0044003801d1a3a370400c80730d1612bc2fd863f1b8e008e38082ae80330e341be8b891fe63572007c33715b5002e0088007003a01cca82868b0032003c25486370036005408e866f0015005603680150f8a53e40bd8b6d055d002e006800700da01a42618027023a002c027401b8922120c584400b803a001c03995050032003c13984a90d1600440e8848b017208bc48f82ab054a1f1435082430a6a002c68b8ac919f605941028d12801f001c039868b00da01a4008801d098651ac35d839301965504122824704861134100822f07b2003c0df81d1095e17ec05c805f00160f9415981271a3e123468d400f801a032c35d84c3001e349420a823b0c9a4dcc17986748033001c03995050022007468e8da900323674a358393048635246ae833705aa09ec0c790ab241644c427c8360803336a468e8b13000e01cc3459505003a116424284a900322b9c0fe82c11b8e0d0c12c40199b5234746a4833704b2063c0bd40158c4e1192008c0a92b4d002e15795ad02f5001e16b80110046006c00e8007094e4e9a003c595001600540088023006a006c0ab8007066a00642398645059200fa00cc01d28d6090c01a815729e200dc23f80632a59001e00380158022008c00d800b0e5e2a0c5fa8bdd0a96123c05080110046165400d801d0d6215e41dc803700c500462ca801b003a002c39787b500322fd40088839002a150403e8bf08023007400c801b0b2a002c00887eb17f62fd419a80151782151c2a0964517de2fc4a878bf280331fac2ca801b00161cbc0ab834505922c5c01480190d4e02f4a878b0f2c8a2b22014c00b000e1cbc1a8401982ae1fac3d9801d068a0b2458b803314d6065406481490a2211c42be80bf09ae052c1e380a7291d00565fa8a8303921fac5fd87b301de06545eb8383029214441bb967117de15f42cc85dd1e6a22047638ecb17ba0ae446b84b117e20f941444011803a1ac4103801b000e2fd454185950016130c0148121005e3c0c5f88541002201bc15c8023078e3cd43da87eb004e00642ab40118036001c5fa8a830b2a0074358800b0e5e02bc5ee8043091e04e40d294a701b9001e00d801d0d62002c261815705920d140038207005200bc7818a6b0d4e312c0f38b170fd61b3c011804103a9001e164801b02ae002c01480070a961a9c01a94e70f6a008a003c01d0d620054014800b05922b6c38a83450036055c0e581e724c6001c01a81030c8a495c20696a2800f001c00882970251010600d8157003a1ac4005872f0d9e008ca2980350a96079a017c121000500862c781a88023008c3da801b00164d4c00881570592072ca738809161900465418bf50392539c4048bf0800f008c3f585950816006c00e86b100161cbc261937f054e550418981b3018e08d41218007066220e4010801115062fd45fd8f350006044a010c7b50c721b2c014801d26fe06ccaa0801b001614d40108a830a5e2fd2010c01d2a821ac415380e100361afc0058157005e1a9c2448020805f46b4936926324e60b241374007803a550435882a701c21654121937f01860c4c01187eb0f6a006c00584c3066a00a4037813529ce113401783cf01a6053c020815700223bdc00385a704f211c4272834680832fd45f88bd717f616642a08510805f194c2fc4023803a1ac43678435274d)) (q (ReplayFast.packedGroup 5 0x371c6ae82e92a6a07b46dd95410626167448180e908a5006600e800306fa0e3c34a8ff3003100360018001066a3e4400d948b03c2003200dc0030002002c00e801f066a01241db81c7162a1a54589863715b60cec575839d04860a1200cc019059e2baa006d6c71f223702004c003003a0b4c16a801b073a0142001c023000600343be80090c9500360008007069e008c34a8029059e002c002864b1b8e0cec0068d5c8053008c325800b0d2a00040038adb069e2c5419d800d15d5006e00d8aea8047007400380010046090c11593ba8047008c3f583a7003a008c3878038804f08c40034023800e0004118946d003900860298006801b00740008243000e003403681370262170c1434009803a008408c8021003e008c0048007003a130c0318d5f15d6070c3f09671059e22046ae89270d6201fc02286390e221cf2010c01f004600240ec8d611b96070cb38888110ce1a5400e8243000e4eeca3e81ed03fa06b46a682e905a600041bc822d0f6651b200dc2cf1ab90026003801d00120084013801b160e001456d4027800e0074261800100162b6c6a580050d6201fc02286390cce19741168711067234e415083130a86113c6a14023866a0002010c01f03860cdc16a8385027e007414780a90042008c58a87151dc659c4ac28a75033a220c43e81ed0f5a1d9c45b886f2a822c3c1ad8b09046a164423193bb054e11fc24582dd0bad008e09f838500420b5400e828f0152008c441887d061222dc437819d06b654d41ae82350b221eac3d6946b063607b49dd82a7054a0b740d682cf1b7636744a1848b08c5008e16a813f070a0084a8f8007003a130c63c96c7057e59c43d287d31b86371c6da831b0146026403f81ed05421974189822080430b54432886310e221f41ae87a3076d007e000834f000d002600380091b960d3c000401b800e0d2c000400983860e1409f87e106860edc440887d10ce21bc0048d4d0017001c1a480008013007416a958506b607b411a93bb0d2900161678d4880072e241678a6a8003001c039800b003a2c1c00d81fd045e51b43688015010a1fac23f946b00020074054870f049a318c62483bf18be2354a9640018016001c00d822f0da211fc00e946d0fd62c1c042806d00d2130c05480310002011c0a2878509a9000600e84c3000e01b41ec800b160e01cc00d822f002a1b4423f808500d2000c01e800d0002001c005801d003608bca3687eb00d2130c03683d9160e01cc00a80cb00060764055818b00620214ab6820103fa02a41e7801f001202b445a82c3025a16dc002868d01d60efa00fd5052c250006006800700d20074261806d07b2) (q (ReplayFast.packedGroup 3 0x7c21181b3034a550400386d3298e3904042400b8456001a004c017001d001600e8007003e000419a8215051e02a4005864b00320034440886110ce249c00d86950046001416780091b8e3b8c37282e9060e1c5408b803b0ae618342f94023803e007400380010c96006c34a8019001a2204493886710c2002c19a8215051e02a458a8b1315b61c540048573063a0c6c37283070c7618f408b803b0c05006e00e8003003e192c00c800d1102219c005806529160e847f9801b162a2c4c56d8aeb0936561401284ab03da548200dc003000200747f983a1003e192c00c800d10fa21bc440886700160cd400282cf0012) (ReplayFast.packedGroup 2 0x80030021000600080070456004c05480030042318c00e9541000a001c3978014800b009c000400380020074002800b26fe031c0d981a50012550400180070986108c00687f3298e3904368400d803a000c00286b10016130c004937f018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35190 : (runProg 6 (evenMask 217) (s35190,get4 s35190 0) p35190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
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
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h58 h68 h72 h76 h82 h88 h90 h96 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s35190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,(R Z6696 u118 118),(R u1 Z3 1)⟩,⟨Z950,Z4502,(R Z7478 u58 58),Z950⟩,⟨Z1812,Z5292,Z1812,Z1812⟩,⟨(R u113 Z2537 113),Z6044,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3616,(R Z7026 u58 58),(R u1 Z211 1)⟩,⟨Z1096,(R Z4774 u72 72),(R Z7677 u58 58),Z1096⟩,⟨Z2035,(R Z5418 u90 90),Z2035,Z2035⟩,⟨(R u49 Z2712 49),(R Z6192 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z484,Z3773,(R Z7173 u82 82),Z484⟩,⟨Z1300,(R Z4864 u72 72),(R Z7809 u108 108),Z1300⟩,⟨Z2169,(R Z5525 u90 90),Z2169,Z2169⟩,⟨Z3003,Z6406,Z3003,Z3003⟩⟩,⟨⟨Z716,(R Z4038 u72 72),(R Z7275 u82 82),Z716⟩,⟨(R u32 Z1503 32),(R (R Z5158 u38 38) u102 102),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2351,Z5774,Z2351,Z2351⟩,⟨Z3197,Z6558,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3417,(R Z6900 u58 58),(R u65 Z25 65)⟩,⟨Z979,(R (R Z4608 u38 38) u102 102),(R Z7592 u108 108),Z979⟩,⟨(R Z1842 u4 4),(R Z5313 u90 90),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u49 Z2598 49),Z6088,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3656,Z7065,(R Z272 u38 38)⟩,⟨Z1171,(R Z4795 u72 72),(R Z7704 u58 58),Z1171⟩,⟨Z2064,(R (R Z5445 u38 38) u102 102),Z2064,Z2064⟩,⟨Z2806,(R (R Z6228 u82 82) u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3855,(R Z7193 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1369,(R Z4880 u72 72),(R (R Z7846 u108 108) u118 118),Z1369⟩,⟨Z2198,(R (R (R Z5558 u38 38) u90 90) u102 102),Z2198,Z2198⟩,⟨(R u127 Z3051 127),Z6440,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4184,(R (R (R Z7292 u58 58) u82 82) u118 118),(R u79 Z742 79)⟩,⟨Z1546,Z5196,Z1546,Z1546⟩,⟨Z2387,(R (R Z5795 u38 38) u102 102),Z2387,Z2387⟩,⟨(R Z3229 u118 118),Z6590,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3493,Z6925,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1048,Z4672,(R Z7630 u118 118),Z1048⟩,⟨(R Z1892 u38 38),Z5350,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2665,Z6122,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z320 15),Z3692,Z7119,(R u15 Z320 15)⟩,⟨(R u24 Z1195 24),(R Z4812 u72 72),(R Z7736 u108 108),(R u24 Z1195 24)⟩,⟨Z2105,(R (R Z5475 u38 38) u102 102),Z2105,Z2105⟩,⟨Z2871,Z6266,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z622 15),Z3880,(R Z7229 u82 82),(R u15 Z622 15)⟩,⟨(R u32 Z1405 32),(R Z4901 u72 72),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2248,(R (R Z5618 u38 38) u102 102),Z2248,Z2248⟩,⟨(R Z3095 u58 58),Z6480,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4316 u90 90),Z7363,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5811 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6626 u58 58),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R Z6990 u118 118),(R u65 Z127 65)⟩,⟨(R u24 Z1078 24),Z4732,Z7653,(R u24 Z1078 24)⟩,⟨Z1990,(R (R Z5387 u38 38) u102 102),Z1990,Z1990⟩,⟨Z2689,Z6160,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z437 65),Z3730,(R Z7151 u58 58),(R u65 Z437 65)⟩,⟨Z1260,(R Z4834 u72 72),(R Z7766 u118 118),Z1260⟩,⟨Z2133,Z5495,Z2133,Z2133⟩,⟨(R u49 Z2930 49),Z6312,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z688,(R Z3998 u72 72),(R Z7250 u82 82),Z688⟩,⟨Z1478,(R (R Z5093 u38 38) u102 102),Z1478,Z1478⟩,⟨Z2318,(R (R Z5679 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R Z6526 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z875,(R Z4404 u90 90),Z7425,Z875⟩,⟨Z1762,Z5270,Z1762,Z1762⟩,⟨(R u49 Z2514 49),Z5845,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6670 u58 58),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3345,(R Z6704 u118 118),(R u1 Z7 1)⟩,⟨Z961,Z4568,(R Z7486 u118 118),Z961⟩,⟨Z1817,Z5298,Z1817,Z1817⟩,⟨(R u49 Z2542 49),Z6058,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,(R Z7034 u118 118),(R u65 Z226 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4780 u72 72),(R (R Z7681 u58 58) u108 108),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2039,(R Z5423 u90 90),Z2039,Z2039⟩,⟨(R u113 Z2739 113),(R Z6200 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z492,Z3795,(R Z7179 u82 82),Z492⟩,⟨(R Z1311 u58 58),(R (R (R Z4868 u38 38) u72 72) u102 102),(R (R Z7825 u108 108) u118 118),(R Z1311 u58 58)⟩,⟨Z2179,(R (R (R Z5542 u38 38) u90 90) u102 102),Z2179,Z2179⟩,⟨(R Z3014 u90 90),Z6414,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z720,(R Z4048 u72 72),(R Z7279 u82 82),Z720⟩,⟨Z1510,(R (R Z5162 u38 38) u102 102),Z1510,Z1510⟩,⟨Z2358,Z5778,Z2358,Z2358⟩,⟨Z3209,(R Z6564 u118 118),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,(R Z6906 u82 82),(R u65 Z29 65)⟩,⟨(R u24 Z988 24),Z4628,Z7601,(R u24 Z988 24)⟩,⟨Z1850,(R (R Z5318 u38 38) u102 102),Z1850,Z1850⟩,⟨(R u113 Z2623 113),(R Z6096 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3666,(R Z7081 u58 58),(R Z294 u72 72)⟩,⟨(R Z1179 u88 88),(R (R Z4799 u72 72) u90 90),Z7715,(R Z1179 u88 88)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5451,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u63 Z2826 63),Z6236,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3861,(R Z7198 u82 82),(R u79 Z555 79)⟩,⟨Z1382,(R Z4885 u72 72),Z1382,Z1382⟩,⟨Z2214,(R Z5567 u90 90),Z2214,Z2214⟩,⟨(R u127 Z3062 127),(R Z6447 u58 58),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4228,(R Z7331 u58 58),(R u79 Z746 79)⟩,⟨(R Z1550 u96 96),Z5202,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2396 u102 102),(R (R Z5799 u38 38) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3235 63),(R Z6598 u58 58),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R Z6944 u118 118),(R u65 Z68 65)⟩,⟨Z1057,Z4684,Z7634,Z1057⟩,⟨Z1897,(R (R Z5373 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2669,Z6130,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z344 79),Z3699,Z7128,(R u79 Z344 79)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102),(R Z7749 u108 108),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2110,(R (R Z5479 u38 38) u102 102),Z2110,Z2110⟩,⟨Z2891,(R Z6274 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z647 79),Z3884,(R (R Z7233 u82 82) u108 108),(R u79 Z647 79)⟩,⟨(R u76 Z1428 76),Z5063,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2256,(R (R Z5622 u38 38) u102 102),Z2256,Z2256⟩,⟨Z3108,(R Z6492 u58 58),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4334 u38 38) u102 102),Z7379,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5232 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2475,(R (R Z5815 u38 38) u102 102),Z2475,Z2475⟩,⟨(R u127 Z3259 127),(R Z6634 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3578,Z6995,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1083,(R Z4758 u72 72),Z7660,Z1083⟩,⟨Z2004,Z5394,Z2004,Z2004⟩,⟨Z2693,(R Z6167 u58 58),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z447 65),Z3741,(R Z7158 u108 108),(R u65 Z447 65)⟩,⟨(R Z1282 u90 90),(R Z4839 u72 72),Z7778,(R Z1282 u90 90)⟩,⟨Z2137,Z5499,Z2137,Z2137⟩,⟨(R u113 Z2946 113),(R Z6330 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z692,(R (R (R Z4014 u38 38) u72 72) u102 102),(R (R Z7255 u82 82) u118 118),Z692⟩,⟨Z1490,(R Z5103 u90 90),Z1490,Z1490⟩,⟨Z2328,(R (R Z5754 u38 38) u102 102),Z2328,Z2328⟩,⟨(R u127 Z3151 127),Z6534,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z888,(R (R Z4436 u38 38) u102 102),Z7437,Z888⟩,⟨Z1771,Z5275,Z1771,Z1771⟩,⟨(R u49 Z2524 49),Z5856,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R Z6676 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,(R (R Z6710 u58 58) u118 118),(R u1 Z12 1)⟩,⟨Z967,Z4584,Z7572,Z967⟩,⟨Z1821,Z5302,Z1821,Z1821⟩,⟨(R u49 Z2548 49),Z6068,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3639,(R Z7044 u82 82),(R u65 Z238 65)⟩,⟨(R u24 Z1130 24),(R Z4784 u72 72),Z7691,(R u24 Z1130 24)⟩,⟨Z2049,(R Z5428 u90 90),Z2049,Z2049⟩,⟨(R Z2750 u118 118),(R Z6212 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z510 u90 90),Z3810,(R (R Z7183 u82 82) u108 108),(R Z510 u90 90)⟩,⟨Z1344,(R (R (R Z4872 u38 38) u72 72) u102 102),(R Z7833 u108 108),Z1344⟩,⟨(R Z2183 u108 108),(R Z5548 u90 90),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,Z6424,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z726 15),Z4144,(R (R Z7283 u82 82) u108 108),(R u15 Z726 15)⟩,⟨(R u32 Z1514 32),Z5172,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2367,Z5785,Z2367,Z2367⟩,⟨Z3216,Z6572,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z6910 u82 82),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z4644,Z7614,(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z5326,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2634 113),(R Z6102 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3682,Z7101,(R Z298 u102 102)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R (R Z4804 u38 38) u72 72) u102 102),(R Z7723 u108 108),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2083,Z5466,Z2083,Z2083⟩,⟨(R u127 Z2841 127),Z6248,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z3866,(R Z7215 u82 82),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1392,(R Z4891 u72 72),Z1392,Z1392⟩,⟨(R Z2237 u108 108),(R Z5578 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3079,Z6456,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z750 79),Z4248,(R Z7342 u58 58),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5208 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2400 u102 102),(R (R Z5803 u38 38) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6608,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,Z6973,(R u1 Z103 1)⟩,⟨Z1065,Z4698,Z7643,Z1065⟩,⟨(R Z1919 u102 102),Z5378,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2678,Z6140,Z2678,Z2678⟩⟩,⟨⟨(R u24 Z369 24),Z3706,(R Z7135 u118 118),(R u24 Z369 24)⟩,⟨(R u24 Z1205 24),(R (R Z4821 u72 72) u90 90),Z7755,(R u24 Z1205 24)⟩,⟨Z2116,Z5486,Z2116,Z2116⟩,⟨(R (R Z2908 u88 88) u118 118),Z6284,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z3978 u72 72),(R (R Z7237 u58 58) u82 82),(R u79 Z658 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5074 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2295,Z5638,Z2295,Z2295⟩,⟨(R Z3120 u108 108),Z6500,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4355,Z7385,(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1733 u38 38),Z5243,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2501 u108 108),Z5824,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3263 127),Z6644,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3591,Z7002,(R u68 Z183 68)⟩,⟨(R u24 Z1088 24),(R Z4764 u72 72),Z7667,(R u24 Z1088 24)⟩,⟨Z2015,Z5404,Z2015,Z2015⟩,⟨Z2697,(R Z6172 u82 82),Z2697,Z2697⟩⟩,⟨⟨Z455,Z3760,(R Z7163 u108 108),Z455⟩,⟨Z1287,(R Z4845 u72 72),(R Z7782 u108 108),Z1287⟩,⟨Z2143,Z5505,Z2143,Z2143⟩,⟨(R u113 Z2955 113),Z6338,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z705,(R Z4022 u72 72),(R (R Z7260 u82 82) u108 108),Z705⟩,⟨Z1494,(R (R Z5118 u38 38) u102 102),Z1494,Z1494⟩,⟨Z2341,(R (R Z5758 u38 38) u102 102),Z2341,Z2341⟩,⟨(R u127 Z3162 127),Z6540,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z934,Z4452,(R Z7448 u108 108),Z934⟩,⟨Z1783,(R (R Z5279 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2528 113),Z5862,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R (R Z6682 u108 108) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z6891,(R u65 Z21 65)⟩,⟨Z972,(R (R Z4596 u38 38) u102 102),(R Z7583 u108 108),Z972⟩,⟨Z1829,Z5308,Z1829,Z1829⟩,⟨(R u113 Z2575 113),Z6080,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z258,Z3645,(R Z7050 u82 82),Z258⟩,⟨Z1142,(R (R (R Z4790 u38 38) u72 72) u102 102),Z7697,Z1142⟩,⟨(R Z2053 u38 38),Z5439,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6220 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z530 15),Z3817,(R (R Z7187 u58 58) u82 82),(R u15 Z530 15)⟩,⟨Z1356,(R Z4876 u72 72),(R Z7839 u58 58),Z1356⟩,⟨Z2189,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2189,Z2189⟩,⟨Z3042,(R Z6432 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z731 15),Z4168,(R Z7287 u82 82),(R u15 Z731 15)⟩,⟨Z1519,Z5191,Z1519,Z1519⟩,⟨Z2380,(R (R Z5791 u38 38) u102 102),Z2380,Z2380⟩,⟨(R Z3225 u118 118),(R Z6582 u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R Z6914 u82 82),(R u1 Z42 1)⟩,⟨Z1037,Z4656,(R Z7622 u58 58),Z1037⟩,⟨Z1871,(R Z5337 u90 90),Z1871,Z1871⟩,⟨Z2647,Z6110,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z308 15),Z3688,Z7111,(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z4808 u72 72),(R Z7729 u58 58),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2093,Z5471,Z2093,Z2093⟩,⟨(R u127 Z2850 127),Z6256,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3875,(R (R Z7222 u82 82) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1396,(R Z4895 u72 72),Z1396,Z1396⟩,⟨Z2243,(R (R Z5608 u38 38) u102 102),Z2243,Z2243⟩,⟨Z3091,Z6468,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z754 79),Z4284,Z7355,(R u79 Z754 79)⟩,⟨Z1659,Z5219,Z1659,Z1659⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5807 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z6616,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3555,(R Z6980 u118 118),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1074,Z4712,Z7648,Z1074⟩,⟨Z1977,(R (R Z5383 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2684,(R Z6152 u108 108),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z415 1),Z3721,Z7141,(R u1 Z415 1)⟩,⟨Z1242,(R (R Z4825 u72 72) u90 90),(R Z7760 u108 108),Z1242⟩,⟨Z2125,Z5490,Z2125,Z2125⟩,⟨Z2912,(R Z6292 u58 58),Z2912,Z2912⟩⟩,⟨⟨Z671,(R Z3988 u72 72),(R (R Z7246 u82 82) u118 118),Z671⟩,⟨Z1465,(R Z5088 u90 90),Z1465,Z1465⟩,⟨Z2304,(R (R Z5675 u38 38) u102 102),Z2304,Z2304⟩,⟨Z3124,(R Z6516 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4388 u38 38) u90 90) u102 102),Z7392,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1737 u38 38),Z5254,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2505 u108 108),Z5839,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3267 63),(R Z6656 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3602,(R Z7017 u108 108),(R u1 Z195 1)⟩,⟨(R u24 Z1092 24),(R Z4768 u72 72),(R Z7671 u118 118),(R u24 Z1092 24)⟩,⟨Z2027,Z5412,Z2027,Z2027⟩,⟨(R u49 Z2701 49),(R Z6184 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z480 u12 12),Z3764,(R Z7169 u58 58),(R Z480 u12 12)⟩,⟨Z1293,(R Z4860 u72 72),(R (R Z7790 u58 58) u108 108),Z1293⟩,⟨Z2151,(R Z5511 u90 90),Z2151,Z2151⟩,⟨Z2992,(R Z6346 u58 58),Z2992,Z2992⟩⟩,⟨⟨Z712,(R Z4030 u72 72),(R (R Z7264 u58 58) u82 82),Z712⟩,⟨Z1499,(R (R Z5148 u38 38) u102 102),Z1499,Z1499⟩,⟨Z2345,Z5768,Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z6551 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z940,(R (R Z4480 u38 38) u102 102),(R Z7456 u108 108),Z940⟩,⟨Z1796,(R (R Z5283 u38 38) u102 102),Z1796,Z1796⟩,⟨(R u113 Z2532 113),(R Z6034 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z6688 u58 58) u108 108),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R Z6699 u58 58),(R u1 Z4 1)⟩,⟨Z951,Z4512,(R Z7479 u108 108),Z951⟩,⟨Z1813,Z5294,Z1813,Z1813⟩,⟨(R u113 Z2538 113),Z6050,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3618,(R Z7028 u108 108),(R u1 Z213 1)⟩,⟨Z1110,(R (R (R Z4775 u38 38) u72 72) u102 102),(R Z7678 u108 108),Z1110⟩,⟨Z2036,(R Z5419 u90 90),Z2036,Z2036⟩,⟨(R u49 Z2717 49),(R Z6194 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3774,(R Z7176 u82 82),(R Z485 u12 12)⟩,⟨Z1302,(R Z4865 u72 72),(R (R Z7811 u58 58) u108 108),Z1302⟩,⟨Z2170,(R Z5528 u90 90),Z2170,Z2170⟩,⟨Z3005,Z6408,Z3005,Z3005⟩⟩,⟨⟨Z717,(R Z4042 u72 72),(R (R Z7276 u82 82) u118 118),Z717⟩,⟨(R u32 Z1504 32),(R (R Z5159 u38 38) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2352,Z5775,Z2352,Z2352⟩,⟨(R Z3200 u58 58),Z6559,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3418,(R Z6901 u82 82),(R u65 Z26 65)⟩,⟨(R u24 Z981 24),(R (R Z4612 u38 38) u102 102),(R Z7596 u58 58),(R u24 Z981 24)⟩,⟨(R Z1843 u4 4),Z5314,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u49 Z2610 49),Z6090,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3661,(R Z7067 u58 58),(R Z273 u38 38)⟩,⟨Z1174,(R Z4796 u72 72),Z7706,Z1174⟩,⟨Z2073,Z5447,Z2073,Z2073⟩,⟨(R u63 Z2814 63),(R (R Z6230 u58 58) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3858,(R Z7195 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1375,(R Z4881 u72 72),(R (R Z7847 u58 58) u108 108),Z1375⟩,⟨Z2203,(R Z5560 u90 90),Z2203,Z2203⟩,⟨(R u127 Z3056 127),(R Z6442 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4188,Z7304,(R u79 Z743 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5198,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2390,(R (R Z5796 u38 38) u102 102),Z2390,Z2390⟩,⟨(R u63 Z3232 63),Z6592,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3495,Z6929,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1051,Z4676,(R Z7631 u58 58),Z1051⟩,⟨(R Z1893 u38 38),(R (R Z5354 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2666,Z6124,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z340 79),Z3694,Z7122,(R u79 Z340 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R (R Z4813 u72 72) u90 90),Z7738,(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2107,(R (R Z5476 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u24 Z2872 24),Z6268,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z634 15),Z3881,(R Z7230 u82 82),(R u15 Z634 15)⟩,⟨(R u32 Z1407 32),(R Z4902 u72 72),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2250,(R (R Z5619 u38 38) u102 102),Z2250,Z2250⟩,⟨Z3096,(R Z6486 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4320,Z7367,(R u32 (R u15 Z761 15) 32)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5227 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5812 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6627 u58 58),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z6992,(R u65 Z128 65)⟩,⟨(R u24 Z1079 24),(R (R Z4754 u72 72) u90 90),(R Z7655 u108 108),(R u24 Z1079 24)⟩,⟨Z2001,(R (R Z5388 u38 38) u102 102),Z2001,Z2001⟩,⟨Z2690,(R Z6162 u118 118),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z440 65),Z3733,Z7155,(R u65 Z440 65)⟩,⟨Z1273,(R Z4835 u72 72),(R (R Z7768 u58 58) u118 118),Z1273⟩,⟨Z2134,Z5496,Z2134,Z2134⟩,⟨(R u49 Z2932 49),Z6316,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z689,(R Z4000 u72 72),(R Z7251 u82 82),Z689⟩,⟨Z1479,Z5098,Z1479,Z1479⟩,⟨Z2319,Z5693,Z2319,Z2319⟩,⟨(R u63 Z3136 63),(R Z6528 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z885,(R Z4408 u90 90),Z7427,Z885⟩,⟨(R Z1763 u102 102),Z5271,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2515 49),Z5848,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z6671 u58 58),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R Z6706 u58 58),(R u1 Z8 1)⟩,⟨Z964,Z4576,Z7568,Z964⟩,⟨Z1818,Z5299,Z1818,Z1818⟩,⟨(R u49 Z2544 49),Z6060,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3633,(R (R Z7036 u58 58) u118 118),(R u65 Z227 65)⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z4781 u72 72),(R Z7685 u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2040,(R Z5424 u90 90),Z2040,Z2040⟩,⟨(R u113 Z2743 113),(R Z6202 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3797,(R Z7180 u82 82),(R u76 Z496 76)⟩,⟨(R Z1314 u58 58),(R (R (R Z4869 u38 38) u72 72) u102 102),(R Z7830 u118 118),(R Z1314 u58 58)⟩,⟨Z2180,(R Z5544 u90 90),Z2180,Z2180⟩,⟨(R Z3015 u90 90),Z6416,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z721,Z4124,(R Z7280 u82 82),Z721⟩,⟨(R u32 Z1511 32),(R (R Z5163 u38 38) u102 102),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2360,Z5779,Z2360,Z2360⟩,⟨Z3210,(R Z6566 u58 58),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,(R Z6907 u82 82),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z4634,(R Z7604 u58 58),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),Z5323,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2624 113),(R Z6098 u58 58),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3668,Z7095,(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1180 u88 88),(R Z4800 u72 72),(R Z7716 u118 118),(R Z1180 u88 88)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5452,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z2834 127),Z6242,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3862,(R Z7199 u82 82),(R u79 Z556 79)⟩,⟨Z1388,(R Z4886 u72 72),Z1388,Z1388⟩,⟨Z2229,(R Z5569 u90 90),Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6448 u58 58),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4232,Z7336,(R u79 Z747 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5204,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2397,(R (R Z5800 u38 38) u102 102),Z2397,Z2397⟩,⟨(R u63 Z3237 63),(R Z6599 u58 58),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R Z6969 u118 118),(R u65 Z70 65)⟩,⟨Z1058,Z4688,(R Z7638 u108 108),Z1058⟩,⟨Z1911,Z5374,Z1911,Z1911⟩,⟨Z2670,Z6132,Z2670,Z2670⟩⟩,⟨⟨(R u79 Z346 79),Z3701,Z7131,(R u79 Z346 79)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z4818 u72 72) u90 90),Z7751,(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2112,(R (R Z5480 u38 38) u102 102),Z2112,Z2112⟩,⟨Z2902,(R Z6276 u108 108),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z648 79),Z3885,(R Z7234 u82 82),(R u79 Z648 79)⟩,⟨Z1429,(R (R Z5064 u38 38) u102 102),Z1429,Z1429⟩,⟨Z2259,(R (R Z5623 u38 38) u102 102),Z2259,Z2259⟩,⟨Z3112,Z6494,Z3112,Z3112⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z4336 u38 38) u102 102),Z7380,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1712,(R Z5234 u90 90),Z1712,Z1712⟩,⟨Z2477,(R (R Z5816 u38 38) u102 102),Z2477,Z2477⟩,⟨(R u127 Z3260 127),(R Z6636 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3579,(R Z6996 u108 108),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1085,(R (R (R Z4759 u38 38) u72 72) u102 102),Z7661,Z1085⟩,⟨Z2009,Z5397,Z2009,Z2009⟩,⟨Z2694,(R Z6168 u58 58),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z449 65),Z3756,Z7159,(R u65 Z449 65)⟩,⟨(R Z1283 u90 90),(R (R (R Z4840 u38 38) u72 72) u102 102),Z7779,(R Z1283 u90 90)⟩,⟨Z2138,Z5500,Z2138,Z2138⟩,⟨(R u113 Z2947 113),(R Z6332 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z694,(R (R (R Z4016 u38 38) u72 72) u102 102),(R (R Z7256 u58 58) u82 82),Z694⟩,⟨Z1491,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1491,Z1491⟩,⟨Z2329,(R (R Z5755 u38 38) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6535,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z889,Z4440,(R Z7442 u118 118),Z889⟩,⟨Z1772,Z5276,Z1772,Z1772⟩,⟨(R u113 Z2525 113),Z5857,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z6678 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R (R Z6711 u58 58) u118 118),(R u1 Z18 1)⟩,⟨Z969,Z4588,(R Z7573 u108 108),Z969⟩,⟨Z1823,Z5303,Z1823,Z1823⟩,⟨(R u49 Z2551 49),Z6070,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R Z7046 u82 82),(R u65 Z239 65)⟩,⟨(R u24 Z1133 24),(R (R Z4785 u72 72) u90 90),(R Z7692 u108 108),(R u24 Z1133 24)⟩,⟨Z2050,(R (R Z5434 u38 38) u102 102),Z2050,Z2050⟩,⟨Z2768,(R (R Z6214 u82 82) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z512,Z3811,(R Z7184 u82 82),Z512⟩,⟨Z1349,(R (R (R Z4873 u38 38) u72 72) u102 102),(R Z7834 u108 108),Z1349⟩,⟨(R Z2184 u108 108),(R (R (R Z5551 u38 38) u90 90) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3024 63),Z6426,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4152,(R (R Z7284 u82 82) u108 108),(R u15 Z727 15)⟩,⟨(R u32 Z1515 32),Z5173,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2375,Z5788,Z2375,Z2375⟩,⟨Z3219,Z6574,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R Z6911 u82 82),Z35⟩,⟨(R (R Z1018 u82 82) u88 88),Z4648,(R Z7617 u58 58),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u68 Z1860 68),(R Z5328 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2635 113),(R Z6104 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3683,(R Z7102 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1188 24),(R Z4805 u72 72),(R Z7724 u108 108),(R u24 Z1188 24)⟩,⟨Z2084,Z5467,Z2084,Z2084⟩,⟨(R u127 Z2846 127),Z6250,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z3868,(R Z7218 u82 82),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1393,(R Z4892 u72 72),Z1393,Z1393⟩,⟨(R Z2238 u108 108),(R Z5581 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3080,Z6460,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z751 79),Z4252,Z7346,(R u79 Z751 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5209,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2401,(R (R Z5804 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6610 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,Z6975,(R u1 Z104 1)⟩,⟨Z1070,Z4704,Z7645,Z1070⟩,⟨(R Z1920 u102 102),Z5379,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2679,Z6144,Z2679,Z2679⟩⟩,⟨⟨(R Z375 u4 4),Z3716,(R Z7136 u58 58),(R Z375 u4 4)⟩,⟨Z1235,(R (R Z4822 u72 72) u90 90),(R Z7757 u118 118),Z1235⟩,⟨Z2119,Z5487,Z2119,Z2119⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6286 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z3980 u72 72),(R Z7239 u82 82),(R u79 Z659 79)⟩,⟨Z1447,(R (R Z5079 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2300,Z5639,Z2300,Z2300⟩,⟨(R Z3121 u108 108),Z6504,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4356,(R Z7388 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1734 u38 38),Z5244,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2502 u108 108),Z5825,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3264,(R Z6648 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3593,(R Z7004 u108 108),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u24 Z1089 24),(R Z4765 u72 72),(R Z7668 u108 108),(R u24 Z1089 24)⟩,⟨Z2016,Z5405,Z2016,Z2016⟩,⟨Z2698,(R Z6174 u82 82),Z2698,Z2698⟩⟩,⟨⟨Z459,Z3761,(R Z7164 u108 108),Z459⟩,⟨Z1289,(R Z4846 u72 72),(R Z7786 u58 58),Z1289⟩,⟨Z2145,Z5506,Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z6340,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z706,(R Z4024 u72 72),(R Z7261 u82 82),Z706⟩,⟨Z1495,(R (R Z5129 u38 38) u102 102),Z1495,Z1495⟩,⟨Z2342,(R (R Z5759 u38 38) u102 102),Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z6544,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z935,Z4456,Z7450,Z935⟩,⟨Z1786,(R (R Z5280 u38 38) u102 102),Z1786,Z1786⟩,⟨(R u113 Z2529 113),Z5915,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),(R (R Z6684 u108 108) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,Z6892,(R u65 Z22 65)⟩,⟨Z974,(R (R Z4600 u38 38) u102 102),(R Z7587 u58 58),Z974⟩,⟨Z1830,Z5309,Z1830,Z1830⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6082 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨Z268,Z3647,(R (R Z7052 u58 58) u82 82),Z268⟩,⟨(R Z1155 u31 31),(R Z4791 u72 72),Z7699,(R Z1155 u31 31)⟩,⟨(R Z2056 u38 38),Z5440,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z2777 u38 38),(R Z6222 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z531 15),Z3823,(R Z7190 u82 82),(R u15 Z531 15)⟩,⟨(R Z1363 u31 31),(R Z4877 u72 72),(R (R Z7842 u58 58) u118 118),(R Z1363 u31 31)⟩,⟨Z2191,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2191,Z2191⟩,⟨(R u127 Z3045 127),Z6434,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4172,(R (R Z7289 u58 58) u82 82),(R u15 Z732 15)⟩,⟨Z1525,Z5193,Z1525,Z1525⟩,⟨Z2381,(R (R Z5792 u38 38) u102 102),Z2381,Z2381⟩,⟨Z3226,(R Z6583 u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R (R Z6915 u82 82) u118 118),(R u1 Z43 1)⟩,⟨Z1038,Z4660,(R Z7623 u108 108),Z1038⟩,⟨Z1885,(R Z5339 u90 90),Z1885,Z1885⟩,⟨Z2652,Z6112,Z2652,Z2652⟩⟩,⟨⟨(R u15 Z309 15),Z3689,Z7112,(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),(R Z4809 u72 72),(R Z7730 u118 118),(R u24 Z1192 24)⟩,⟨Z2095,Z5472,Z2095,Z2095⟩,⟨(R u127 Z2852 127),Z6258,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z618,Z3876,(R (R Z7225 u82 82) u118 118),Z618⟩,⟨Z1398,(R Z4898 u72 72),Z1398,Z1398⟩,⟨Z2244,Z5610,Z2244,Z2244⟩,⟨(R Z3092 u58 58),Z6472,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u79 Z755 79),Z4296,(R Z7357 u108 108),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5222 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5808 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z6618,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3559,Z6983,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1075,Z4716,Z7649,Z1075⟩,⟨Z1978,(R (R Z5384 u38 38) u102 102),Z1978,Z1978⟩,⟨Z2685,Z6154,Z2685,Z2685⟩⟩,⟨⟨(R u1 Z426 1),Z3722,(R Z7144 u58 58),(R u1 Z426 1)⟩,⟨Z1248,(R (R (R Z4829 u38 38) u72 72) u102 102),(R (R Z7761 u108 108) u118 118),Z1248⟩,⟨Z2128,Z5491,Z2128,Z2128⟩,⟨(R u49 Z2926 49),Z6298,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z679,(R Z3992 u72 72),(R (R Z7247 u58 58) u82 82),Z679⟩,⟨(R Z1468 u31 31),Z5089,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2312,(R (R Z5676 u38 38) u102 102),Z2312,Z2312⟩,⟨(R u63 Z3125 63),Z6518,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4392 u90 90),(R Z7395 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1759 u102 102),Z5255,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2509 49),Z5840,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6660,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3613,Z7019,(R u1 Z199 1)⟩,⟨Z1093,(R Z4769 u72 72),(R Z7672 u58 58),Z1093⟩,⟨Z2028,Z5413,Z2028,Z2028⟩,⟨(R u49 Z2705 49),(R Z6186 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3765,(R Z7170 u118 118),(R Z481 u12 12)⟩,⟨Z1294,(R Z4861 u72 72),(R Z7803 u108 108),Z1294⟩,⟨Z2154,(R (R (R Z5512 u38 38) u90 90) u102 102),Z2154,Z2154⟩,⟨Z2994,(R Z6348 u58 58),Z2994,Z2994⟩⟩,⟨⟨Z713,(R Z4032 u72 72),(R (R Z7267 u82 82) u108 108),Z713⟩,⟨Z1500,Z5151,Z1500,Z1500⟩,⟨Z2347,Z5769,Z2347,Z2347⟩,⟨Z3175,(R Z6552 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z941,Z4488,(R Z7460 u58 58),Z941⟩,⟨Z1798,(R (R Z5284 u38 38) u102 102),Z1798,Z1798⟩,⟨(R u113 Z2533 113),(R Z6036 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,Z6690,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R Z6700 u58 58),(R u1 Z5 1)⟩,⟨Z952,(R (R Z4556 u38 38) u102 102),(R (R Z7481 u108 108) u118 118),Z952⟩,⟨Z1814,Z5295,Z1814,Z1814⟩,⟨(R u113 Z2540 113),Z6052,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R (R Z7029 u108 108) u118 118),(R u65 Z221 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z4776 u72 72),(R Z7679 u108 108),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2037,(R Z5421 u90 90),Z2037,Z2037⟩,⟨(R u49 Z2719 49),(R Z6196 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3793,(R Z7177 u82 82),(R u76 Z486 76)⟩,⟨Z1305,(R Z4866 u72 72),Z7819,Z1305⟩,⟨Z2171,(R Z5529 u90 90),Z2171,Z2171⟩,⟨Z3012,Z6410,Z3012,Z3012⟩⟩,⟨⟨Z718,(R Z4044 u72 72),(R (R Z7277 u58 58) u82 82),Z718⟩,⟨Z1506,(R (R Z5160 u38 38) u102 102),Z1506,Z1506⟩,⟨Z2354,Z5776,Z2354,Z2354⟩,⟨Z3201,Z6560,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3420,(R Z6902 u82 82),(R u65 Z27 65)⟩,⟨(R u24 Z983 24),(R (R Z4616 u38 38) u102 102),Z7598,(R u24 Z983 24)⟩,⟨Z1845,Z5315,Z1845,Z1845⟩,⟨(R u113 Z2621 113),Z6092,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z281,Z3663,Z7073,Z281⟩,⟨(R Z1176 u88 88),(R Z4797 u72 72),(R Z7707 u108 108),(R Z1176 u88 88)⟩,⟨(R Z2077 u102 102),Z5448,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u63 Z2815 63),(R (R Z6231 u58 58) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3859,(R Z7196 u82 82),(R u79 Z550 79)⟩,⟨Z1376,(R Z4882 u72 72),(R (R (R Z7848 u58 58) u108 108) u118 118),Z1376⟩,⟨Z2210,(R Z5563 u90 90),Z2210,Z2210⟩,⟨(R u127 Z3057 127),(R Z6444 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4216,(R Z7305 u118 118),(R u79 Z744 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5199 u38 38) u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2393,(R (R Z5797 u38 38) u102 102),Z2393,Z2393⟩,⟨(R u63 Z3233 63),(R Z6594 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3496,(R Z6930 u118 118),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1052,Z4680,(R (R Z7632 u58 58) u118 118),Z1052⟩,⟨(R Z1894 u38 38),Z5360,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2667,Z6126,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z341 79),Z3696,(R Z7123 u108 108),(R u79 Z341 79)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z4814 u72 72) u90 90),(R Z7740 u58 58),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2108,(R (R Z5477 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u24 Z2875 24),Z6270,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z645 79),Z3882,(R Z7231 u82 82),(R u79 Z645 79)⟩,⟨(R u32 Z1412 32),(R Z4903 u72 72),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2253,(R (R Z5620 u38 38) u102 102),Z2253,Z2253⟩,⟨(R Z3097 u58 58),(R Z6488 u118 118),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z762 15),Z4329,Z7374,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5229 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2454,(R (R Z5813 u38 38) u102 102),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z6628 u58 58),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,Z6993,(R u65 Z129 65)⟩,⟨(R u24 Z1080 24),(R Z4755 u72 72),Z7657,(R u24 Z1080 24)⟩,⟨Z2002,(R (R Z5389 u38 38) u102 102),Z2002,Z2002⟩,⟨Z2691,(R Z6164 u118 118),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z441 65),Z3735,(R Z7156 u118 118),(R u65 Z441 65)⟩,⟨Z1277,(R Z4836 u72 72),(R Z7775 u58 58),Z1277⟩,⟨Z2135,Z5497,Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z6320,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z690,(R Z4002 u72 72),(R (R Z7252 u82 82) u108 108),Z690⟩,⟨Z1480,Z5099,Z1480,Z1480⟩,⟨Z2326,Z5704,Z2326,Z2326⟩,⟨(R u63 Z3139 63),(R Z6530 u58 58),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z886,(R Z4420 u90 90),Z7428,Z886⟩,⟨Z1765,Z5273,Z1765,Z1765⟩,⟨(R u49 Z2518 49),Z5853,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6672 u58 58),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R Z6707 u58 58),(R u1 Z9 1)⟩,⟨Z965,Z4578,Z7569,Z965⟩,⟨Z1819,Z5300,Z1819,Z1819⟩,⟨(R u49 Z2545 49),Z6062,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R Z7037 u82 82),(R u65 Z232 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z4782 u72 72),(R (R Z7687 u58 58) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2047,(R Z5425 u90 90),Z2047,Z2047⟩,⟨(R u113 Z2744 113),(R Z6204 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z498 76),Z3799,(R Z7181 u82 82),(R u76 Z498 76)⟩,⟨Z1341,(R (R (R Z4870 u38 38) u72 72) u102 102),(R Z7831 u58 58),Z1341⟩,⟨Z2181,(R Z5545 u90 90),Z2181,Z2181⟩,⟨(R Z3016 u90 90),Z6420,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z722,(R Z4136 u90 90),(R (R Z7281 u82 82) u118 118),Z722⟩,⟨(R u32 Z1512 32),(R (R Z5164 u38 38) u102 102),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2361,Z5781,Z2361,Z2361⟩,⟨Z3213,(R Z6567 u58 58),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R Z6908 u82 82),(R u65 Z31 65)⟩,⟨Z1005,Z4636,(R Z7611 u58 58),Z1005⟩,⟨(R u68 Z1854 68),Z5324,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2632 113),(R Z6099 u58 58),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3670,Z7098,(R (R Z296 u72 72) u102 102)⟩,⟨Z1181,(R Z4801 u72 72),(R Z7718 u108 108),Z1181⟩,⟨(R Z2081 u72 72),(R (R Z5464 u38 38) u102 102),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u127 Z2837 127),Z6244,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3863,(R (R Z7200 u82 82) u118 118),(R u79 Z557 79)⟩,⟨Z1389,(R Z4887 u72 72),Z1389,Z1389⟩,⟨Z2230,(R Z5573 u90 90),Z2230,Z2230⟩,⟨Z3068,Z6452,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z748 79),Z4240,(R Z7338 u108 108),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5206,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2398 u102 102),(R (R Z5801 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3238 63),(R Z6600 u58 58),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R Z6970 u58 58),Z88⟩,⟨Z1063,Z4692,Z7640,Z1063⟩,⟨Z1912,Z5375,Z1912,Z1912⟩,⟨Z2671,Z6136,Z2671,Z2671⟩⟩,⟨⟨(R Z349 u72 72),Z3703,(R Z7132 u108 108),(R Z349 u72 72)⟩,⟨(R u24 Z1201 24),(R (R Z4819 u72 72) u90 90),(R Z7752 u118 118),(R u24 Z1201 24)⟩,⟨Z2113,Z5482,Z2113,Z2113⟩,⟨(R Z2906 u118 118),Z6280,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z3886,(R Z7235 u82 82),(R u79 Z656 79)⟩,⟨(R u76 Z1430 76),Z5069,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2264 u12 12),(R (R Z5624 u38 38) u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3118 u108 108),Z6496,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4348,(R Z7381 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1726,Z5237,Z1726,Z1726⟩,⟨Z2478,Z5817,Z2478,Z2478⟩,⟨(R u127 Z3261 127),Z6638,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3585,Z6998,(R u76 (R u68 Z181 68) 76)⟩,⟨Z1086,(R Z4760 u72 72),(R Z7662 u108 108),Z1086⟩,⟨Z2010,Z5400,Z2010,Z2010⟩,⟨Z2695,(R Z6170 u82 82),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z450 65),Z3758,(R Z7161 u118 118),(R u65 Z450 65)⟩,⟨(R Z1285 u90 90),(R Z4841 u72 72),(R Z7780 u118 118),(R Z1285 u90 90)⟩,⟨Z2140,Z5503,Z2140,Z2140⟩,⟨(R u113 Z2952 113),Z6334,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z695,(R Z4018 u72 72),(R Z7257 u82 82),Z695⟩,⟨Z1492,(R Z5112 u90 90),Z1492,Z1492⟩,⟨Z2330,(R (R Z5756 u38 38) u102 102),Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6536,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z917,Z4444,Z7445,Z917⟩,⟨Z1773,(R (R Z5277 u38 38) u102 102),Z1773,Z1773⟩,⟨(R u113 Z2526 113),Z5858,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z6679 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,(R (R Z6712 u58 58) u118 118),(R u65 Z19 65)⟩,⟨Z970,(R (R Z4592 u38 38) u102 102),(R Z7577 u58 58),Z970⟩,⟨Z1824,Z5304,Z1824,Z1824⟩,⟨(R u113 Z2569 113),Z6072,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z244,Z3642,(R Z7047 u82 82),Z244⟩,⟨(R u24 Z1136 24),(R Z4786 u72 72),Z7694,(R u24 Z1136 24)⟩,⟨(R Z2051 u38 38),Z5436,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z6216 u82 82) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z525 15),Z3813,(R Z7185 u82 82),(R u15 Z525 15)⟩,⟨Z1350,(R (R (R Z4874 u38 38) u72 72) u102 102),(R (R Z7835 u108 108) u118 118),Z1350⟩,⟨(R Z2186 u108 108),(R (R (R Z5552 u38 38) u90 90) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3025 63),Z6428,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4156 u38 38) u102 102),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u15 Z728 15)⟩,⟨(R u32 Z1516 32),Z5178,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2377,(R (R Z5789 u38 38) u102 102),Z2377,Z2377⟩,⟨Z3222,Z6576,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R (R Z6912 u82 82) u108 108),(R u1 Z40 1)⟩,⟨Z1023,Z4649,(R Z7618 u108 108),Z1023⟩,⟨(R u68 Z1863 68),(R (R (R Z5331 u38 38) u90 90) u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2636 113),Z6106,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z300,Z3684,(R Z7106 u58 58),Z300⟩,⟨(R u24 Z1189 24),(R Z4806 u72 72),(R (R Z7725 u108 108) u118 118),(R u24 Z1189 24)⟩,⟨Z2086,Z5469,Z2086,Z2086⟩,⟨(R u127 Z2847 127),Z6252,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z3873,(R Z7220 u82 82),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1394,(R Z4893 u72 72),Z1394,Z1394⟩,⟨(R Z2240 u108 108),(R Z5583 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3088,Z6464,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z752 79),(R Z4260 u90 90),(R Z7348 u108 108),(R u79 Z752 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z5210,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5805 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6612 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3547,Z6976,(R Z113 u4 4)⟩,⟨Z1071,Z4708,Z7646,Z1071⟩,⟨(R Z1922 u102 102),Z5380,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2680,Z6148,Z2680,Z2680⟩⟩,⟨⟨Z406,Z3718,Z7137,Z406⟩,⟨Z1236,(R (R Z4823 u72 72) u90 90),(R Z7758 u58 58),Z1236⟩,⟨Z2121,Z5488,Z2121,Z2121⟩,⟨(R Z2910 u88 88),(R Z6288 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z660 79),(R Z3984 u72 72),(R (R Z7243 u82 82) u108 108),(R u79 Z660 79)⟩,⟨Z1452,Z5085,Z1452,Z1452⟩,⟨Z2301,Z5641,Z2301,Z2301⟩,⟨(R Z3122 u108 108),Z6512,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4364,(R Z7389 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1735 u38 38),Z5248,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2503 u108 108),Z5833,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3265 63),(R Z6652 u58 58),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3595,(R Z7007 u118 118),(R (R u68 Z190 68) u72 72)⟩,⟨(R u24 Z1090 24),(R Z4766 u72 72),Z7669,(R u24 Z1090 24)⟩,⟨Z2024,Z5406,Z2024,Z2024⟩,⟨Z2699,(R Z6176 u82 82),Z2699,Z2699⟩⟩,⟨⟨Z465,Z3762,(R (R Z7165 u108 108) u118 118),Z465⟩,⟨Z1290,(R Z4847 u72 72),(R Z7787 u108 108),Z1290⟩,⟨Z2147,Z5507,Z2147,Z2147⟩,⟨(R u113 Z2958 113),(R Z6342 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z707,(R Z4026 u72 72),(R Z7262 u82 82),Z707⟩,⟨Z1496,Z5135,Z1496,Z1496⟩,⟨Z2343,(R (R Z5760 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z6548,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z936,Z4458,(R Z7451 u118 118),Z936⟩,⟨Z1788,(R (R Z5281 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u113 Z2530 113),Z6030,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z6686 u58 58) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3403,Z6895,(R u65 Z23 65)⟩,⟨(R u24 Z975 24),(R (R Z4604 u38 38) u102 102),Z7588,(R u24 Z975 24)⟩,⟨Z1832,Z5310,Z1832,Z1832⟩,⟨Z2594,(R Z6084 u108 108),Z2594,Z2594⟩⟩,⟨⟨(R Z270 u38 38),Z3649,Z7058,(R Z270 u38 38)⟩,⟨Z1167,(R Z4792 u72 72),(R Z7700 u108 108),Z1167⟩,⟨Z2061,Z5441,Z2061,Z2061⟩,⟨(R Z2778 u38 38),(R Z6224 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3830,(R Z7191 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1364 u31 31),(R Z4878 u72 72),(R Z7843 u108 108),(R Z1364 u31 31)⟩,⟨Z2192,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2192,Z2192⟩,⟨(R u127 Z3049 127),Z6436,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4176,(R (R Z7290 u82 82) u118 118),(R u15 Z735 15)⟩,⟨Z1534,(R Z5194 u90 90),Z1534,Z1534⟩,⟨Z2384,(R (R Z5793 u38 38) u102 102),Z2384,Z2384⟩,⟨(R Z3227 u118 118),(R Z6584 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R (R Z6916 u58 58) u82 82),(R u1 Z44 1)⟩,⟨Z1045,Z4664,(R (R Z7626 u58 58) u108 108),Z1045⟩,⟨Z1886,(R (R Z5343 u38 38) u102 102),Z1886,Z1886⟩,⟨Z2658,Z6118,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z315 15),Z3690,(R Z7113 u108 108),(R u15 Z315 15)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z4810 u72 72),(R Z7731 u58 58),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2096,(R (R Z5473 u38 38) u102 102),Z2096,Z2096⟩,⟨Z2855,Z6260,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z619 15),Z3878,(R (R Z7226 u58 58) u82 82),(R u15 Z619 15)⟩,⟨(R u32 Z1399 32),(R Z4899 u72 72),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2245,Z5611,Z2245,Z2245⟩,⟨(R Z3093 u58 58),(R Z6474 u108 108),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u79 Z757 79),Z4302,Z7359,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5223 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5809 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z6620,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3560,Z6986,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,Z4720,(R Z7651 u58 58),Z1076⟩,⟨Z1983,(R (R Z5385 u38 38) u102 102),Z1983,Z1983⟩,⟨Z2686,Z6156,Z2686,Z2686⟩⟩,⟨⟨Z429,Z3724,Z7146,Z429⟩,⟨Z1256,(R Z4830 u72 72),(R (R Z7762 u58 58) u108 108),Z1256⟩,⟨Z2130,Z5492,Z2130,Z2130⟩,⟨(R u49 Z2927 49),Z6304,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z682,(R (R Z3994 u72 72) u90 90),(R Z7248 u82 82),Z682⟩,⟨(R Z1470 u31 31),Z5090,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2313,(R (R Z5677 u38 38) u102 102),Z2313,Z2313⟩,⟨(R u63 Z3126 63),Z6520,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4396 u90 90),(R Z7396 u58 58),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1760 u102 102),(R (R Z5268 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2510 49),Z5841,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z6664,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3614,(R Z7020 u118 118),(R u1 Z200 1)⟩,⟨Z1094,(R (R Z4770 u72 72) u90 90),(R Z7673 u108 108),Z1094⟩,⟨Z2029,Z5415,Z2029,Z2029⟩,⟨(R u49 Z2706 49),(R Z6188 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z482 u12 12),Z3767,(R Z7171 u58 58),(R Z482 u12 12)⟩,⟨Z1296,(R Z4862 u72 72),(R Z7807 u58 58),Z1296⟩,⟨Z2167,(R Z5514 u90 90),Z2167,Z2167⟩,⟨Z2997,Z6402,Z2997,Z2997⟩⟩,⟨⟨Z714,(R Z4034 u72 72),(R Z7269 u82 82),Z714⟩,⟨(R u32 Z1501 32),Z5153,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2348,Z5770,Z2348,Z2348⟩,⟨Z3177,Z6554,Z3177,Z3177⟩⟩,⟨⟨Z948,Z4492,Z7471,Z948⟩,⟨Z1799,Z5288,Z1799,Z1799⟩,⟨(R u113 Z2534 113),Z6040,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,Z6692,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R Z6702 u118 118),(R u1 Z6 1)⟩,⟨Z960,Z4564,(R (R Z7482 u58 58) u108 108),Z960⟩,⟨Z1815,Z5296,Z1815,Z1815⟩,⟨Z2541,Z6054,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z225 65),Z3620,(R (R Z7030 u58 58) u108 108),(R u65 Z225 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z4778 u72 72),(R (R Z7680 u108 108) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2038,(R (R (R Z5422 u38 38) u90 90) u102 102),Z2038,Z2038⟩,⟨(R u113 Z2738 113),(R Z6198 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u76 Z489 76),Z3794,(R Z7178 u82 82),(R u76 Z489 76)⟩,⟨(R Z1310 u58 58),(R Z4867 u72 72),(R Z7824 u108 108),(R Z1310 u58 58)⟩,⟨Z2172,(R Z5531 u90 90),Z2172,Z2172⟩,⟨(R Z3013 u90 90),Z6412,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z719,(R Z4046 u72 72),(R (R Z7278 u82 82) u108 108),Z719⟩,⟨Z1507,(R (R Z5161 u38 38) u102 102),Z1507,Z1507⟩,⟨Z2355,Z5777,Z2355,Z2355⟩,⟨(R Z3203 u58 58),(R Z6562 u118 118),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,(R Z6905 u82 82),(R u65 Z28 65)⟩,⟨Z985,(R (R Z4620 u38 38) u102 102),(R Z7600 u108 108),Z985⟩,⟨(R u68 Z1848 68),Z5317,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2622 113),(R Z6094 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z290,Z3665,Z7076,Z290⟩,⟨(R Z1177 u88 88),(R Z4798 u72 72),(R Z7713 u108 108),(R Z1177 u88 88)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5450,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u63 Z2823 63),(R (R Z6232 u58 58) u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3860,(R (R Z7197 u82 82) u108 108),(R u79 Z551 79)⟩,⟨Z1381,(R Z4883 u72 72),(R (R Z7852 u58 58) u118 118),Z1381⟩,⟨Z2212,(R Z5566 u90 90),Z2212,Z2212⟩,⟨(R u127 Z3061 127),(R Z6446 u58 58),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4220 u38 38) u102 102),Z7329,(R u79 Z745 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5200,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2395 u102 102),(R (R Z5798 u38 38) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3234 63),(R Z6596 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,Z6936,(R u65 Z66 65)⟩,⟨Z1053,Z4682,Z7633,Z1053⟩,⟨(R Z1896 u38 38),Z5361,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2668,Z6128,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z343 79),Z3697,(R Z7127 u58 58),(R u79 Z343 79)⟩,⟨(R u24 Z1198 24),(R (R Z4816 u72 72) u90 90),(R Z7743 u108 108),(R u24 Z1198 24)⟩,⟨Z2109,(R (R Z5478 u38 38) u102 102),Z2109,Z2109⟩,⟨(R u24 Z2878 24),Z6272,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z646 79),Z3883,(R Z7232 u82 82),(R u79 Z646 79)⟩,⟨(R Z1418 u12 12),Z5057,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2254,(R (R Z5621 u38 38) u102 102),Z2254,Z2254⟩,⟨Z3099,(R Z6491 u58 58),Z3099,Z3099⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4332,(R Z7378 u108 108),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5231 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2465,(R (R Z5814 u38 38) u102 102),Z2465,Z2465⟩,⟨(R u127 Z3258 127),Z6632,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z6994,(R u65 Z130 65)⟩,⟨Z1082,(R Z4756 u72 72),(R Z7659 u58 58),Z1082⟩,⟨Z2003,Z5393,Z2003,Z2003⟩,⟨Z2692,(R Z6166 u58 58),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R Z7157 u58 58),(R u65 Z446 65)⟩,⟨Z1280,(R Z4837 u72 72),(R Z7777 u108 108),Z1280⟩,⟨Z2136,Z5498,Z2136,Z2136⟩,⟨(R u113 Z2943 113),Z6328,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z691,(R Z4012 u72 72),(R Z7254 u82 82),Z691⟩,⟨Z1481,Z5101,Z1481,Z1481⟩,⟨Z2327,(R (R Z5753 u38 38) u102 102),Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z6532 u58 58),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z887,Z4432,(R Z7429 u108 108),Z887⟩,⟨Z1770,Z5274,Z1770,Z1770⟩,⟨(R u49 Z2520 49),Z5855,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6674 u108 108),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3375,(R Z6708 u58 58),(R u1 Z10 1)⟩,⟨Z966,Z4580,Z7571,Z966⟩,⟨Z1820,Z5301,Z1820,Z1820⟩,⟨(R u49 Z2547 49),Z6064,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R Z7038 u82 82),(R u65 Z237 65)⟩,⟨Z1129,(R Z4783 u72 72),Z7688,Z1129⟩,⟨Z2048,(R Z5427 u90 90),Z2048,Z2048⟩,⟨(R u113 Z2745 113),(R Z6208 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3800,(R Z7182 u82 82),(R u76 Z500 76)⟩,⟨Z1343,(R (R (R Z4871 u38 38) u72 72) u102 102),(R (R Z7832 u58 58) u118 118),Z1343⟩,⟨Z2182,(R Z5547 u90 90),Z2182,Z2182⟩,⟨(R Z3017 u90 90),Z6422,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z723,Z4140,(R (R Z7282 u58 58) u82 82),Z723⟩,⟨(R u32 Z1513 32),Z5170,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2364,Z5784,Z2364,Z2364⟩,⟨Z3215,(R Z6568 u58 58),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R Z6909 u82 82),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z4638,(R Z7613 u108 108),(R u68 Z1006 68)⟩,⟨Z1856,Z5325,Z1856,Z1856⟩,⟨(R u113 Z2633 113),(R Z6100 u58 58),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3680,Z7100,(R (R Z297 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z4803 u72 72),(R Z7722 u58 58),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5465,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u127 Z2840 127),Z6246,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z3864,(R (R Z7201 u58 58) u82 82),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1390,(R Z4890 u72 72),Z1390,Z1390⟩,⟨(R Z2236 u108 108),(R Z5574 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,Z6454,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z749 79),Z4242,Z7340,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5207,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2399 u102 102),(R (R Z5802 u38 38) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3239 63),Z6604,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3524,Z6972,(R u1 Z101 1)⟩,⟨Z1064,Z4696,(R Z7642 u58 58),Z1064⟩,⟨(R Z1918 u102 102),Z5376,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2673,Z6138,Z2673,Z2673⟩⟩,⟨⟨(R u24 Z356 24),Z3704,Z7133,(R u24 Z356 24)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z4820 u72 72) u90 90),(R Z7754 u108 108),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2115,Z5484,Z2115,Z2115⟩,⟨(R (R Z2907 u88 88) u118 118),Z6282,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z3910,(R (R Z7236 u82 82) u118 118),(R u79 Z657 79)⟩,⟨(R u76 Z1440 76),Z5070,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2266 u12 12),Z5636,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3119,Z6498,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z788 79),Z4353,(R Z7383 u108 108),(R u79 Z788 79)⟩,⟨Z1727,(R (R Z5238 u38 38) u102 102),Z1727,Z1727⟩,⟨Z2479,Z5823,Z2479,Z2479⟩,⟨(R u127 Z3262 127),Z6640,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3589,(R Z6999 u118 118),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u24 Z1087 24),(R Z4762 u72 72),(R Z7666 u58 58),(R u24 Z1087 24)⟩,⟨Z2013,Z5401,Z2013,Z2013⟩,⟨Z2696,(R Z6171 u82 82),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z452 65),Z3759,(R Z7162 u58 58),(R u65 Z452 65)⟩,⟨(R Z1286 u90 90),(R Z4843 u72 72),(R Z7781 u58 58),(R Z1286 u90 90)⟩,⟨Z2141,Z5504,Z2141,Z2141⟩,⟨(R u113 Z2953 113),Z6336,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z702,(R Z4020 u72 72),(R Z7258 u82 82),Z702⟩,⟨Z1493,(R Z5114 u90 90),Z1493,Z1493⟩,⟨Z2339,(R (R Z5757 u38 38) u102 102),Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z6538,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z922,Z4448,Z7446,Z922⟩,⟨Z1774,(R (R Z5278 u38 38) u102 102),Z1774,Z1774⟩,⟨(R u113 Z2527 113),Z5859,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z6680 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,(R Z6884 u82 82),(R u65 Z20 65)⟩,⟨(R u24 Z971 24),(R (R Z4593 u38 38) u102 102),Z7581,(R u24 Z971 24)⟩,⟨Z1826,Z5307,Z1826,Z1826⟩,⟨(R u113 Z2570 113),Z6078,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z247,Z3644,(R (R Z7048 u82 82) u108 108),Z247⟩,⟨Z1141,(R Z4789 u72 72),(R Z7696 u58 58),Z1141⟩,⟨(R Z2052 u38 38),Z5437,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2775,(R Z6218 u82 82),Z2775,Z2775⟩⟩,⟨⟨(R u15 Z529 15),Z3816,(R (R Z7186 u82 82) u118 118),(R u15 Z529 15)⟩,⟨Z1355,(R (R (R Z4875 u38 38) u72 72) u102 102),(R (R Z7836 u58 58) u108 108),Z1355⟩,⟨(R Z2188 u108 108),(R (R (R Z5553 u38 38) u90 90) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3037 63),(R Z6430 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4164,(R (R (R Z7286 u58 58) u82 82) u108 108),(R u15 Z730 15)⟩,⟨Z1518,Z5179,Z1518,Z1518⟩,⟨Z2378,(R (R Z5790 u38 38) u102 102),Z2378,Z2378⟩,⟨(R Z3224 u118 118),Z6580,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R Z6913 u82 82),(R u1 Z41 1)⟩,⟨Z1025,Z4652,Z7619,Z1025⟩,⟨(R Z1865 u108 108),(R Z5333 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2645,Z6108,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z305 15),Z3686,Z7108,(R u15 Z305 15)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z4807 u72 72),(R (R Z7726 u58 58) u108 108),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2089,Z5470,Z2089,Z2089⟩,⟨(R u127 Z2849 127),Z6254,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z3874,(R Z7221 u82 82),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u32 Z1395 32),(R Z4894 u72 72),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2241,(R Z5585 u90 90),Z2241,Z2241⟩,⟨Z3089,Z6466,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4280 u38 38) u102 102),Z7350,(R u79 Z753 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5213 u38 38) u102 102),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5806 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z6614,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3553,(R Z6977 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1072,Z4710,(R Z7647 u108 108),Z1072⟩,⟨Z1923,(R (R Z5382 u38 38) u102 102),Z1923,Z1923⟩,⟨Z2682,(R Z6150 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z414 1),Z3719,(R Z7140 u108 108),(R u1 Z414 1)⟩,⟨Z1241,(R (R Z4824 u72 72) u90 90),(R Z7759 u108 108),Z1241⟩,⟨Z2122,Z5489,Z2122,Z2122⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6290 u58 58),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z669,(R Z3986 u72 72),(R Z7245 u82 82),Z669⟩,⟨Z1464,Z5087,Z1464,Z1464⟩,⟨Z2303,Z5665,Z2303,Z2303⟩,⟨(R Z3123 u108 108),(R Z6514 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4384 u90 90),(R (R Z7390 u108 108) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1736,(R (R Z5249 u38 38) u102 102),Z1736,Z1736⟩,⟨Z2504,Z5838,Z2504,Z2504⟩,⟨(R u63 Z3266 63),(R Z6654 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z194,Z3596,(R Z7008 u58 58),Z194⟩,⟨(R u24 Z1091 24),(R Z4767 u72 72),Z7670,(R u24 Z1091 24)⟩,⟨Z2025,Z5409,Z2025,Z2025⟩,⟨Z2700,(R Z6182 u82 82),Z2700,Z2700⟩⟩,⟨⟨Z478,Z3763,(R (R Z7166 u58 58) u108 108),Z478⟩,⟨Z1291,(R (R (R Z4859 u38 38) u72 72) u102 102),(R Z7788 u108 108),Z1291⟩,⟨Z2149,Z5508,Z2149,Z2149⟩,⟨Z2961,(R Z6344 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z711,(R Z4028 u72 72),(R (R Z7263 u82 82) u118 118),Z711⟩,⟨Z1497,Z5137,Z1497,Z1497⟩,⟨Z2344,Z5762,Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R Z6550 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z937,Z4468,Z7454,Z937⟩,⟨Z1789,(R (R Z5282 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2531 113),Z6032,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R (R Z6687 u58 58) u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R Z6899 u118 118),(R u65 Z24 65)⟩,⟨(R u24 Z977 24),(R (R Z4606 u38 38) u102 102),Z7590,(R u24 Z977 24)⟩,⟨Z1835,Z5311,Z1835,Z1835⟩,⟨(R u49 Z2597 49),Z6086,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3652,(R Z7063 u108 108),(R Z271 u38 38)⟩,⟨Z1168,(R Z4793 u72 72),Z7702,Z1168⟩,⟨Z2062,Z5442,Z2062,Z2062⟩,⟨(R Z2779 u38 38),(R (R Z6226 u82 82) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3854,(R Z7192 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1366 u31 31),(R Z4879 u72 72),(R (R Z7845 u58 58) u108 108),(R Z1366 u31 31)⟩,⟨Z2193,(R (R (R Z5557 u38 38) u90 90) u102 102),Z2193,Z2193⟩,⟨(R u127 Z3050 127),Z6438,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4180,(R (R Z7291 u58 58) u82 82),(R (R u15 Z741 15) u31 31)⟩,⟨Z1535,Z5195,Z1535,Z1535⟩,⟨Z2386,(R (R Z5794 u38 38) u102 102),Z2386,Z2386⟩,⟨(R Z3228 u118 118),Z6588,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z6922,(R u1 Z45 1)⟩,⟨Z1046,Z4668,(R Z7629 u58 58),Z1046⟩,⟨Z1891,Z5349,Z1891,Z1891⟩,⟨Z2664,Z6120,Z2664,Z2664⟩⟩,⟨⟨(R u15 Z318 15),Z3691,(R Z7117 u58 58),(R u15 Z318 15)⟩,⟨(R u24 Z1194 24),(R Z4811 u72 72),Z7734,(R u24 Z1194 24)⟩,⟨Z2104,(R (R Z5474 u38 38) u102 102),Z2104,Z2104⟩,⟨Z2859,Z6264,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z621 15),Z3879,(R Z7227 u82 82),(R u15 Z621 15)⟩,⟨(R u32 Z1401 32),(R Z4900 u72 72),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2247,Z5615,Z2247,Z2247⟩,⟨(R Z3094 u58 58),(R Z6476 u108 108),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z758,Z4304,(R Z7360 u118 118),Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5225 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5810 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6624 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R Z6987 u108 108),(R u65 Z126 65)⟩,⟨(R u24 Z1077 24),Z4722,Z7652,(R u24 Z1077 24)⟩,⟨Z1989,(R (R Z5386 u38 38) u102 102),Z1989,Z1989⟩,⟨Z2688,Z6158,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z434 65),Z3729,(R Z7147 u108 108),(R u65 Z434 65)⟩,⟨Z1259,(R Z4832 u72 72),(R Z7765 u58 58),Z1259⟩,⟨Z2131,Z5494,Z2131,Z2131⟩,⟨(R u49 Z2929 49),Z6310,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z683,(R (R Z3996 u72 72) u90 90),(R Z7249 u82 82),Z683⟩,⟨(R Z1471 u31 31),Z5092,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2315,(R (R Z5678 u38 38) u102 102),Z2315,Z2315⟩,⟨(R u63 Z3127 63),Z6524,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4400 u90 90),(R Z7422 u58 58),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1761 u102 102),Z5269,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2511 49),Z5843,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z6668 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3615,(R Z7021 u58 58),(R u1 Z201 1)⟩,⟨Z1095,(R Z4771 u72 72),Z7674,Z1095⟩,⟨Z2030,Z5416,Z2030,Z2030⟩,⟨(R u49 Z2707 49),(R Z6190 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3771,(R (R Z7172 u58 58) u118 118),(R Z483 u12 12)⟩,⟨Z1299,(R Z4863 u72 72),(R Z7808 u108 108),Z1299⟩,⟨Z2168,(R (R (R Z5523 u38 38) u90 90) u102 102),Z2168,Z2168⟩,⟨Z3002,Z6404,Z3002,Z3002⟩⟩,⟨⟨Z715,(R Z4036 u72 72),(R (R Z7273 u82 82) u108 108),Z715⟩,⟨(R u32 Z1502 32),(R (R Z5157 u38 38) u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2349,Z5772,Z2349,Z2349⟩,⟨Z3192,Z6556,Z3192,Z3192⟩⟩,⟨⟨Z949,Z4500,(R Z7472 u118 118),Z949⟩,⟨Z1808,Z5289,Z1808,Z1808⟩,⟨(R u113 Z2535 113),Z6042,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3323,(R Z6694 u118 118),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35190 ok35190)
