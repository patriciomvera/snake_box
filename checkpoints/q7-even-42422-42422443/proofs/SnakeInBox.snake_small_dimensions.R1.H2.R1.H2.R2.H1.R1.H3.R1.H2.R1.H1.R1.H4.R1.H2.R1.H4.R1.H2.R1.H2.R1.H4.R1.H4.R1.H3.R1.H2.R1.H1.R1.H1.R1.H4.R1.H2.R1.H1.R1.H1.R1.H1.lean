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
private def s29259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 102816082665643) (lf 138554572243056) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410819158163) (lf 990906280049344592) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 1098987172675502130) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946263557) (lf 138549740404776) (lf 1946263557) (lf 1946263557)) (node (lf 133602945163411) (lf 1004413777510744084) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033349713947) (lf 1098976175008923660) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 1099005865581412420) (lf 2072701) (lf 2072701))) (node (node (lf 1515671) (lf 109962840309806) (lf 1515671) (lf 1515671)) (node (lf 8389107741) (lf 122606687289382) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 1099005862360186900) (lf 876647) (lf 876647)) (lf 3293453)) (node (node (lf 1564815) (lf 136353267253326) (lf 1564815) (lf 1564815)) (node (lf 1486246157188972619) (lf 105015709368376) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8855486620552901755048) (lf 8560090982201348735014) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342667))) (node (node (node (lf 2483134469) (lf 100066027552796) (lf 2483134469) (lf 2483134469)) (node (lf 3020251149) (lf 9298167937122211463254) (lf 3020251149) (lf 3020251149)) (node (lf 46734814781461) (lf 127550328922200) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 7305793459875714990136) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 7896161319033439420456) (lf 13892706443) (lf 13892706443)) (node (lf 4093943829) (lf 747687704472633380) (lf 4093943829) (lf 4093943829)) (node (lf 53332555817045) (lf 936825695555420172) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513900345000124) (lf 127550597431384) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111123) (lf 1490998) (lf 14698111123) (lf 14698111123)) (node (lf 1459212463588810756) (lf 1004413778987139114) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 7315693605) (lf 7231889378995314442276) (lf 7315693605) (lf 7315693605)) (lf 3195173)) (node (node (lf 1026915284316102788) (lf 131956428636256) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 100949364644900102929432590) (lf 1044957721713770556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 7453367402570055188518) (lf 68727060930605) (lf 68727060930605)) (lf 3539287))) (node (node (node (lf 4764852231) (lf 113260167282716) (lf 4764852231) (lf 4764852231)) (node (lf 103915460059277) (lf 860288693293219852) (lf 103915460059277) (lf 103915460059277)) (node (lf 990909030104334484) (lf 134155988697183) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13872528070710259417176) (lf 1044936275868319800) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12013723795) (lf 95669054717996) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1004418176631062564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218709) (lf 747678909252026388) (lf 139103322218709) (lf 139103322218709)) (lf 2056383)) (node (node (lf 103914654638221) (lf 117660227125306) (lf 103914654638221) (lf 103914654638221)) (node (lf 113812943986823) (lf 846774592856358962) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 1098981674177757220) (lf 15638257863) (lf 15638257863)) (lf 3391797)) (node (node (lf 127005875314855) (lf 8855401035659521736776) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465225) (lf 122608700719172) (lf 5436465225) (lf 5436465225)) (node (lf 16040943791) (lf 134151559381030) (lf 16040943791) (lf 16040943791)) (lf 3195235))) (node (node (node (lf 1646761) (lf 95668786282536) (lf 1646761) (lf 1646761)) (node (lf 1071961176664260774) (lf 860277698713649172) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106603593) (lf 7674584201973245181964) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615723) (lf 1098999267974676540) (lf 8389615723) (lf 8389615723))) (node (node (lf 14295408773) (lf 119858310889516) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550600218) (lf 860288695038050342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 7748479269057321205780) (lf 1827031) (lf 1827031)) (lf 17249050849)) (node (node (lf 778267) (lf 131954818023496) (lf 778267) (lf 778267)) (node (lf 57729796874309) (lf 122607492759602) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 1098992669294198820) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195205)) (node (node (lf 57728185999397) (lf 119860995244116) (lf 57728185999397) (lf 57728185999397)) (node (lf 1080987069898670280) (lf 134155385487430) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507124957392) (lf 93465736839210) (lf 132507124957392) (lf 132507124957392)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 129205167038635) (lf 8265105228598277226574) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361344659) (lf 134155385569360) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 1098993769745367090) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 774704907278172292) (lf 8265042157312772997160) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133053122240658) (lf 122605479329812) (lf 133053122240658) (lf 133053122240658)) (node (lf 138003542139091) (lf 1098979473543856140) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 1098992671575900230) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101165808402580) (lf 117659421818926) (lf 101165808402580) (lf 101165808402580)) (node (lf 103916332482716) (lf 1044957720237375526) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892581) (lf 6936723459416915230756) (lf 1892581) (lf 1892581)) (lf 3178773)) (node (node (lf 6509830173) (lf 131955623329876) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 134155385372728) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 7305739406784581795878) (lf 1925227) (lf 1925227)) (lf 3490127))) (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 122606687084582) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995510293) (lf 16376127576) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 891813887195267128) (lf 16712130791) (lf 16712130791))) (node (node (lf 927837190347636870) (lf 8043744278822639026216) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1387141674337337364) (lf 860285396368900132) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 51133398294557) (lf 134149814714380) (lf 51133398294557) (lf 51133398294557)) (lf 1056887)) (node (node (lf 8043618171440365453450) (lf 119858981978166) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125358554284229) (lf 990896932791222314) (lf 125358554284229) (lf 125358554284229)) (node (lf 15638241445) (lf 8560054952304818077732) (lf 15638241445) (lf 15638241445)) (lf 3162407)) (node (node (lf 30239724216359) (lf 138554572243056) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967751) (lf 891820491177246788) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314407980) (lf 882796793678037030) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293529))) (node (node (node (lf 1237127) (lf 123155772080156) (lf 1237127) (lf 1237127)) (node (lf 95119165653132) (lf 1004410478438940684) (lf 95119165653132) (lf 95119165653132)) (node (lf 48934106587207) (lf 16376389740) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 882808886963765308) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161436819) (lf 109962706092076) (lf 14161436819) (lf 14161436819)) (node (lf 8120639543) (lf 1004423674189283364) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232520916) (lf 765693307761541140) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1958111)) (node (node (lf 121506572181645) (lf 138550948364346) (lf 121506572181645) (lf 121506572181645)) (node (lf 963883583378350214) (lf 891817741525762098) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16577781959) (lf 882795692824231972) (lf 16577781959) (lf 16577781959)) (lf 3408183)) (node (node (lf 1035927981531660455) (lf 9150566955237920948296) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 62128917192777) (lf 1004413780866187334) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 1098976177022189610) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342691))) (node (node (node (lf 5033271307) (lf 9150368779262130241576) (lf 5033271307) (lf 5033271307)) (node (lf 385065) (lf 860280997248581652) (lf 385065) (lf 385065)) (node (lf 66526426882121) (lf 8560027917512914272268) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255266875) (lf 7674737355146901635140) (lf 8255266875) (lf 8255266875))) (node (node (lf 3691175943) (lf 7896161321232462676012) (lf 3691175943) (lf 3691175943)) (node (lf 138001260109979) (lf 846767995786592294) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537232) (lf 846758101054357524) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162371)) (node (node (lf 1319067) (lf 1736788) (lf 1319067) (lf 1319067)) (node (lf 114912455614661) (lf 1004406083345154104) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404841) (lf 1044925280483475492) (lf 132506789404841) (lf 132506789404841)) (lf 3342661)) (node (node (lf 12416524455) (lf 123159664394326) (lf 12416524455) (lf 12416524455)) (node (lf 63228026200147) (lf 122609103208522) (lf 63228026200147) (lf 63228026200147)) (node (lf 1990771) (lf 7674674294856513683506) (lf 1990771) (lf 1990771)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 7379454319987958022172) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 8265105231896812109908) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1089990970819895442) (lf 1044957723190165586) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9298276040563618513108) (lf 1099005864373452850) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 94568470126724) (lf 113260972589096) (lf 94568470126724) (lf 94568470126724)) (node (lf 3825623077) (lf 1044957719029415956) (lf 3825623077) (lf 3825623077)) (node (lf 120410684874907) (lf 8560136003903971360780) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 936859780415881290) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107144219) (lf 136351119769646) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 134155385225254) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 7674593222366639472676) (lf 1990887) (lf 1990887)) (lf 3375389)) (node (node (lf 1843361) (lf 123159664394326) (lf 1843361) (lf 1843361)) (node (lf 128656686538890) (lf 1004411581171810364) (lf 128656686538890) (lf 128656686538890)) (node (lf 7315742763) (lf 828753598149492774) (lf 7315742763) (lf 7315742763)) (lf 3260753))) (node (node (node (lf 1613957) (lf 117658213859356) (lf 1613957) (lf 1613957)) (node (lf 4094009357) (lf 1004384090159480844) (lf 4094009357) (lf 4094009357)) (node (lf 134704470319301) (lf 1044957723861254236) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 8560226100085774745656) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 9298122875837170237480) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 860290893927120932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 7674584206371291693076) (lf 68725987057693) (lf 68725987057693)) (lf 2105595)) (node (node (lf 51131384569877) (lf 138550679928886) (lf 51131384569877) (lf 51131384569877)) (node (lf 125358554259588) (lf 105014769844266) (lf 125358554259588) (lf 125358554259588)) (node (lf 1099005867796758692) (lf 6936804524210208047140) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3162411)) (node (node (lf 56628540137479) (lf 119860189937736) (lf 56628540137479) (lf 56628540137479)) (node (lf 113813078204559) (lf 1004418178778546244) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 8560199068592405823526) (lf 7584211023) (lf 7584211023)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 9150512887853136592924) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 122604942458892) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 666609717912698892) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 891816086218522684) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946329093) (lf 123156845821996) (lf 1946329093) (lf 1946329093)) (node (lf 16711622839) (lf 122606553235492) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232471708) (lf 6936804515414115024916) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2105473)) (node (node (lf 8117288054694580748428) (lf 8855419042361449857082) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646665) (lf 1004417078058942514) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7674737337554715590692) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 1384489) (lf 116562057658446) (lf 1384489) (lf 1384489)) (node (lf 12396716473473078771784) (lf 108864469663814) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129722695761) (lf 846770195682263082) (lf 62129722695761) (lf 62129722695761)) (lf 3260777))) (node (node (node (lf 11476770955) (lf 102265856147496) (lf 11476770955) (lf 11476770955)) (node (lf 925737) (lf 860288693830090772) (lf 925737) (lf 925737)) (node (lf 66526963769417) (lf 7231871351402665394188) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980599003) (lf 936856480538820676) (lf 16980599003) (lf 16980599003))) (node (node (lf 1499287) (lf 100067235512366) (lf 1499287) (lf 1499287)) (node (lf 9224227824150619963546) (lf 891817740720455718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471083827036192) (lf 1098989369685524500) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3227907)) (node (node (lf 1826977) (lf 1966192) (lf 1826977) (lf 1826977)) (node (lf 15638012103) (lf 1004413779926663224) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 1044925280752042020) (lf 132506789388457) (lf 132506789388457)) (lf 3293511)) (node (node (lf 128105521160357) (lf 123159932829786) (lf 128105521160357) (lf 128105521160357)) (node (lf 12470404365078758055954) (lf 1044957722653294666) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16577896691) (lf 846774592386596914) (lf 16577896691) (lf 16577896691)) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 9297933718055750565916) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422538) (lf 8265123247394833252438) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 48933972369477) (lf 134155385585746) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135041812513980628) (lf 846777890921480248) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5301723147) (lf 123156577386536) (lf 5301723147) (lf 5301723147)) (node (lf 3422855189) (lf 134150351478804) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029675162) (lf 882782498684698636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 1099005866386718800) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 8855446057362144362542) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 1004406082405629994) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 8560036937906308562980) (lf 7315726437) (lf 7315726437)) (lf 3359007)) (node (node (lf 95119098552453) (lf 123159932829786) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535523139655) (lf 122608163684412) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 846767995316830246) (lf 16846250187) (lf 16846250187)) (lf 3277139))) (node (node (node (lf 11074183301) (lf 136349911810076) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 1004393985764278284) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330671253) (lf 134155385667676) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 990893079266000952) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 9150666016837537234984) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1004411579561197604) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 6936723450620822208532) (lf 123709890977949) (lf 123709890977949)) (lf 2105535)) (node (node (lf 86322065875085) (lf 109963645616186) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854519879) (lf 134155385258026) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7047274535) (lf 8560118002699601379364) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 100617059377319) (lf 138551887888456) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 1044942878508122180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 1098992669428416550) (lf 16175194343) (lf 16175194343)) (lf 3490145))) (node (node (node (lf 1384583) (lf 94569274638376) (lf 1384583) (lf 1384583)) (node (lf 96218744414351) (lf 122604942622732) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951382) (lf 6789140486433576091660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 936852083834486844) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14295408787) (lf 8265042159511796252716) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 860280998456541222) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 7231970434992514236436) (lf 778327) (lf 778327)) (lf 8658034785)) (node (node (lf 8117414157133615890572) (lf 116561655005256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933703852103) (lf 1004423675128807474) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500509225) (lf 8560199067492894195748) (lf 66527500509225) (lf 66527500509225)) (lf 3522875)) (node (node (lf 7046766631) (lf 131955220676686) (lf 7046766631) (lf 7046766631)) (node (lf 1080987069898670280) (lf 1044957722384859206) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074449) (lf 8560172049193664806954) (lf 132507192074449) (lf 132507192074449)) (lf 3195245))) (node (node (node (lf 13624369291) (lf 117659019165736) (lf 13624369291) (lf 13624369291)) (node (lf 3959840787) (lf 882810540257738772) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 1098969577939058700) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 1044942872669519940) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 102266258800686) (lf 12282159239) (lf 12282159239)) (node (lf 8389107771) (lf 936853736994242598) (lf 8389107771) (lf 8389107771)) (node (lf 9445746397716005126304) (lf 1098993767732101140) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3318163)) (node (node (lf 1826971) (lf 117661569302606) (lf 1826971) (lf 1826971)) (node (lf 15638077641) (lf 105015709204536) (lf 15638077641) (lf 15638077641)) (node (lf 132506789159081) (lf 7231889380094826070054) (lf 132506789159081) (lf 132506789159081)) (lf 3195211)) (node (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 134155385520202) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 882803389405626418) (lf 16577880275) (lf 16577880275)) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 96218878664843) (lf 138555109113976) (lf 96218878664843) (lf 96218878664843)) (node (lf 133604958691475) (lf 1004423677142073424) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028083) (lf 1098989371698790450) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887652997285959254020) (lf 7600959370658021179432) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133603213598867) (lf 1004417076045676564) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 6936804511016068513804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019293) (lf 134153572810820) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319061) (lf 1425454) (lf 1319061) (lf 1319061)) (node (lf 103916399599773) (lf 990896932522786854) (lf 103916399599773) (lf 103916399599773)) (node (lf 942183) (lf 134150351585300) (lf 942183) (lf 942183)) (lf 3326221)) (node (node (lf 1826959) (lf 138552290541646) (lf 1826959) (lf 1826959)) (node (lf 1486237360290619402) (lf 122607895412792) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9150634525732254580904) (lf 1098976176753754150) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359055))) (node (node (node (lf 4630618117) (lf 9297978754052024352796) (lf 4630618117) (lf 4630618117)) (node (lf 7315234859) (lf 9298276023513268551766) (lf 7315234859) (lf 7315234859)) (node (lf 51133264076869) (lf 127558314950744) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 882806687940509752) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 8265096200508301541416) (lf 11745222791) (lf 11745222791)) (node (lf 1387141674337452068) (lf 1004393987374891044) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 68725987057755) (lf 76973062422540) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606779068) (lf 134155988697176) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550627467) (lf 113261912113206) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259681832964) (lf 1004418177033715754) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 6778560549) (lf 7674611236765148987428) (lf 6778560549) (lf 6778560549)) (lf 3227941)) (node (node (lf 125355601207428) (lf 136354475212896) (lf 125355601207428) (lf 125355601207428)) (node (lf 100949364644899552838074382) (lf 122608163848252) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788193594314408036) (lf 7674728331454972461094) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178841))) (node (node (node (lf 4764917767) (lf 116558702215196) (lf 4764917767) (lf 4764917767)) (node (lf 103915460010125) (lf 1004403881369075724) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098995421161226388) (lf 134155989672040) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259417144) (lf 1099005864776106040) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 100067101294636) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 105014367027236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890928797) (lf 1098969578475929620) (lf 123709890928797) (lf 123709890928797)) (lf 2023663)) (node (node (lf 121506840682637) (lf 123157785346106) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023060679) (lf 1004406082942500914) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 7305793448880598712356) (lf 15638257831) (lf 15638257831)) (lf 3424565)) (node (node (lf 100617059360903) (lf 9150548940839411433544) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 134153573490756) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 1044926380263669798) (lf 16040911055) (lf 16040911055)) (lf 3228003))) (node (node (node (lf 109962438164612) (lf 7895990182247599030312) (lf 109962438164612) (lf 109962438164612)) (node (lf 1071961176664260750) (lf 1004392886789505044) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526426882133) (lf 7748371178268217606156) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615707) (lf 1044938474891575356) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848892909928580) (lf 123156845821996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648939) (lf 1004403883113906214) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 846758099712180244) (lf 1827023) (lf 1827023)) (lf 17249018097)) (node (node (lf 188431) (lf 136352864600136) (lf 188431) (lf 188431)) (node (lf 57730333745221) (lf 134153237839922) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205353373736) (lf 8560235096289913225252) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227973)) (node (node (lf 7046897705) (lf 123159530176596) (lf 7046897705) (lf 7046897705)) (node (lf 131956429430984) (lf 1004417079669555274) (lf 131956429430984) (lf 131956429430984)) (node (lf 140753663541456) (lf 1044928579286925354) (lf 140753663541456) (lf 140753663541456)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 102816082649227) (lf 8265123242996786741326) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970954121427) (lf 115461539430482) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028053) (lf 134152364687410) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85771370446980) (lf 8855337967672552390696) (lf 85771370446980) (lf 85771370446980)) (node (lf 133053390676114) (lf 990896931314827284) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510733439131) (lf 7231970430594467725324) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227553852) (lf 1044943972181147718) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1269787) (lf 119858445107246) (lf 1269787) (lf 1269787)) (node (lf 138551150198956) (lf 105014501408806) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925349) (lf 7231871364596804927524) (lf 1925349) (lf 1925349)) (lf 3227925)) (node (node (lf 794657) (lf 136353669906516) (lf 794657) (lf 794657)) (node (lf 120410416439435) (lf 882810542942093372) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449976939) (lf 7453313359374526644262) (lf 7449976939) (lf 7449976939)) (lf 3178833))) (node (node (node (lf 1155205) (lf 1277980) (lf 1155205) (lf 1155205)) (node (lf 4094009381) (lf 122607492390962) (lf 4094009381) (lf 4094009381)) (node (lf 121510330785989) (lf 16375341144) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 909828285704781880) (lf 16712130775) (lf 16712130775))) (node (node (lf 663565) (lf 8265105207707556298792) (lf 663565) (lf 663565)) (node (lf 1499191) (lf 1004400584444756004) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 6125057704176870785044) (lf 68725718605853) (lf 68725718605853)) (lf 1007735)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (node (lf 116561655931012) (lf 1004423674591936554) (lf 116561655931012) (lf 116561655931012)) (node (lf 16443547845) (lf 765702103854563364) (lf 16443547845) (lf 16443547845)) (lf 3211559)) (node (node (lf 30239724199943) (lf 138555109113976) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858267791) (lf 1004411581708681284) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944845590572) (lf 1098986072358551590) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359067))) (node (node (node (lf 1368199) (lf 131951865233436) (lf 1368199) (lf 1368199)) (node (lf 103365704237196) (lf 1004411577950584844) (lf 103365704237196) (lf 103365704237196)) (node (lf 103367511432038939215151174) (lf 6051198665889813790732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872528070709319761976) (lf 8560172059089269456956) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 7748434236364146507923) (lf 1409068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 1044940127917113380) (lf 66524279136297) (lf 66524279136297)) (node (lf 1008927827197329564) (lf 1098971777499217940) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1958079)) (node (node (lf 121508719730837) (lf 8265042167208377647162) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035941177416278150) (lf 1004411580500721714) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577781927) (lf 8560172045895129923620) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 1035923583082487942) (lf 9150593976835685220424) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6510223433) (lf 936857586962661446) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 828755795830571050) (lf 1974385) (lf 1974385)) (lf 3178857))) (node (node (node (lf 5033517067) (lf 100066832859176) (lf 5033517067) (lf 5033517067)) (node (lf 925743) (lf 1004396185324437524) (lf 925743) (lf 925743)) (node (lf 53332287332425) (lf 738667311950757900) (lf 53332287332425) (lf 53332287332425)) (node (lf 8255135803) (lf 891820484265033796) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 8265105209906579554348) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 1004406082137194534) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106389051217826615441096736) (lf 1098981673104015380) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3187075)) (node (node (lf 1319063) (lf 1753174) (lf 1319063) (lf 1319063)) (node (lf 13490512069) (lf 882810542673657912) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915945) (lf 90167201955876) (lf 136904835915945) (lf 136904835915945)) (lf 3162439)) (node (node (lf 128105521160359) (lf 131955757547606) (lf 128105521160359) (lf 128105521160359)) (node (lf 63228026216531) (lf 990902981514461258) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 828760193877082162) (lf 7986896979) (lf 7986896979)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (node (lf 1053944579064430763) (lf 8855401042256591503444) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1089990970954113170) (lf 122609640243282) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1135043461982863588) (lf 134152364851250) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 116559507521576) (lf 1171471) (lf 1171471)) (node (lf 3825623061) (lf 105013293449236) (lf 3825623061) (lf 3825623061)) (node (lf 138003407790235) (lf 846753703007846412) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245757) (lf 1044949469739286608) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959644179) (lf 138550143057966) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 860285396771553322) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 7748380198661611896868) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 1351717) (lf 131955757547606) (lf 1351717) (lf 1351717)) (node (lf 128657491845258) (lf 1004413780195098684) (lf 128657491845258) (lf 128657491845258)) (node (lf 7181262891) (lf 1098979475288686630) (lf 7181262891) (lf 7181262891)) (lf 3162451))) (node (node (node (lf 10000375941) (lf 119857237147676) (lf 10000375941) (lf 10000375941)) (node (lf 7315365933) (lf 860277698176778252) (lf 7315365933) (lf 7315365933)) (node (lf 117112149942421) (lf 120959097733212) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 936849884811231288) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 8855419032465845207080) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1004406082002976804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 8560027921910960783380) (lf 68725718556701) (lf 68725718556701)) (lf 2105591)) (node (node (lf 51131384569869) (lf 8265042165009354391606) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 122606955888682) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 7674674287159932289060) (lf 1892455) (lf 1892455)) (lf 3195179)) (node (node (lf 10847144912193109426215) (lf 123158724870216) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8781650092566125297862) (lf 107758515585092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 936839987864404006) (lf 7449927759) (lf 7449927759)) (lf 3408225))) (node (node (node (lf 11208417415) (lf 7896161312436369653788) (lf 11208417415) (lf 11208417415)) (node (lf 3154468903) (lf 1004423672578670604) (lf 3154468903) (lf 3154468903)) (node (lf 118211661586583) (lf 1098959682334261260) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 8560181066288524214332) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5704491029) (lf 136350985551916) (lf 5704491029) (lf 5704491029)) (node (lf 16711622825) (lf 134153237725220) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 7674674278363839266836) (lf 1826911) (lf 1826911)) (lf 8658067577)) (node (node (lf 8117414157133615939732) (lf 9150566947541339553850) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120453701) (lf 1004418177570586674) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642343) (lf 891802892078989348) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)) (node (node (lf 2751782949) (lf 117661569302606) (lf 2751782949) (lf 2751782949)) (node (lf 132505178595529) (lf 122608834773062) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194665) (lf 1098981674580410410) (lf 7584194665) (lf 7584194665)) (lf 3309929))) (node (node (node (lf 13624254603) (lf 109962437656616) (lf 13624254603) (lf 13624254603)) (node (lf 1369155862459154472) (lf 1004403881905946644) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 12691792317210438565960) (lf 747674509863337996) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16980598971) (lf 8560226106682844512324) (lf 16980598971) (lf 16980598971))) (node (node (lf 1761431) (lf 100067235512366) (lf 1761431) (lf 1761431)) (node (lf 9224227823600260169882) (lf 1004411579695415334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564942032) (lf 8560226080294565445652) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3252619)) (node (node (lf 1269911) (lf 2031736) (lf 1269911) (lf 1269911)) (node (lf 128107132035269) (lf 936853738202202168) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899561) (lf 1099005863433928740) (lf 136904835899561) (lf 136904835899561)) (lf 3375433)) (node (node (lf 15637749925) (lf 131956025983066) (lf 15637749925) (lf 15637749925)) (node (lf 12470512451469814947858) (lf 122609103372362) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16846332147) (lf 1098981675117281330) (lf 16846332147) (lf 16846332147)) (lf 3187075)))) (node (node (node (node (lf 80273610948740) (lf 95667980976156) (lf 80273610948740) (lf 80273610948740)) (node (lf 1417261) (lf 9150566962934502342742) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 120959097602136) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982748884) (lf 8560136028093227171896) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5301723143) (lf 131952670539816) (lf 5301723143) (lf 5301723143)) (node (lf 4094107685) (lf 134155385077780) (lf 4094107685) (lf 4094107685)) (node (lf 9224371956933029609626) (lf 8560172032700990390284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 134154378117200) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550643867) (lf 9150666020136072118318) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 882810541734133802) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 747687705345048612) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 125905692598437) (lf 131956025983066) (lf 125905692598437) (lf 125905692598437)) (node (lf 61028331806791) (lf 990896933999181884) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250155) (lf 8560136018197622521894) (lf 16846250155) (lf 16846250155)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 1004396184787566604) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206549) (lf 127556167499880) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528440295513) (lf 1044936275599753272) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10403094675) (lf 6715398563727063498796) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 909832139095752740) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 7231871355800711905300) (lf 139103053766869) (lf 139103053766869)) (lf 2056439)) (node (node (lf 103914386186381) (lf 1523770) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736546106405347334) (lf 860288695843356722) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6912794663) (lf 1098979475154468900) (lf 6912794663) (lf 6912794663)) (lf 3211569)) (node (node (lf 96218610196615) (lf 7896134315027861192776) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712209) (lf 1044942872669577284) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 990883183661350950) (lf 16175194319) (lf 16175194319)) (lf 3514795))) (node (node (node (lf 1646727) (lf 7895981175048344272936) (lf 1646727) (lf 1646727)) (node (lf 131403384971431) (lf 134153237528588) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553853078) (lf 6936714439023520940044) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410180968632) (lf 1044938474623008828) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 117108525670547) (lf 8855337969871575646252) (lf 117108525670547) (lf 117108525670547)) (node (lf 94902964506261946789871642) (lf 1004396186532397094) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 7305757411287486660628) (lf 778319) (lf 778319)) (lf 8657969249)) (node (node (lf 270363) (lf 117661166649416) (lf 270363) (lf 270363)) (node (lf 57729796874311) (lf 1044940128856637490) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820872) (lf 936838888352776228) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3350935)) (node (node (lf 57728185999399) (lf 136353267253326) (lf 57728185999399) (lf 57728185999399)) (node (lf 123159329751240) (lf 122608834936902) (lf 123159329751240) (lf 123159329751240)) (node (lf 141303419314385) (lf 882798992701292586) (lf 141303419314385) (lf 141303419314385)) (lf 3244397))) (node (node (node (lf 13624500363) (lf 123156577386536) (lf 13624500363) (lf 13624500363)) (node (lf 7718002739) (lf 1004410478975811604) (lf 7718002739) (lf 7718002739)) (node (lf 51133398278219) (lf 7231889365801174908940) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 134153572646980) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 8043618181331607306286) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 1004417077253636134) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564843680) (lf 134150351421460) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326211)) (node (node (lf 1237135) (lf 119860592590926) (lf 1237135) (lf 1237135)) (node (lf 1044949476249747652) (lf 122607895248952) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835670185) (lf 8560054953404329705510) (lf 136904835670185) (lf 136904835670185)) (lf 3244363)) (node (node (lf 10994736881380318609451) (lf 136354475212896) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 133605092925651) (lf 1004418179583852624) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 1098986073163857970) (lf 16577880243) (lf 16577880243)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 129204361732267) (lf 7896161339924160348238) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361377491) (lf 1044957723055947856) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320661) (lf 936846584934170674) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95118293049483) (lf 7822320299542938452008) (lf 95118293049483) (lf 95118293049483)) (node (lf 102266796662930) (lf 1004418175557320724) (lf 102266796662930) (lf 102266796662930)) (node (lf 104576584825608357357895706) (lf 7231952416195958210572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492573) (lf 936857580050448454) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1515669) (lf 113261375242286) (lf 1515669) (lf 1515669)) (node (lf 139100906021037) (lf 1004423674323501094) (lf 139100906021037) (lf 139100906021037)) (node (lf 942187) (lf 6272640672762163413028) (lf 942187) (lf 942187)) (lf 3375377)) (node (node (lf 8191210140627507527822) (lf 117661971955796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1486246156383641610) (lf 134153237889080) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 9150666052579047833768) (lf 6936804525309719674918) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440975))) (node (node (node (lf 2483200005) (lf 102265050841116) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 122605479125012) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133264076821) (lf 12818677848) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 8117450199120411656248) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 8855392010868080934952) (lf 13892706439) (lf 13892706439)) (node (lf 1387141674337452052) (lf 860280998322323492) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 53332555816989) (lf 1044912086612508684) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548161054572732) (lf 134155988729960) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698111115) (lf 116560447045686) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910847266820) (lf 105014769680426) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443580645) (lf 765702102512386084) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 125355869642884) (lf 138553498501216) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912858300615) (lf 134153237921852) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824881924623630630956) (lf 882796792335859750) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3211609))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (node (lf 846771849111306380) (lf 1004406080392364044) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653250196) (lf 16376127596) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710259286072) (lf 134152767504440) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013756563) (lf 102266124582956) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 122606553071652) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 6936741465019331723284) (lf 139103322218653) (lf 139103322218653)) (lf 2023647)) (node (node (lf 121508719763613) (lf 131953878499386) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023109831) (lf 882810542271004722) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 7453367401470543560740) (lf 16040911047) (lf 16040911047)) (lf 3522869)) (node (node (lf 127005875364007) (lf 9298122893429356281928) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223439) (lf 134153572704324) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 1099005863568146470) (lf 16040911023) (lf 16040911023)) (lf 3260771))) (node (node (node (lf 1138699) (lf 8264925063722461151272) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 860278798225293332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348809) (lf 738667310608580620) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615675) (lf 1099005865044541500) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 138550008840236) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 846767993639108646) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 8117414150532183326740) (lf 1843297) (lf 1843297)) (lf 17249018081)) (node (node (lf 778263) (lf 138551887888456) (lf 778263) (lf 778263)) (node (lf 57730333810761) (lf 134152364744754) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803303) (lf 1098993768805842980) (lf 136905372803303) (lf 136905372803303)) (lf 3260741)) (node (node (lf 101716168335525) (lf 138552693194836) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728595) (lf 1004418179181199434) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 1099005863836581930) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3424627)))) (node (node (node (node (lf 1161938600137375748) (lf 3539327) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 129205167055019) (lf 9150593980134220103758) (lf 129205167055019) (lf 129205167055019)) (node (lf 981902380739747986) (lf 122609640079442) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905641205973) (lf 1098999267303587890) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 94567463469188) (lf 9150485872852442087464) (lf 94567463469188) (lf 94567463469188)) (node (lf 1089973376620322962) (lf 1004423673115541524) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139083) (lf 7305757406889440149516) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227422780) (lf 134153706864710) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1946378259) (lf 123156980039726) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198940) (lf 122606687453222) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990885) (lf 7305658340891777351716) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 1319069) (lf 138552693194836) (lf 1319069) (lf 1319069)) (node (lf 128657491869899) (lf 1004410481660166204) (lf 128657491869899) (lf 128657491869899)) (node (lf 8255283307) (lf 828753596807315494) (lf 8255283307) (lf 8255283307)) (lf 3211601))) (node (node (node (lf 1220741) (lf 113260167282716) (lf 1220741) (lf 1220741)) (node (lf 3020201997) (lf 122609103093823) (lf 3020201997) (lf 3020201997)) (node (lf 134705007206611) (lf 16376389720) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130743) (lf 936849883469054008) (lf 16712130743) (lf 16712130743))) (node (node (lf 663585) (lf 8855401018067335692328) (lf 663585) (lf 663585)) (node (lf 31339772796967) (lf 860288694903832612) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 6272631656766815633428) (lf 68725987057749) (lf 68725987057749)) (lf 1007727)) (node (node (lf 33537050976269) (lf 131953610063926) (lf 33537050976269) (lf 33537050976269)) (node (lf 125357748953220) (lf 1044940128319766570) (lf 125357748953220) (lf 125357748953220)) (node (lf 16443547813) (lf 7674647265562168016932) (lf 16443547813) (lf 16443547813)) (lf 3227943)) (node (node (lf 56628540203047) (lf 113263120072776) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967695) (lf 909834889686761540) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314358828) (lf 891803991590617126) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3391835))) (node (node (node (lf 1630343) (lf 136349911810076) (lf 1630343) (lf 1630343)) (node (lf 846771849111306380) (lf 1004418175020449804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511432038939215151126) (lf 6936642381429482881036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554793) (lf 882808888305942588) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 1044957720103157796) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 7674647256766074994708) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1827007)) (node (node (lf 121508719730829) (lf 119859250413626) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575462789254) (lf 1004413779524010034) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15503777959) (lf 882795694166409252) (lf 15503777959) (lf 15503777959)) (lf 3506487)) (node (node (lf 1035927981128999046) (lf 9298167929425630068808) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7583965257) (lf 1004417079401119814) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 1098979475557122090) (lf 62129856946281) (lf 62129856946281)) (lf 3211625))) (node (node (node (lf 9597722763) (lf 102265856147496) (lf 9597722763) (lf 9597722763)) (node (lf 368681) (lf 860285395295158292) (lf 368681) (lf 368681)) (node (lf 66526963769429) (lf 1098968478427414540) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599027) (lf 8560181070686570725444) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237139) (lf 9150548925446248644652) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029098) (lf 882810541465698342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 1098986071150592020) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3195139)) (node (node (lf 1319055) (lf 1785946) (lf 1319055) (lf 1319055)) (node (lf 128107132035271) (lf 1004410481391730744) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803301) (lf 134151425163300) (lf 136905372803301) (lf 136905372803301)) (lf 3211591)) (node (node (lf 15637749927) (lf 136353804124246) (lf 15637749927) (lf 15637749927)) (node (lf 50033618214931) (lf 1004423676739420234) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 1098979476093993010) (lf 7718199347) (lf 7718199347)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 94568469331996) (lf 1138823) (lf 1138823)) (node (lf 1053937981860438154) (lf 8265123246295321624660) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1744981) (lf 134154513014866) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 7231970454783723536440) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 385039) (lf 117659019165736) (lf 385039) (lf 385039)) (node (lf 4094058533) (lf 122605479493652) (lf 4094058533) (lf 4094058533)) (node (lf 9224371956933029675210) (lf 7453367388276404027404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067049149) (lf 114356457766992) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389979) (lf 9150512897748741242926) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 1004400584847409194) (lf 516143) (lf 516143)) (node (lf 133056612319460) (lf 747687704002871332) (lf 133056612319460) (lf 133056612319460)) (lf 3490077)) (node (node (lf 3020234789) (lf 136353804124246) (lf 3020234789) (lf 3020234789)) (node (lf 1053962173398212746) (lf 1004418178241675324) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943819) (lf 7231970444888118886438) (lf 16040943819) (lf 16040943819)) (lf 3195219))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (node (lf 7315234829) (lf 1004392886252634124) (lf 7315234829) (lf 7315234829)) (node (lf 134704470319253) (lf 122610311331932) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 1098992670636376120) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 8855446054063609479208) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730988573316399126) (lf 882810541331480612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890978005) (lf 1098968478964285460) (lf 123709890978005) (lf 123709890978005)) (lf 2105583)) (node (node (lf 85837127663781805736280084) (lf 136351656640566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 134153237774378) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 828752497295687716) (lf 7986815079) (lf 7986815079)) (lf 3309867)) (node (node (lf 10847144907794660253702) (lf 131954818023496) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8781650092566125297806) (lf 122608700555332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 8560226090190170095654) (lf 7449731119) (lf 7449731119)) (lf 3440993))) (node (node (node (lf 13355901063) (lf 8043735265026314502172) (lf 13355901063) (lf 13355901063)) (node (lf 7449468967) (lf 1044940126306500620) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951430) (lf 6125057699778824273932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 891816087560699964) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981046450943836164) (lf 138550008840236) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136351858475176) (lf 134151425220644) (lf 136351858475176) (lf 136351858475176)) (node (lf 794719) (lf 828743701202665492) (lf 794719) (lf 794719)) (lf 8658067553)) (node (node (lf 8117414157133615939724) (lf 1638472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166964805) (lf 105015306551346) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 8560181053094384680996) (lf 66528037642313) (lf 66528037642313)) (lf 3440955)) (node (node (lf 57727112241189) (lf 119860592590926) (lf 57727112241189) (lf 57727112241189)) (node (lf 132506252353743) (lf 1004423676470984774) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194641) (lf 7453367404769078444074) (lf 7584194641) (lf 7584194641)) (lf 3342697))) (node (node (node (lf 11476787339) (lf 1376296) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 860290892853379092) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495457864) (lf 8560036924712169029644) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846315739) (lf 936856481880997956) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 8855256906177794457646) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 909832139229970470) (lf 1548349) (lf 1548349)) (node (lf 1013431976714698912) (lf 936830093601931284) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3285391)) (node (node (lf 1269903) (lf 2064508) (lf 1269903) (lf 1269903)) (node (lf 14027399365) (lf 1004417078461595704) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803273) (lf 134151425327140) (lf 136905372803273) (lf 136905372803273)) (lf 3457353)) (node (node (lf 15637881001) (lf 136354072559706) (lf 15637881001) (lf 15637881001)) (node (lf 12470512453668838203410) (lf 134153976143946) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16443662547) (lf 7305793456577180106802) (lf 16443662547) (lf 16443662547)) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 95667980976156) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 8855446079352376918102) (lf 3020251173) (lf 3020251173)) (node (lf 51132995625029) (lf 122610311200856) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 846777892263657528) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 138549740404776) (lf 5301985295) (lf 5301985295)) (node (lf 4094107669) (lf 747687702325149732) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956382669815962) (lf 882782500026875916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 134154512171090) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698127515) (lf 102266795671606) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 1004410480452206634) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1098969579549671460) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 94569275629700) (lf 136354072559706) (lf 94569275629700) (lf 94569275629700)) (node (lf 61028197556295) (lf 1004423675799896124) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 846767996659007526) (lf 15772246187) (lf 15772246187)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 7896107269240841109532) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 860285394758287372) (lf 103915460059301) (lf 103915460059301)) (node (lf 134704470204565) (lf 127558314983528) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621024345) (lf 101162318233656) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12013707411) (lf 6862972516317008347180) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 1004413778584485924) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733455517) (lf 747678907909849108) (lf 121510733455517) (lf 121510733455517)) (lf 2056431)) (node (node (lf 121506572230797) (lf 113262180548666) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504451858438) (lf 1004403883919212594) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040927463) (lf 8560136017098110894116) (lf 16040927463) (lf 16040927463)) (lf 3244337)) (node (node (lf 127005338443943) (lf 8043744296414825070664) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412361) (lf 1044957722250641476) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194287) (lf 1044926379995103270) (lf 16175194287) (lf 16175194287)) (lf 3539297))) (node (node (node (lf 1384581) (lf 6715398561528040243240) (lf 1384581) (lf 1384581)) (node (lf 131403384938639) (lf 134149814607884) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 7231862344203410636812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 103361341489212) (lf 2056315) (lf 2056315))) (node (node (lf 10537312389) (lf 9150485875051465343020) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665770) (lf 860285396503117862) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 7453331363877431509012) (lf 1843423) (lf 1843423)) (lf 17249050873)) (node (node (lf 270359) (lf 119860189937736) (lf 270359) (lf 270359)) (node (lf 57730333745223) (lf 1044957721042681906) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487820840) (lf 8560226089090658467876) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3547567)) (node (node (lf 3825541157) (lf 138552290541646) (lf 3825541157) (lf 3825541157)) (node (lf 131955422773448) (lf 134153707708486) (lf 131955422773448) (lf 131955422773448)) (node (lf 1153054011731804368) (lf 1098986072626987050) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3309933))) (node (node (node (lf 7453250302387237781643) (lf 131952670539816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 1004411578487455764) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978131) (lf 765688909715030028) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846119099) (lf 1098999268511547460) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 8264979110216524578862) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 1004418176765280294) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 1098999265290321940) (lf 843877) (lf 843877)) (lf 3178765)) (node (node (lf 1564823) (lf 123159127523406) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 1004423675531460664) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 765703203366191142) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260747)) (node (node (lf 10994736874783114616842) (lf 138553498501216) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 118211795902611) (lf 114362027802704) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 7674737345251296985138) (lf 16846315731) (lf 16846315731)) (lf 3441021))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 90119) (lf 90119)) (node (lf 102815948431499) (lf 8043744299713359953998) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092909203) (lf 122609506025552) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576213) (lf 1098992670233722930) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95118293049477) (lf 7896107275837910876200) (lf 95118293049477) (lf 95118293049477)) (node (lf 133053390700723) (lf 105013293285396) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510733439179) (lf 828739303156154380) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889492541) (lf 8560226107782356140102) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1515681) (lf 116559910174766) (lf 1515681) (lf 1515681)) (node (lf 139100905906333) (lf 1044940128051331110) (lf 139100905906333) (lf 139100905906333)) (node (lf 1594336947366314084) (lf 6789149506826970382372) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3457297)) (node (node (lf 270365) (lf 123159530176596) (lf 270365) (lf 270365)) (node (lf 1486246157188947978) (lf 134152767397944) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 9150666052578913616040) (lf 7231952430489609371686) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457359))) (node (node (node (lf 4630683653) (lf 9297996768450533867548) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723179) (lf 122606552866852) (lf 59927477723179) (lf 59927477723179)) (node (lf 48933972254741) (lf 14966161496) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130803) (lf 8560172056890246201400) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 9150539916047970631720) (lf 13892968591) (lf 13892968591)) (node (lf 1387141673934684180) (lf 1004396186398179364) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 68725718605909) (lf 1099005861823315980) (lf 68725718605909) (lf 68725718605909)) (lf 1153060609204125884)) (node (node (lf 14698373275) (lf 117659958689846) (lf 14698373275) (lf 14698373275)) (node (lf 1459221260487139332) (lf 122606955724842) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15638241477) (lf 8117333094534983532580) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 134155385405500) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429734148749317144620) (lf 8560172046994641551398) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3277145))) (node (node (node (lf 1171591) (lf 119857237147676) (lf 1171591) (lf 1171591)) (node (lf 103365704237220) (lf 882810539720867852) (lf 103365704237220) (lf 103365704237220)) (node (lf 1761367) (lf 16375447647) (lf 1761367) (lf 1761367)) (node (lf 13872496543862660726840) (lf 7305793462074738245692) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (node (lf 3825655849) (lf 990896932388569124) (lf 3825655849) (lf 3825655849)) (node (lf 139103053717661) (lf 765693306419363860) (lf 139103053717661) (lf 139103053717661)) (lf 2023615)) (node (node (lf 103914386137229) (lf 136351925076026) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575865450695) (lf 1004410480989077554) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040911015) (lf 7674728330355460833316) (lf 16040911015) (lf 16040911015)) (lf 3359031)) (node (node (lf 819750800968704134) (lf 8265123239698251857992) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7583965263) (lf 134155385471044) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 134151559544870) (lf 16040714415) (lf 16040714415)) (lf 3309923))) (node (node (node (lf 2885787659) (lf 8855220874082240544808) (lf 2885787659) (lf 2885787659)) (node (lf 385069) (lf 1004393986301149204) (lf 385069) (lf 385069)) (node (lf 66526963769431) (lf 8117306059743079727116) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255332443) (lf 134153035939900) (lf 8255332443) (lf 8255332443))) (node (node (lf 3691175955) (lf 8855364991469339918380) (lf 3691175955) (lf 3691175955)) (node (lf 103916399583387) (lf 860290894061338662) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 8560136008302017871892) (lf 53332555800657) (lf 53332555800657)) (lf 17248952545)) (node (node (lf 86441664369572614215221262) (lf 1687630) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12101532535098593321030) (lf 134155385323570) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 132506789404873) (lf 990882084149723172) (lf 132506789404873) (lf 132506789404873)) (lf 3293509)) (node (node (lf 11342766245) (lf 119861129461846) (lf 11342766245) (lf 11342766245)) (node (lf 50033618231379) (lf 111063492919370) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663492304) (lf 134151827980330) (lf 140753663492304) (lf 140753663492304)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (node (lf 129204361715851) (lf 8043744303011894837332) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089988771796639890) (lf 1004423677276291154) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664461525) (lf 1044932977333436466) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 94568470126730) (lf 9298059825442386935848) (lf 94568470126730) (lf 94568470126730)) (node (lf 4094107699) (lf 1044940126843371540) (lf 4094107699) (lf 4094107699)) (node (lf 121510733373595) (lf 846753701665669132) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498287898684) (lf 1099005865715630150) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 3959660571) (lf 131953073193006) (lf 3959660571) (lf 3959660571)) (node (lf 138551150084252) (lf 134153237741606) (lf 138551150084252) (lf 138551150084252)) (node (lf 1925351) (lf 7453232293481722200100) (lf 1925351) (lf 1925351)) (lf 3326229)) (node (node (lf 15100813469) (lf 119861129461846) (lf 15100813469) (lf 15100813469)) (node (lf 119860593516682) (lf 891817742196850748) (lf 119860593516682) (lf 119860593516682)) (node (lf 7315742795) (lf 8560118003799113007142) (lf 7315742795) (lf 7315742795)) (lf 3244369))) (node (node (node (lf 1351813) (lf 116558702215196) (lf 1351813) (lf 1351813)) (node (lf 7315234853) (lf 860268902083624972) (lf 7315234853) (lf 7315234853)) (node (lf 121510330785941) (lf 1044956072647655516) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 8117504242315940200504) (lf 16577880279) (lf 16577880279))) (node (node (lf 1225023081257484300) (lf 9150548923247225389096) (lf 1225023081257484300) (lf 1225023081257484300)) (node (lf 93696104730989123407855654) (lf 1004403882979688484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555767837) (lf 6936714443421567451156) (lf 53332555767837) (lf 53332555767837)) (lf 115457138689183988937637950)) (node (node (lf 51129237020685) (lf 136351656640566) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276696404100) (lf 1044957720505810986) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15369543845) (lf 1098976176619536420) (lf 15369543845) (lf 15369543845)) (lf 3309863)) (node (node (lf 56628003266567) (lf 117661166649416) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405532717255) (lf 1004413780731969604) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 8560181054193896308774) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (node (lf 103365704188044) (lf 105012756414476) (lf 103365704188044) (lf 103365704188044)) (node (lf 103367511432038939215052822) (lf 7231790286609372577804) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283625) (lf 1098986073834946620) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946329107) (lf 117659287601196) (lf 1946329107) (lf 1946329107)) (node (lf 12416639145) (lf 105014367191076) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520860) (lf 1098976175545794580) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445859000902036996286)) (node (node (lf 6936696433977169445004) (lf 123157785346106) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575865442438) (lf 936853737799548978) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870068535266164902) (lf 1098986072224333860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522871)) (node (node (lf 1035927981531652230) (lf 9298276015816687157320) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7584096337) (lf 1004418178912763974) (lf 7584096337) (lf 7584096337)) (node (lf 70926084186217) (lf 7231970447087142141994) (lf 70926084186217) (lf 70926084186217)) (lf 3228009))) (node (node (node (lf 10403029131) (lf 7379535391378320605224) (lf 10403029131) (lf 10403029131)) (node (lf 925741) (lf 1004400583371014164) (lf 925741) (lf 925741)) (node (lf 66526426865737) (lf 6789149493632830849036) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980599019) (lf 7674755369545411149892) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237127) (lf 9150593961442522431532) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029082) (lf 1004410480183771174) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095471648) (lf 1098987170662236180) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3219847)) (node (node (lf 1564833) (lf 1835104) (lf 1564833) (lf 1564833)) (node (lf 14027399367) (lf 1004411580903374904) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 1098999266364063780) (lf 132506789388489) (lf 132506789388489)) (lf 3260743)) (node (node (lf 12416524453) (lf 138552827412566) (lf 12416524453) (lf 12416524453)) (node (lf 12470512453668972429395) (lf 1044946177043005514) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13651140118578511626290) (lf 7305757427780161077298) (lf 13651140118578511626290) (lf 13651140118578511626290)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 94568469331996) (lf 1204359) (lf 1204359)) (node (lf 1053944578930204810) (lf 9150566961834990714964) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 51133264076883) (lf 134154512228434) (lf 51133264076883) (lf 51133264076883)) (node (lf 1117027414004498644) (lf 7453331383668640809016) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 647183) (lf 119858042454056) (lf 647183) (lf 647183)) (node (lf 4094058517) (lf 134153237594132) (lf 4094058517) (lf 4094058517)) (node (lf 8191345281055680184474) (lf 7674728317161321299980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 134154377953360) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 8855419035764380090414) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 1004403883382341674) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 8117315080136474017828) (lf 1876069) (lf 1876069)) (lf 3522845)) (node (node (lf 10773348923201055662084) (lf 138552827412566) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1695823) (lf 105015977639996) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 7305757421183091310630) (lf 16040943787) (lf 16040943787)) (lf 3227987))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 860278797688422412) (lf 59927477723173) (lf 59927477723173)) (node (lf 134705007206597) (lf 134155183317084) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 945857082723811384) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 9150593959243499175976) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 1004410480049553444) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 6789149498030877360148) (lf 139103322218715) (lf 139103322218715)) (lf 2105567)) (node (node (lf 85837127663781805736280076) (lf 9150666024534118629430) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 134151827873834) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 8117396144929766834212) (lf 7047274567) (lf 7047274567)) (lf 3326251)) (node (node (lf 10847144912192706764806) (lf 136352864600136) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8781650092566125265038) (lf 1004423676336767044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 936839989206581286) (lf 16175194347) (lf 16175194347)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 8265105201110486532124) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 1044957718492545036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 999917328870719638) (lf 6272631652368769122316) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1121531563521933496) (lf 1098987173346590780) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537312403) (lf 7896107278036934131756) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 134155385208868) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1098979474080727060) (lf 778331) (lf 778331)) (lf 8658034801)) (node (node (lf 8117414155484147122316) (lf 113263120072776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 122607492595762) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 1098987171735978020) (lf 62129453998121) (lf 62129453998121)) (lf 3506491)) (node (node (lf 3825541159) (lf 123159127523406) (lf 3825541159) (lf 3825541159)) (node (lf 132506252353737) (lf 1044943978019749958) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584161873) (lf 7674728333653995716650) (lf 7584161873) (lf 7584161873)) (lf 3178861))) (node (node (node (lf 11476885643) (lf 116559507521576) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 1004406080929234964) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987498056) (lf 747674511205515276) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846315707) (lf 1098993770953326660) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 102266258800686) (lf 14429642899) (lf 14429642899)) (node (lf 4094124061) (lf 1004413778718703654) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564941984) (lf 1098992668220456980) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293443)) (node (node (lf 1564827) (lf 116562057658446) (lf 1564827) (lf 1564827)) (node (lf 15638012101) (lf 1004418177973239864) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803241) (lf 6789167522324991524902) (lf 136905372803241) (lf 136905372803241)) (lf 3162443)) (node (node (lf 1044936279962468516) (lf 138553095848026) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12470512453668972421138) (lf 134153975357514) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16443662515) (lf 7674728338052042227762) (lf 16443662515) (lf 16443662515)) (lf 3375485)))) (node (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (node (lf 4094009387) (lf 9150593984532266614870) (lf 4094009387) (lf 4094009387)) (node (lf 51132995624981) (lf 127556167467096) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147507) (lf 1098981675519934520) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222795) (lf 8265069178910537269288) (lf 11745222795) (lf 11745222795)) (node (lf 3825508373) (lf 860278799299035172) (lf 3825508373) (lf 3825508373)) (node (lf 1810525) (lf 8560226075896518934540) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975676) (lf 134155183292504) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627475) (lf 109963377180726) (lf 12550627475) (lf 12550627475)) (node (lf 1459221260487163973) (lf 1004411579963850794) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 7315693637) (lf 6936741473815424745508) (lf 7315693637) (lf 7315693637)) (lf 3178789)) (node (node (lf 125355869667493) (lf 138553095848026) (lf 125355869667493) (lf 125355869667493)) (node (lf 100949364644900102929465358) (lf 1044940129527726140) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764498567338) (lf 7305793449980110340134) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490135))) (node (node (node (lf 1105927) (lf 8265042150715703230492) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1004400582834143244) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364932) (lf 134155989409896) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66527500640313) (lf 134152767340600) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 95669054717996) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1004417077119418404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 8560036929110215540756) (lf 139103053766813) (lf 139103053766813)) (lf 2056415)) (node (node (lf 121508719730843) (lf 116560715481146) (lf 121508719730843) (lf 121508719730843)) (node (lf 118211393167559) (lf 860290894866645042) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 846766897147379748) (lf 16577798375) (lf 16577798375)) (lf 3375413)) (node (node (lf 100616656707719) (lf 8265105225299742343240) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434569) (lf 107764958199876) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943823) (lf 91266713583654) (lf 16040943823) (lf 16040943823)) (lf 3162467))) (node (node (node (lf 1646725) (lf 6862972514117985091624) (lf 1646725) (lf 1646725)) (node (lf 855780147877691534) (lf 134155385012236) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348821) (lf 7453223273088327909388) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615731) (lf 134153035776060) (lf 8389615731) (lf 8389615731))) (node (node (lf 14295474325) (lf 116559775957036) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550665754) (lf 1004400584578973734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 7674692292762348781588) (lf 1827035) (lf 1827035)) (lf 17249050865)) (node (node (lf 221207) (lf 123158724870216) (lf 221207) (lf 221207)) (node (lf 48933703852101) (lf 105015306715186) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807456308923179341512744) (lf 936838889694953508) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821)) (node (node (lf 7046766629) (lf 117661971955796) (lf 7046766629) (lf 7046766629)) (node (lf 131956429430990) (lf 134153706922054) (lf 131956429430990) (lf 131956429430990)) (node (lf 140753663541480) (lf 936842188229836842) (lf 140753663541480) (lf 140753663541480)) (lf 3342701))) (node (node (node (lf 1155085) (lf 136350717116456) (lf 1155085) (lf 1155085)) (node (lf 133603213631667) (lf 909832138022010900) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 6789203536828359393292) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 1044942872938086468) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237141) (lf 8855274920576303972398) (lf 1237141) (lf 1237141)) (node (lf 8389107757) (lf 105014501244966) (lf 8389107757) (lf 8389107757)) (node (lf 876645) (lf 1044916484659019796) (lf 876645) (lf 876645)) (lf 3244301)) (node (node (lf 1826967) (lf 131955220676686) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 1044940129259290680) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052579048063144) (lf 1098971778707177510) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293515)) (node (node (lf 10994736881380184383498) (lf 136355548954736) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 133605361361107) (lf 122609505861712) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315699) (lf 891810588660383794) (lf 16846315699) (lf 16846315699)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p29259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c4cd41a18a5e068273bcced1cf6106c73b4fa18c023e827d4c119010a053a7d3c6df0d3d3e9654d8c1908422f1a7d1c19102113e86064840e9f3f167428a42ef862e0bba7cec19109ed3e6e2c880670a0e07f43e487378eb61cda7ccc03d06613e5e05f84109f2b106c5624f9380960732205c4df09c2102a7c8c54b0a8e1b3a7c7c26b12213e3633982ee9e671b7c7994f8b81e20b020e4c54303910bc618b82f09f130c5c33982f09f0f046c0aa42178b3a01ec10b4f858da61a32132c31b04c93e0e29681a49f03146c2b04f7f84c23df62e285c10a293dee22484749ef3019c0ff44fb87ae1b9c27d46eb84521baa7bbc1e5057e073a7bac6bb0d6219627b9c9f31402128c4fc4f7181e611627b7c0231ed13db603581fe9ed7090c7b04f698a3e0c9a375c51f0b22019c01181ff0dd60c9a3b3c7af0ecd3d9e297803d03453d9629686129ec700d40ce4f61806a0692387c75b0e1d068601e81a09d8b15347624f5f81a604d27aec46d09d93d6e26a86db079e13ba7acc51f06453d5e04886dd0d9d3d5627184e1069d3d4e03581fc9ea3238c2d089fc9e9f00e40d14f4d9a9e14847414f4b8192104a158c31305613d2629481a09e8f0144053834e9e73138c79c8afa9d930adc762428180363b2414082be9e8b00d40d04f4380e60e3a7a0c4e101f6006c08b81848e73200c39c47138f6619b63fd8712812319bc3368514811f023c00880909e7f01cc1c84f3d8ce212fc35144858222121277ac4e3014e3bd279dc07307250ed613283b51e73015c1a747b98f761ee279bc66b022a0b7a79ac3170cf63cce2db86ce9e63137426184f682b31804064828882af055c0b481589c6f141c71b85aa9e5f14ec022833c9e5b047c00d4f2b86f2018a78ec5bd0bc5114e2298f1c9e5300ac045465b8ce61b3a32bc65b0d66195a793c4ff0fb71be4391445388a638fa379c6f30fb6169a78fc76b0ebd3c660ef821d032d3c4e284836f069538de3eb87f30f7d38ae0ef8d349c33163c2d3470d831a042237ac7650dea1c3406a4deb828e02226e5c7290fad335619187778b561cc63b186f98fce1f6a2abc5d30abd114e28b852d0a5634d4711802908a6155c39286f90ece0c8a2abc52d1a6a14ac71180290a2e155c79246eb9e321cc22abc52d1a6a08bc71e44539e2614b469a852b1c4600a471e85170a1614241a8836106ae38dc7168e2919aa01341a58397074a38ac2c784530aae372c0ef8197043608dc14c82171c320b8c6f545578b1e01ac1128385032e1ddc2ab86eb0fae169a789c52d1a6a14ac71180290a2e3c4c19183511e3d3c4e2968d351c7a3c4c2958e230052145c3b386f90e4a3c960ef819688a71c9437c87670a5a34d42958e230052145c2298cd51c6e0c8a791c1491c7300cc0454e378a56388c2928e3b0a122de45bd835106c20d5c7168e29009a0d2c01683ab0036321e08180b888a71c9437c87670e3e1bac3bb852d1a6a14ac71180290a4a38ec28b850d0a122de45bd8e391c560c9c191841508420d441b083571c6e38b4714804d06960d34229839707560e141c0806908f2321c208802b018e022c0c681849c7314ac711850b1e4638e41c94f238a5a34d42958e230052145c1934e39884210a471c84871c6d3c8631b80fd057d3c7e7908f1f1c553c867908b7916f6008c0138c871e1e3352790c5170a12019400a8e3f0a4a14b471e8e3b1a6a163c1ab8f131c520d2c1cb83850eee1bac38f87d7032e155c2d34f1f9e3e38a41ab8f1c9e3f142400a834b074a38b41b08f1d9c76149471f4f1b8eee3c663f9875e9e2f1d8c37987db1e213c562e583dc9e27089411c8dcb00e2321a787c06f1e1d3c462e985a69e1f01b4786c10301fe0612785c63701fa1162784c2710b4d3c1e3f0870c9e0b193432786ce9e0700dc1964f018b76178a77fc16d02d6099436182c09dfb16f41324efb8e8e200c3f445e78a52067a2d6c071011116a626e84fa8573150c0f582b900a7014c0e644ff8b5a13fc2d445e18bc21ad42f34ef98b1e16aa05dc59d00f60e4205cc0bb0172061277bc2231dc53bd62e383b49de70c6c13146a789c6171c1dc46a58d4a1ac43534ef180063b52777c4e30769089e1138ee29ddb14a42968e808ee31ebc3b84eeb8fe61dda3b5c6eb0ed53ba60008ee78a7206d2772c7f30e611de63b687789dc7000c770c59103f93b7e07981849dbb16442c78dd48f331bd43cc4edb80023b6629b833a8f9b1584377c6ef0f993b3e2938ece8edb1bbc3b64ed78a5e069276ac58f07093b4e3bf87349da316ac3bb87f30fad1cae3fa872a9d9f0dcc1964ecd8a5610f4198425f8636097a3bfc6f90efd1ca63f987289d971edc383c7e30e0d03ee07b80fb00353b2607c80f500353b1e07780ed00353b1602b81cc90d702f4144461b8d721ad410182628c2b186c2868614858f21ac49782c710fd21ae16482cd10d531f6117822d043a31f2761cd6b046a3192760cd75046a31b275fc5d70baa390275ec0bd1d7717dc1444eb78a2209fc0e74eb39d663adc6a082911be53ae635c86b1040e0bc2759ceb3051e0a6c6974eb79c3e3ace69d82951bd9383e2ea85d71c1d3ac67588eb31d6b0f3c4d94eb387920efc4eb4eb193f20f2c4da4eaf8d721adc027805303093ab60f2824e9d5700dc1984ea98066038a753c4270641) (ReplayFast.packedGroup 6 0xd0605285bb0681422e08d82f0a113171c05383b6a0c703ac831508793fe0f244db4f8d82363e322c3c5f70c2d16162c285090b0d40f608d903ca10b03ac31281670e9a0ac20e1c0a303860992070c0d901c2006a841c02b011142061fc8458a0cb171c832507f82f60b0a83ec0df02a541ee4fd84b1109941e6331899ca0ef0e7c83ac7870f6d41ce13b8f36a0d303ac8345071817a0a12837c0fd08b541b6276906b9efe1a32834c4d90622189413b82b10e9e200248ac097012a2452833cfbd04c941960538264a0c7189415850619dea085c7ea4f5380b201747638f530035417e0698cfca027404c3c2505d824206124a9c6650cc6254a82dc03301113f3e2588fcea0b3080c779505781e63cca82ac3110ea21bec16f80e504ea0afa7eac0a71fa904363818768819f033c08646f1870e1dec37850538dde1d82828c6c10d45413e018832aa09b10f4197504b824e0bba796c1231e59412628585130c2d40fe103903e86830d041db5047867e0dea822c02b0119410e37385a8a0831b7c78e503f84fa006a7f3c6e11fcd40f61008f8885c3043c170503b822e046400d503981e6116a170c2fb05c140de06f8108a06b0ccc1d050338d661aec3515031810616ac817c7030fbd40b631786cea05716d41cf45fb8bf61b3a814c0390349409e2b090258dde1c82811c0230105408625886d509dd407e10086b10d6a0bc40ba8ff8a03b1af417842e18cca0b8276fc4e11dbd1dd63ba87b6a037037406b801aa03301841ed501780ba3b1a80ac75b0f91404e3ce844ea023016400d500f87f23dc2806c6ef0fb1402e01b832aa0131c9c3b45007813a0e82802c5790bc904360868134a007127424d83f909a1400623283351fff1894075844e9ffb03c415f4fe58b623f927fdc677023e0a0c1794ff984023bca7fbc1f50bc93fd610c82489fe7012c0e54ff18a86072a7f7c18f0b513fb608e849a9fd715341a64fe9831a037c0a84fe7898a3f727f2c097073d3f8e2d8833507413f86374875e9fbf00bc7ae4fdd831e13da7edc33506cd3f6602480629faf16f47794fd58b8e3bca7e9c0311fa301340314fc184863d8a7dcc52706513ece3cc87649f171f843f24f7f8fc21eca39bc7670e351c7639b871c9eef00e47aec52903453d4e06c81089e731f143d84049808e01240c24f33867e116a242c66309090676017819c9e33027c12f4eff8b7a0982753c7590f7937ae06486010515203601781a29017003c00b80e2876b0c6c1da480986363f02403cf7703950a0618c8280900b00cc6f5480386323e2a3fdc31b1efd1fe62368fb28feb1b647ae47f389ba3ee21f3c4d707cd1fbe3378f328fcf138479c47e38b263d4a242c4d709091eee0b78efe8f5f00ac79547898a3a3c62277c4d509dd0ace18982b2856b0c4c15a42af86260aba16ec31105b9095e18a82568ebb009c753439f89b60e7a38cc75d0e311d663ae87588e9f1d743a747458eba1d120b3c7bb02cd1c563dd87148eb71eec3c4400d8eb60032393c75b0e4d1c0e3ad87028def1ebc37b47a98f5e1ea2380c7af0e011e1e3f187868eeb1f8c3ba45ef8fde17ba3a1c7ef0e851e763f7879c8fc31fec3fc47ad8ff61eb23a9c7fb0ea51d063fd87408f8b200c3e246fb90061bea3d5c8030f551e6e401879a8f07200c3c1475190061d423a3c8030e8d1e9e3f087a68f1f1f9c3c7477b8fce1dea39ec7e70e791bfe3f386fe8f4b1fd43d2478d8fea1e3239dc7f50e751efe3f987be8dd31fcc37447938fe61e4a357c8090d5d200640686ae8fcb201435747c990161aba3e3c8070d5d1f1640086ae8bdf1f942f745078f8a141a3e1c7c30a0d1f063e085068f7f1efc283471d8f92141a38dc7c70a0d059e38d81668e331c740b346fb8e32059a006c6fb00191bde37b800c8de31bc400646ed8dda0032374c6e900193f3e0c484d509de1ecc3fd87f90cca1a327e6c03b08720cc216dc31105b50b7e18882de85c30c44170448389ae120a225c4d90895113626c844c889f136422743a389b60e8a1d0c4db074113b626a84ec89d3135427444eb89aa13aa27dc4dd09f53e7626e8f9c9ee313847b84f8d862e3e32764c54d1d913d6e0c58f5a9edb164c7b64f4b8c023d2a798c18f1e613c4e0268f129e6f0c4479b4efd86363bf2776c52f1dd9098618d82608773138c1dc449589be12521d9c4e307650ede27183b685830c6416042c386320b0a179c31705e50bb618b82ec85d70c5c175445d89c2117222dc4e108b511662708458857f0c6415f461b813e186a22ac4e108a9115e270845689ef137427b449d89be127224cc4df0931125e26f84968937137c24d44f589ba13d2279c4dd09e513e626e84f89f770b447dd4fcb8a5a3d3a785c4e11e153c8618c8f209d9f00dc7674ecd80763b327e4c04f0395098e0e381cd0a8e098a3cfc7bb0f3d1d2e3f7874a9f8f16f42ef4fc58236053a7e1c04f1f7a072a7e0c6cf04ba06127dfc0570a9a0d3a7dec0a3013e006a7ddc3190c5a03c415f4fb9898213da75cc1231d713eb636c846d095e3eb40c487bd026a1c5e3ae871687cf045433583e7090513c626a84f09f6f11b423188aa9b33150c2c14c73997a36640968c729f6b16e42db85149f67062425784d50db23d747d8c6411f5f1ed43f6c7ef0fd93eb626a8189095e13b27d5c9891326)) (q (ReplayFast.packedGroup 6 0x44142ab90f10a3a146c55a50f19772148c5654557a20a155c0ff455d8dde157286cc42315852f76135890697af19643094b818a26184a5a4c31921b1155e5c08bd717ba433418b831906362d2488c911b15522d7c01491070a1e012c0e381d10aae065c10d822521e1155e0e885370aad441e18c831b220d446e18b831906360a1c1428511002e073a5a4c31706322d2288cc317063244625eec31706322f7488ccbc315ea2d1288bc219048d2f76866831706320d5c5a4cb4915ea2f725ebc317063230fc57a8b5a97032e045dc8bd715954446038821897af00a461d90c103a208bc0cb87250ece0c8c8668bd706aa307a5c0d111170243040f4911385222daa5c0d113218207a41488b80a227444c0e890c0a22700a488990cd045e065c39086ef0ba6157c1ab836317a144561178196a2270c6418d8533220d444636586b9159e443e2ef910d8ba625c2885c317063644262ce807b0431155e39086ef0aad44160ff83190636441428491078096073a882ca3703fe0c6418d910500c2071a882c04b03fd440e1358902a20307947a750ff885613da87ec50f072143ee18b831915e943e62c48f3ea1ef1e643b750f184262c4a78ac3971e2943ae2f687bea19b0c6418d90cb8a9a015c0e750c58aea194a587c01501152c2e2938fcc960f01a4392870101052c0e1d280ba95f314dc19c4aed809a0d32573c06b0b260e1a570c06901052b762e985a4953f14ac54f4ad986ee3ee254fc4371d55299618b83190192180414643738a4e0dcc51bc0310659208e18b831b21d507fe86690c5153e208c00e8b03033607fc51b8023003e2bb45328b0f087a018419741ff9606086c4118003218a2a7c8668317063208fc1218b0b15b22b9c2c88af914ca41c456e828f05b22b840ff81f11dca2c1c3eb90c38a323c42581c823003a431454f81a50a5a2c3a578c1470611208e4118a65218a2a7c8668af1062e0c6414990c295f30c5c18c829721852bd62fb828695e307bc5704823961e0c6418b907115ba431454f8039063614b40d2821b15f2208c578812b21e22bd456c823f146e020c032806921952bd6573812b1616086c36083170d720b6486f8a3702922c0c3518af4a1bf019c041482396162be48628a9f007214b40d2821b082a10f4576851f1ed21d7c3b18ee50df2208c7b5823d146e2b64033859121bd2bc68628a9f219a2bc416986b90d8e07cc32c4af196160c5c8628a9f0072038c00c831b0a5a185c289821915b2164428886150d02005c0d2821b1d9a2bb428f8cd506a22bc287ac2d30cb12be65858af90e061f7c37e8ee5104541360a4882780e6022a411cae7218a2a7c01c852d034a0c6418b907115ba208c51b823f15b20b644134af58d122522413c3171275208e57390c5153e00e429681a504360c6418b907115ba208c581904d15b22bd421d90f5104d2bd618b831b0b12163c10c807b15e9209e18c831720e2209c56e50f58d0216ac766851f15d943ce3408618a09b0b642c88f78904f433430a82d3051e2b82411c07f0d820c5c35c816f02ee0c6424f81330d120554351882304ee209a57cc7030fbe431454f80390a5a069410d8317047a2c2c56c8591209a0c3434085ab09fe146428f85d5160e2bb457c843d06e60cba826d0c5153e00e429681a516161c0c3b48307209a185420a843d1ed22bb2826d0c5153e00e429681a5047a2b6410d8b0b0b221c0c3ef90cd21e6169c28c851f160e2bb42bd904ca1e7431454f90cd0ba607cc58350f1862e0c6c0958147146e020c032806700d22b64865caf50b3a0862862d0c521962b72877c5250c2d43b60a48ea8a1d701c410850e98e421bbc39186f90a3a08bc2e985a70a021572873c52b0651439635c86c70cb13e061ab85371f01438e2a0834c95ff17b405b83f295e32bfc0be86c102ee1b1c1af835515f22bc41a6834b08b20e942fa80bf1f2e186407184bf0935438635c86c70ca9433618b8319219a430e8618adca19b43348658a9ea1bf0c5c2d5808321bb1a04095830ca1b70c5c18c8287050a143400981a2a1b3433c16a50d7806243561bb832ca1a717d47cb50d182fa05bc08450cf8d721b1c32950cda1922c3a865c29105322b840828a64a19300bc863c52d0345431618b831921870a1c2fb8b0ea1830c6418d804b038d410e1ea9042a17f0c4433287c4a17b00a418f9009a012065a85dc5110696101c22e45ff8dc615dc2ef45fb8bfe17ea85cc92b0796247a85bc62304ee0b24157505980363ef482c50b58a563c0a859cef304ca08140de8514a163064407984f70d66116a857c62108d21902856c09d2055141e3cc8506a1571acc36185dea153128c33186d503124084180906aa14f062c04b907709e142961b18f80a147049c33e8498a0db1b5483650a18dca195284fc10f0cca0b7a7c4c3051f11427631a82c2a1371b5425184ee9d5f1ad47578264a133062c1e584f08567189407582b2a12f1d2c3aa4f7f8ea61f92347cf7f0d1d3d463a787bc944708d41178c68943735c41168ca4939f3d444fc49c99d4a18fc72249c59436271423389c90946273a4e2c83d0962271250dc47108ca286c2518a229d873b0c117822d1945425607e845ca12718843225091822e053a061c0c701860612847c401099d2546332866312a1063e0c784c309e9423618b811b0309) (ReplayFast.packedGroup 6 0x1b147838a91187a09343bb8c31228e04cc6218fcb21ea1852099cb2f01be466c5d08689026620ea8cdcc4301be105421e8bbd0dd60b5c18651479e0e2a4461e877723322cbc114824d0b2227ac35f86b70d021a8c34e9185060e451c21e8bbd1846008c28f8cd5089245a45ec51479f9614b401c86b70d8a137c27180e300320e5428990f50c2d1dde7838a91049a137426f91470296466c2658681082a10e43bb8bbca337137426f84cea28f451c8ce843b1885451e8cc807f0d7e1adc34f881984964612126d199165e019c7838a91187a164403f84dd09be2b3429082390042451c126919b1032467c26590318d0230f40959030a33f30f411c88192336467626e84df099120665d08c3d00fe1afc35b817102f230c435181551031466e5d08c3d04721afc35b80df188610ec61886a310331a240998818a28f00847838a91187a08e42909199165e019c2c891470256037c04187030fbe16ac3408c430c2a041435b86c50cb1451e8cc9147165d466626f84e3232f01ec2ce8394a28f30f48a38bbd13d6308c2248bd906d646328a3c4dd09be451c20a841d1862310c8cac69b0999451e0338591004208e42908f6f0ebe1da47728727228e07f28c9c5f705153c1e61e9193003e02d44f58c230892106c5ec80d5231a3c1c1b587651ede2ef28c9c4dd09be04ac097812d18622e84621869b099d45a627084e322d1026e26f84e3071e0e34008850b0661026604c809b0dd146462968f60a31f138426f8f4aa31b138426f84e3068e0d2428780150729462e1718308a30700a4804832697af17dc5eb49eba3061b2435b918b0bbe27aa8c5c4dd09c646262e583de8eef137c2718f43071a02ec52b8589165e30f4114851f0eee3dba8c3c17f02e210e408449ef89c2137c4f384a313dd461601c8f82a30745fc60247a588e61e943b051818d921adc2ef517f89c2138c8bf83c513a545fe26e84e113d145f62108c4322de30424f5c4e113d545ee18386a29eff19ac7bf9072919f09bc46751798a120cb28bbc253036945d60f78fcaa2e7105420c840d149945c605f8412881b138426f840ca2df17d4205516d829e132a206c0bf081945ae5258fbf147145a61a89167809a0d228b2c67d024e0bc28b1c58f2273147c89c4feb80ae3faa8b0c3d3076d1fd626a84ad0fea457e7d78644a2bb10c4194515b8dc6196232dc6df0cb5456616782c0a2af414c2af515586c6146c0edc63f03b615828a9c0450369448e0349122a2a31d4c16f514f85ae0a2a8a6c5410695452e37186530d8617728a4c3f300120cf28a3c269032d12561f2849f092a451623d89e0a28716741c951418a32447489fd025032d44ce183824e9e2b163c76a8f150b4d44c62c790db8ba2169a76ac0691da943662c882291ef1434615b81cca12b19cc34f46ed8e561bb2768c2b705112d7e0798456967f0d541914b3b8c6e4252589c50b0a120e941a58ab1802a0e42520c0690b1e3b441c2472d8e7a1cb251eca3d052204145204a8b83a6065a53ac31702962cfa534c1f5021123e60fd88f914d129b600c808c94d329945a2829914f128be58d825303fd23e653a81fb14ca23e45178a65053228f247cca6911f229a4545842914d92a2e14c8a8b21a22a5a536c423150d29a65388a6d14d229c414c8b1294e309044114a6d94e229b45b14a7194da0a6454b4a6d94da2a4c14c8b5e94db148c0148225167629b45588a70954b02dc5524a718a4600a40ff8319032e0a440e881d514e20b543288a8e9677089414c8523005207fc18c83270ed21c9c0cb829f03a2075459d82d50ca22d6a868c317029a2cfe34d830c954b17b41fa4a7583f629945528b3f053229d2552c1fb14ca2a925c2ca65052a2d12558c7250ece0c9a552c2a1052a29b247cca6d084e2d520fdca65155207ec47c8a61052e2ac247cca65170a041455641fb94ca2aa455a8a33062e23e4184814703f6298247ccaa9146607fc18b831b04822a9412990db11f107ee86890d90fba0c5c0fd882306162a943408acf0a3e164411185aa83f71cd40ff821b04822b3c552859104a607ec86dc1ff04822a941298319063609dc47950d9804e1d9c7b48acea1a30c5c86c8ac7029a0c3434d8ad2970b2aa45c28a3314c207fc156831706320c6c1478ab1028e0c241208aa504a623c25c2c0cd21a129965328b85062e0c6414385f715a52e1618b8319225e43ec14390db0a1a2a5c52d8f6b174a0a740f78b84a23308fc41150f18e5206d2532c27514ca148c88c4a65a25e449c899802914ca07fc89883270ed21c3c39390fb03a643c289ec5910b4d43c68788317032e0a8410d8ba5061204ac06a513b802a023289cc3270e62169a89bc14d061944d61928fb307e544ce87d8a96a1a30b148685131884e108460550f1816243c2897c317063241c2896c25304e544ae2898286a253004c00c808aa24f09d488c51258472065a891c47b070d44863ed85a6a23b14dc2e8911ca23f020c2558ef8a23b0d6c2af511b8bae157a883c5910b1e2cb48858bee8ef30e6477887791db54416133890ea01b14dc2af471d8a3214dc1ad85d10abe40342d3455784d6169a0ffc1ff0e3a155a878c0b5062e0c64532828d0bee3052860c06700d22c6c8858bac8e3b0c6418d81ed0391155e0ff90c10aad164e2c9871d1ed943060f390c08aaf))) (q (q (ReplayFast.packedGroup 6 0xe1c1bfc58f152905560aa837f1535215627084e30a7214dc5338fbf14f9213642684a513f50dfe0aa885506fe2fe48b690f50d6e1b1426f865322e2462c60c847b082e285a8c5c4dd22fa27ec06f84a5109945f626f89f4a2e3137c606847b13e945b60aa8133020a448a8a4c4e109be119c4f35123985a18fc5c4511f8a0a14048a443ed87da0cdc374503189c2138c29c853715de3efc5d5437f82aa2f1c0aa837f10a93da627084e316023efc5e9437f826628340998c2d0d8a1adc329837f0c7e308e0828b88941b14e429b843e90a32c347df8bda887f13842718b111f7e2f821bfc0230a36137c5fc8c2d08460c9c3af8eeb184610fc20687bf13ea1374271837f141a129406f8850887f137c21f8c1908f6285a618c4e109be45c2611c4e109be14142f4912322e2306242ac15518711df627089ec82ab04cc3be88551d9a30c40aa8c23176d3c1e01f84e109c60dbc1a44c23804604cc28d916f181e01a427084df09c612544ef89e113a20c9c1f583ed06fe1d7c37487bf007e0cdc8184495a2de303c20c8c1c82ab30c435f81550a3612547838c22980b137426f84a918093c1e8b784231819308e8b78c231825125620e849482ab45bc03f86bf09ba05c40bc84df176211ec24a89f1095a12bc4fb884702aa0c1c5e088e1230a08e455b4c3197e645bc5f28bed175e107435f86b709ba137c61889e113c6237c25184a513ca45ec4214c43a3362f5242ad16f00fe05c40bc84df151a2a040a88a8508f6310c42a84171511310e5408a8d22de2a1423d86bf092a137426f8c05895e27c23bec77d151a2a046028a94987b11ec5524c118dde156a602c069082a04cc27084df0a32163c6028a85086217d453d841300460c9c009875f0ed21d8c77587030df20e1c608821b04723e0c5314c058b1e105409991231dd61d7c3eb8f6f14f614ac602821b04723c1c5314c058b1e430a3bec41500fe04cc0c18179087a10d461e807d1886301411485910efa3c2416b8f790dd61cd45d88baf176e1dfc891477d8b2214640338435087a105488f877d175e2d3401183271ed21da23becc23176211ec891877d0f322a945a34c2380460c9c3af87690ec63bac38186f91845447e1148bed176e008c2e99162a06314cc7aa8bd49ed310d45f280b7001a00fc0704f098bee02f41454c43963a2c84595851b00460c9c3af87690ec63bac38186f918462cca61ec435087a105435b84dd09c21b1426f8c05187a2ed45d88baf176e11ec2c789e713e2448c233877d13ea1e6432c82d1154a3af45a34c3d826614647b787630df230f460e8bed06c6163c6218ac9230a086c7884c4397da3dbc2c787630df2146411c8f09217930f67b787630df21da4381875f1dd6008c099851918462fa41b18c31187a2af40ef90bc987b04cc36486bf0d6e461411e86a31726177c3448a018ba62802618c21b0472461455e4c2380d2163c89183871822086c11c918515813046034911e980b04cc35b84dd09c21b1426f8bf3186a309c6098bc108f6146c01189e713e20c9c233875f13ea1e4c32c82d1154a3af45b04bf186c630725ecc2b71d792ef60f7880c974314b401781a496bb437c0868f68959b137c2718f4295231fb43e34a57953e13740b8817909be3b348b647978d3613222d6c0450a760cea1c2c5ed07e508de7d786488267310c2d68c11070a30c40998bf108f6468c5de841d187a1dec5528b5d14ae2a4475e8ba1046e2b323bdc58f0f2e1e643bd8765070e000c7b44ba194ae2a447e5817f0d8a2cbe0f39158846f295c54891a3177a0e1461885ad182210740998bf108f630f428f858f00523da43af87631dd61e4c37c8387154a01ac5ae8b2f0bee02f414582e317421a2411b85aa94af468c5de8385186216b4608841d02662fc423d8c3d0b1e009c05a8f690ebe1da477587930e1e448c1c38aa501aa295c0358b5d025604c45978ba10482462a2d6c385186230f48d18bbd09c2137c7a58b5d0b5a2a44013842901663da43b4870f01aa04bc098829914ae2e846218acd13d7090c8c845ad881a10d46214385870a30146084385870a019481889eb0b5a2a44611844917b2013407045ad870a002c001917d0ed21c3c818841501aa04ac0998bf100d62cbc0348a5713d613842718c23089200ac5ec804d06923d5403085090b5a20341208acd05422e821c2d17d0ebe3bac8188415187a04cc5f8858f070e3014608838518453016818842d18850e164f584e109c60e142248c0517b20dbc8b3519f809a3d528bed031082a30f48d18bbd0a3e45f21c2cc3d23462ef428f89eb07d60e143af917da33e0c7a1c2cc3d23462ef428f813317e2163c775838507322f640268f550a661efa818cc3d23462ef44f586bf0d6e137426f84c9099604ac8188a5702920534548869f004e45f48b78f6913c230443b483ed0e1e0352818c4df09ba132c2648c3d23462ef428f813317e2163c0348023046a40c28d3c6bf0d6e137426f84c90996053434f51a39886468c60891a5886245ba8d1cc2313d611245ec919b89c2138c8cd519fa33e308a8d0cebd020a0b028cfd16906aa2f628cec4e70732275a8cdc04d06d60d228a3c375146d43d6219840c9e0f00f40d24133826630443bbc4e109be138c1c7838d0032093628984128267137c27181331e86295a099d1990d6e) (ReplayFast.packedGroup 6 0x17a461887c31f9607444038bb517620fac3e5856106a20d748c68baa900f17a461885030a32008c3e68c0d0bda2d5c7848c1d083a0b5c37547cd86c6429482983228f872ebc61646ff8d06213409985190dfe2f1c506868518711bfe2c885191f96074437f8c310f9a2ec481887c307d646343e583510ac11f362c882290a32008c3e685390a6e3da41b18f1706451bfe0e885910a32466436686c9030605fc36284df09c6144428985f7072a00547aa87c30f9a14e429b86fe8f9b164428c87c10d0a1bbc8528c1c8f8740c45da8bab0f820d743e646ff95e63bcc40346858046164411487c30f7e38dc37f875f21be12cc7b74683909a388230fc5910452019c011851909ba134c26f84e319aa154c19186850d06187c3af87690ec63b9438186f921b207f486f90db0b4e0c4425584b1012a17345059015205538868cc81331c422c9c5da8c2d0452008c788835106ae46345e94f118b2218e428c8cd50aa61a042f48f649c4304cc31f9199175e3f2c71081ef162d38867e58e21230a086c29681330c7214642c88f111862185c30984150d0216ac3eb87dd0ece0c7c5d8903107d53886099863f06a20d741b1918d03de3882788c18323321b2477986cd02fe1b1426f84e30a2217a428985f7072a00544038f1100460d8c2a94f118a3240c457782531f35154e2c8851906461d7c3b187bf0df2154c2d34baf8a322f1c59c802306c60c8c11485911e2d213603f81330d6e1b142978add013610e4329884d224607bc7a7484d987213740bc917d1fd2213256ec43d01351dde0aa8133152a1ddc6098add0a363c445e04add8266055454a837f15a21ddc609919916662b7442884df09c60e342c4850b1e222f040118baf1f331d7c1914f79a31620625d7cbaf043640a2788c4df09c60e3c00a838d0a1e3d545ed850b0d7e1adc26e84e11d9a3f3434e8c35184e11244f789e890a3138427185390a6e21425d7cee50f7e3de42f682d716c23c246244add86a246345ed835d184d295e8b4835714f90fae2c88ee50f7e43642f682d7168e3c245e343e98872026a1bfc133142e1c8437787230df2077c116851d02aa466436486b709ba138c2ef837f10aa29ac54a85910ba6436c2af8a8306a20f621bfc13306fe0fa42068a170e461be43928767045a008428e84df09c6026c1c685891e2230d46098bc1083a0c9a1f4ca170e461be4116851d09be138c1c685891e2210543928767004214741938bc1087a31221bfc6c90d6e177c099837f08721b2435b85df0266285c39186f9045a147426e84df09c60e3c1c680150b12143c7aa83df0d921adc2ef813309ba138c1bd8eb11e22301a1bfca170e461be4116851d09ba137c27184c9071a1a042c480ab07be2b7460341558266137426f815506fe0fa428e8021045a285c392870107d6295c5f984cb00d204ac0414a5782661474010822d142e3e6452b8bf887d71c943b38415087210ec1f58baf17823e662c780692352105421c843b23613c963938a17804214741168f2487d70c941b18c2c87d305541bf8fab02661b2435b85df004600748b691bd07d22b048dd8bb087d300741f48439142e46d456243e98a32008c00184e1175e40c42c785d3046a3c443eb8eeb0f7e0e1c1f583e9178e10ec5094a178a32000426e84e10872287455e858f0ba608d48cd8f11157214dc1ae8a16943b14bc7cc4a178892285c50e51bd95a22f048ddc439236946e61ef8be2a36f251413588f6a367137426f84c9099e1054095810d864e04340414fab82aa0dfc7d5916d02661adc3628c1315a2312401c843b1f9646d45e081ef184e2e0c32c84190c7e262a7d5c37f02aa04cc36486b70bbe3eac20a843908762fe45e385d3046a458a7d5cfab0b1e01a428c84dd09be08d478887dd0e0246ca7d5d16d09c2137c5f285d31f5546d62978330a367020c09584caa347137426f87690ec61c0c8d14c1198221d828d8c7250ece0c9c5e351af8a32302421f9131073246b63eb8eeb1da946ae8cd8ab8a353137426f87250e461c048d1c6f9010616ac09586810999295e8c5843b22da2f9439287672346295c5d751a39ede10645f451958a3a065a8c5c14b09ba137c21d91948ef30d6c3bc517186c60d845ff516d885e1032512c5390a6e1c6e5518fbf157111fe086832286ff0554540837f08fe02ac541447f8e3629ec01181330a360d5c19187630df2137426f84e308fe13243408a950b1e46242d1447f95121c6c53d80230266146c1ab83230ebe1dac42a8a2509ba138426984df09c645b431d863d153610b4542844913ce0cf44e989e9090211fc0208043073a1f240c58166a2db29ec01181330a360c8c3b086ef10aa137427191890ab51c6e38d837513a11e5e26e84df086e1e5c52b4a178fae1f643b586ef067a119c2ad49d189ba138c1ed471b95060e6426e84e109c6274c4eb8a8908922a1422f842b13a10dfe53e916d1502285c53e813310aa146c011916906fe0c8c3b38a950b1e462c38d86810bd2102c54283e922e10dfe0998a810046146c20a832706fe1a0454a918b8ec61be428d858f0ba6168a1bfca81082a0dfc54a9171950229f4099916910aa008c28d83270ece1c6c2f487610dde174c8b1855b047218e454d8f6514c5285e53e8a1722db466c53d4a1782662a24034851b00460d8c191875f1dd6)) (q (ReplayFast.packedGroup 6 0x285627184e11f7e1c5c1b78afb23362bbc7b4843f0a66143c2a880cd0d0604d42a9891911fa2a8c58684190b4a00a42e88af7045e458a3e6caf30a6614243bbc1e7101914ce8cf8af30eee14cc49b8a25122e467c57984fd0aa214740f08a15036610fc51d8bab00523da431f87cc94771adc362852b087a19642c34851805601c4045484d88420c9a299d19f15e6012c0bf86c504ea14cc48b82bf039a079c1488ab88a67467c57985330eef29ac55c45338532154442a44fd8aa214cc29c8537233e2b740d984fd126e28ec082891689fb154429985390a6e467c56e8553109a06cc27e8a25122e07843bb829b087e105421e8b911e123da481882e306c6214458f8225217928968cf8a2495bb14e429b853315e628544268a6b94ae10fa50ac299053e24dc50a891694af079c8644a3b8aa20a441498a3a926f138427189368eef14dc29c8551026a154c0d988fd109a0a4414d8b4b0eee2e42522c1e51ecd28ee2a9884c944b2bcc50ac1e9141b012c8684a018292132a4cfc17f02e2254e0668108926f2d2c7df8ade923313842718afd1f7e2f3a48bc4e109c62dbc7df8ae291fb1384271916a91f707a47c94855820a06ca426c4e109c62892403c21f0f87094c3f147c180e208523bbc0bd028e3aa238bc4e109c6459a37fc17f0d8a4682375c6eb05220a6c5a146eb96d20a5459e4685883a4512341c4350819187e0ef81328b9f14740ef911a8b4b137c27180730729164e28e802906461da439381df2229154e0aa81b382662a5436486b7221d05560aa81b302921afc35b84dd09be132c267843b0d3e090c04745358d921adc26e84e30bbe0f621f5c35d06ae2ed20d9c155026a28c40d9917514bd06ce0bf86c5148606cc1608a5f23163af4522828f147d06ce0f38fcb14bd055609a81330d7e1adc0bc815507d61a0434e86a30a5a3f2c8c2823d1ed6074410d8f891476296478485910a32174c51f85a50fae1ca40f78a430366079c51c41b38a72094c15681b287d7055409a81330d921afc0c186b709ba05e426f83eb0a6a187c2a98683047e177c77982f10b9e14b478491010b2630d45868ba316662d8412982d911f6128c47e459382f21afc17881830d923bcc2c98b59173a2cac58285d305b2094c47f459383061b2477984dd09be1a24575859316311a0e01c8f830b9d187e09986c903061adc26e84df14a629643448a5f148a14b48c2823d22023bcc51d85df1472164e12985d3122e128c48c453582661b240c1817f0d6e1b142c982c10a6a294c52c8a4314721a2452f8a45230a3af411e8a3f1de628ec2ef82ad04a6174c47a45358d8a1adc29a86590c3d14d601c8f830a6a173a30fc17f0d8a164c16081330d921afc35b8179048608fc2ef82f10b9e3af430f8b8316c2309c5d18b3305b218fc4a3461f8c3e1a245be8c1d0ba618fc4d3461f82fe1b141608b6916862bac5cc82ad0ba618fc49b45cf989230e43448ba68b27164c0f38fca8b27297c6248c390d122e9c2a9c2430a6b051c18743eb82aa04d409986c90d6e177c2a9853507d6280461a453589be267a1f5c21b09c2137c29a85d314b22144121823f159a2e8c5998bf307d63d2c87a8c3116c22f042f482d90a36164a2a9c6c90d6e177c01c81331f06154c2e98c488aa730e429ac4dd09be3dca1f5cbf308f6304a0aaca9b151a2a5409a8a3102661b2435f86b709ba137c8c882430d46177c2e98f72826b04d4544813502aa2a6a1bfc1d11ecd05560aa9199026a29ac09987770a320dfc1f48a8507d6026c53d802314ae1064341832487d7466453585910452019c28c843714f6008c52b8a0a87d310b48b7437f86fe04d4531852d0eee05548cc8a6b0266215428c837d09c2137c54683e9150a17d48b784130862004c53d802314ae187c3e681d103450fa63bb8135151a01fc0b8817902a20dfc531852d02661b2435b84dd07ca0fa4220803d07d6177454185d109ce27e21f5c4dd09c2137c196836914fa11244f389e9094a21121f4c77706fe04d4531852d02aa46645358591045204cc42a8519013629ec0118a570d0a33542f490f2826b1ddc1bf8155233204cc09a8aa707d22b241f58ab715ba2b5a1f5cac515ae008c2c8822900ce146426e84df06c6108c66a83230dd61d7c3b482d70f261c0c7848083155612ac2588aa5142a10d456043e9a3322a9c2c8822900ce14641f48ab700462b141b18a0a826b04cc3bb851902aa466426f84e3109a0fac8b687c3100e04d458e9031176208a42c887c11f361db4128838f071a00542878f5517560d742248f2f15de079c0e5413582aa1ddc1f5813523321bfc59c413582661ddc28c802302aa21341f587c306c60c8c3b186f90ed21c0c3af8ee5100e127c8cc86b709a61b1426f82290b221bfc2a990d919aa437c2d387bf0ca60c4416b8953021e0bec0c385cd0b9e14d409a87171001201e3e1916d0a32466428285e9100e008c1b183230ebe3b9450685ed0dfe2d9c59c80bd229e4362506c5190046466459180670452282e66a86812365201e8b686bf02f22ec42f68bc7168e462c1788f088f87466461686ff80fe3de2341c5910452019c01191a287d7213409991990d060fac5938b1d0046146427084e306c60c8c3b086ef16723f2c0e887cd1f0214e458f8fbf15b50fae341884d026614648cc86ff0a06) (ReplayFast.packedGroup 6 0x13840d990f515fa0e6e22489ae826307041ae84fd0aa2146c240813103660e6c57e88b308190e6e2248419064a1d7c3b58793223e1efc2f68b110dfe2b7a098c5510902146c1ce81c106ba28a427e84dd09c2134c27181a1064a1d7c3b487650ed61e4c38787a702622c1446788fd15fa11241f983f1137626fc19e85eb0cce0264021816786ba03547bd863d022206240b386fb0f921ec41cd84ee91fb0fa458848cf89c2137c05a80b315fa3d2c56f413183820d741ce84e1135e127c2a8848103820d7428d81a1064a1da438780cd063a138426f844915fa3d2c48c8adf088a02cc48b88cf02622bac14c89eb1545233e05980d4873b07041ae84e109be15444678aef0a3623f420a839d1e962b7c24083250ed21c3c45981b316220fa458280b3126e245e48b8a38926f137c1ce84e11e962b7c47e841503820d744678aef0a3615442408325116606cc58885f5082602cc1f4801900262c143b4870f01aa04ac098829901122bac1218aa290af12ac42b4917825e0352459c4351621120601380290aa62a8a1cec8fd082a233c577851b03820d7427e8afd08920e743ca87990eda1d9419e800106490e7657e81c106661544467837b089223f420a8aef0a3622cc57b835d145213f426e84e109a6138c18f875f0ec21dac77586ef067a0ce488f8007008601041ce87bf070e17ac333848107be27a42e5818b0ab6059c31e87c891fb233c57788b315ee070427084df122e28e447e8b050846246457e844908f6283a48bc1c10aa2138409a81a1122e2bf448cd16f1621245e22489de91fb233c577851b038215441ae84dd09be132c09581490366068401383250ed21c3c58883e901aa02d457e48cf91662bdc0e088fd119e2c1247ec797162122ce0e0835d0aa222cc586851911fa026c21b8b108a0f141c1f948fda3322b6c5868591159a28e41148067026a007c5058aee916715445668a39026a2c148cc8adb03820d740d088b315de146c0138325159a1da451c8703025e088486f48b3819a2c1426e817102f22b3451c8151025e22cc474c4e7109120f6018883d162214ac21b832e907b07041ae80cd09c205c40bc8b05162214ac474915d1472054457e812f089220f2474cacd15ee138426f8a9f0a562c14467915d15fa112423d89bc919f13742718375233a2bea3bec1e9056e0b52131c6cd03060a8414f829904c62c445d38b8916ce102e02581e906530adc868851114d5098e14c829f0542102c1318aef171a2db45a381e90bee0ca2131c0cd02fe05c4084852b00620a640d081c10d921adc26e84e109c61544131916f065e0dd4755809b123217742248a13140a28441e18b5115f617dc30c84e102f2012c0f482b711420a1c0e3819511d208047c4426383820d7414c82a109c2137c2718431086e1df42fb826315d62e745ca804b03d20adc86884490512143c00c83951726077c23d88a886531b240c1804b0651098e2fb84310a5607041ae86c90d6e13842a8826303d20b3c03082d315fa0a1c3098449060a177c46789c08efb033426e84e102e205e45ac8b5308921df45a68acd02a228fc097883d10ae0dd42738b508efb138426f84e308f6281c4de839906ea2d42131c4370862070426e84e109be098c15b82d115fa2c1422488fd159a2bdc23d877d2292286247ecb05019a13840b8817902a228e4097884484c717dc26f84e3051200641c78437086207041ae84e109be138c1318afd160a2bdc224847b140e26f41cc88b386ea2bea131c5f7050e0b8c14480170d9a060c131440b85320a7c15086c903062dec5808b9916ae07a402585f706530adc0e3828705c63bca0d0c1a106522f1c2138c2c86530ca40d0841522de2ec42138c0c86530684210841b176906860d0852b0a5e2b5c0e081a1082a1434205852b1166469c018809b06560dd448b841b1231068620a81c106520dd4755809b034223f448b841b123245bc5fc8a5f189208e48d749178a3a2fa45288bff122e309a48cc51d149a2f945fd8c13122f0e648d68a3a83431054066817f02e206848b7891708362bf45228108922f295c58041a1882a0ca41ba809b1d562fe45888a5f189246bc0f3821b034123f620a8f95158245bc56b48b39872107c60c47cd8ee21c9238dc4e109c61c6a299c52b1d55070650a81c1179a23f47b4837517560d443e68ab90a3a10fc2a881df0a6606cc3418bdb123208bc20c90bc8a6728543e68ab903822f3447e8375175600a47b4835111662e4428e8af30a66144421383250ed20a7c14c8727122e24dc3c482b7050e0b8c58f48fd942a07044e88bcc9167285445947cd942a1f320e0ca1503822e44459c55115e610fc52b8ab911660a840d948b3852a0a6c49b8bd9122d070650a85d70d6e0eec2a886c90bca2bcc21f85330a1e137c52b8ab903be2b7409a81b311fa1a0c8c585a512322f545e4847b116607040f48ebd122e0a4449b4add942a10fc5798a571572012c29985110d9a060c14c829f126e245c15b81e914d70a1c1718262942b13842718fbf0e2e0dbc57d85d709c613847df8a6b1546466c5778f690aa228540d984270e2e0d4428d8027064a1d8437785330a1213f42af81d1101929ae27184e11f7e466c5778f690aa228540d984270e2e0d4428d8027064a1d84377836f15f613f42e74a3b847244c2512c2a115d5)))) (q (q (q (ReplayFast.packedGroup 6 0xefe1df8fe29423148c51341bf8452284207cc0f9037d098e20a8262948b03c48ac4a3b8b76458251cc2fb213d28ae182903c9453062481049c3805e270a0aac0cd02a910d621a90d286830f4c1a0413182622c22513c0290645287e185830f02360bca50ac52f1ed5284e44883c5113128460338ee0941f02e40714a0b8c6e41ba503c53d0a7e1b3a502c52721ad277e2938f028feb11b43fa42b18c460ac24ecc07100da3bca4e9c4ef20ea0e824e1c1f31e91270608e8498937f05cc0b58150937b005c07b90ba922f15141a548fd80a20612474c3cb0782275a458c3cb079a27e20dfc1bf058122a64be83c112bd214e13788c8908b33dc14c8e06907b380414c8cee8f93384414c8d008efb07cc7ef46ff9f963d3c2948b488d0705e40bb86678bf60a2a0b3c46702cd177626a84d9143d0a9613b82a48b7f167403d84bf072514d62df85148a0f1af477743f3812e0f1c2d883a087db01e42478392871f137c82e42638836109c5e3916f176107060c583c5213504de0c4813682cf1b6484940b787322762004c1c102e205e426f84e30aa200248d280b702ce29446068135003e03343cb8151183a04bc0d0826317d246641c78b2700ca309c1148083108e21041f686fc84c711ec4234167801246940b382630f2e303a131c16703820024224852b0f2e451c8bf8c0283c3451c6014167838202dc00484dd09c205c40bc849f02ce11247668151034227a40e3c4e109be12944f341a189c221120b3c49f016e00248d2852b02e205e42a88a4d026a03340a8812f09ba451c4748bfa816f00248d2852b038213742718acd153e02dc0b381a117ca451c8ce8bfa834314ac8d28a9f02ce2b3427084df0892451c0d08be308f6279a0d0c4dd09c2139c4f44167959a303c5f68449228e13842718c030732274a05bc0090a56070454f8c1d234a30345668be908f602dc26f84e30732275205bd14717fd00260e084fd0aa20fac131851b001204d42a981b30d06059c05b8a51158a309c6068b57005217b40d087bf1f3106862c4858f0b4a2fa205bc1670aa200240d986830aa604d4131851b03820fac0d08a3f149a28d48b985ed016e112401491348343059c2a8800903661a0c0e083eb0aa6098c28d84fd159a06841f98029038e1d7c3b487610f261c9c37781050a0e14d40f08b7716e22cf45c1858f21d514d634184fd09ba13848528fb7137a18fc21d8b7716e22cf461e8b7c8a0f07440cb821b15e21baa1f9caab15822b4455e84490bda02dc20c858f0a0d0e763c983f2870b112457f41c789ba137c1928415140210642118c0e83431afc0bc82ef05e6051c038824120b5059e0e083330aa2098c004855303661a0c0988ebd056e059c1bd86c90d6e137427185510bbe0f7a0b3c6c50aa21adc32c851b07d6059c5628c2716f600a40f081a117fe0e747ac41a18aa214d20b3c5510a6a1b2435b84dd09c215442ee81670c7e270c4e5908708922fea0b3c6c90d6e15442ee84e116ee2e0c5ba84490ba22702004c26303820fac09881c70012295c8c781a10a36009c19287610dde1d943d380cd026207041c2817f02e2199a004c1c1038e002413181a107d6146c01383250ec21bbc09886ff14ae059a37fc4fd0532173c5a8416783820ccc2a881c700120dec098804b04c606841f5851b004e0c943af8793155602cc1498166838f04c40e38b570532295c56241c78262012c13181a103820fac28d8027064a1d84377875f1dca137c27185f714ae2b1414f82a116f62e640f4877d056e434431c81c705120a1c2878f8104a200641718395032a2c9c3f18be8801300244e846678c721df408443859f023dec3e4416782ce2abc49b81e90026018a0b3c299158211241c24041816a02cc5a940098776098c0d081c107d6146c01383250eca1e9c3b4870f0ebe1e4c3b5813109fa134c0b3849f07d2199c19e847508e6002402180410c7a03540c48a5709de1ec437f87c907e2044437d81df144d1bfe13181a103820fac28d8027064a1d943d3847508e61da438784fd0ebe1dac19e800901aa18e4066813102fe05c40848a5709c2137c0f4877d115217ac854869b1161199e0b383e904c606840e083eb0a36009c19287610dde04c427e84dd09c6112448b91890abd059e13181a103820fac28d8027064a1da438780cd026205fc0b8810900c2295c47e8167126e02c406a866703be44a441e466783820684131851b07d6009c19287610dde13f42af85d30dfd059e09881a104c6009c0e083eb0a360c943b4870f11fa295c3b086ef0eca1e9c3af87930ed6033427e84e109a611044de87c9089202d47bd8339067a11cc1f883f310a6026431c863b0086199c2f684a50efa28ac0b349bd89fa137427090a5135f228423388a291fb04ac06a80b1016a02cc49b88fd16a524de27084df123317d4209491794ae1f2247ec5f71da1098e47e813114ae098c55b48fd976a07042a8855303662adc3418bb1089207041f58bb50d6e13843628551020a19645b6863f03c222bc03089c2919f17dc30948b38472450241eca35025e2b223e4c1df15811bfe0e0835709fa146c01381a1064a1d8437785610c7204c4568829f05322e0c3be8b608bd717ac55582a1168517ae14c8297156512060f38062873b1d84377911c82632c040e0855106ba0e740988aef107a) (ReplayFast.packedGroup 6 0x47661ab900c89d7043c27551d78da62692714ce291c760d5c711505f8d961b24060905ea2f71af435a83070d461a7c2638616898b1af435a84c522f5130635e86b50d3e1a8c2608616a3a30afc0f482c28eeb01dc8e943678eea0d9a83dc4a512d9280e83d8a028a8b15141a7503fa07e47448e94ea1928a0bdc41b4e219c42175c2ea8ea0a23b114c88e51d593520c0441b51d38b2e08627fac01103323fd28e8c0190515473e2a283468b9314242e446078d7a1ad4303869ea39b03e414051ad8492093c1818218a35346a48d6846908c625628e5c24b05de08628e4c47108ce256a8e3c97112de0f0c4b351c58d961af436486b5140e44742e4c50b0b91470e4ac8985124a37844bb51c18db216ec35e86b50b5e1b0c7d386a30c2e17d424f845d09d20ccc3da87b10fda1e0c322862311e2401c49151b5921a26444be809d236946fe4b189951302378449751a38d961af436486b5234546f62ca8390a377043c57d51b592be25f46f0892a9ecb17dc7b2444f923e113c49151b38d961b24837c06f00da0612028c0510695113e310833520de113a8d8c8b708ca22ba8d7c077030946b64b18461131546a64ca895b08de26128d3c545163d468e7c881cea3431b643a387e90c89467626d8621229d457e311915ea0d319948348990a31b11c40c45189888211142fa8612a2ff0ccc22e517d84ee42fc8bac73f05453ce679c84f089db1b642764d1f8446347a8b9c5d90b510ef61de833509e241d4803516b8d860fec7da4e2b832213ec2dc85bb1c5545a60c583c509e1230612988c0a2c315e41eb85e09f173e2c346515d8a22144c2e4515b893a02ec179515983a6330a8abc5790bc10626369818922a53d7e08782f71ebd4556303869c9f5f3ebc3235153860212c4276c71309d9453e85f866505f645263fb868ca28b1eb43f2511d8a7a15f22e1c33f223914d62e18534a24b119c27891250f6944c61e08de0902b0c0440a4bd981d62f62892c7ed2125436e30085149c571b0c86d48ef9c5638ea476c66b022a120a475c8eb11de119447648eb88e211a447550218c4a40826deccbf03a632ca62dc3c1012e3782354cc5b03be074c6de464b8bea185a1fdc3fb1ee1191e32586a90c8d447e34d8614a23b0fec22a4ee1832213ea133c26712013b467708ed0a2372e4c2de88cb222b099c481510f85a6456a882c4691bc144064b58f9581e63e52879c06121ad43c60548184a0271b6480950eb89ca16ec86b47ff8bc201842dd84e507b51ff63fe87ff0fda1d6c322864306ba401a874c6230c9209dc5e487e902ba1d1c15850db81e62c7c22d501389d21c4e3da87b30fda1f8432286ab1f0913ae38984ea9d0b01d410a4e719d2639c41ab8e849dc308bc8094db59b6a3b826f0c0eb1bc1404e6ef821d1abd378619a8625202536d610e822f1bc131f663e8d5d03a636d263ec1df03b23442110cc7d04413a2619a8e88897f12fc7f650d787b61782765cecb09dd434e36c84f0a1770f9422e50b384a60b7242cc85904da09a445f485990b2099c43050a781fa0b0a852ce9903be3582347c6d9096228a4180868e9eff0c4c7bf509f894a274a3e4c7c91ae521164228d608e271c4c09b472f8e5e3f8a84dc6d5095a13b2809d0130741402636c80972011421e3359068907b20f46ab5085896e126a837c1630741417e0628184a0bb1f2c3948fe2a0b703f4160473d8e461cf41395053994a175c650503da1e21c7a818c3cb0db24022815c59120533b8c2d34fcf80523f3a771c7d70fbe3b943938ee3032d40860758772a013062c23884f11d973b2c0574fe38a76454a7edc4631e5d0b9606282e49f9f40245084fad804a065a7d5ca291f5e190a7cdc10f1f33034c7d64f958666116a575c6d515d53e0621790ec9efb0d2c051825e9ef309bc4d34f6983c6075c68c4ebf84de4412718cebf1c66174c7184c5782020612110cc57044134866908d4c9e9309bc4b04f179abe08d46304d2184463482788c6d917913be602b81ca9dc335ac1118d24844334ac1108c6a97c7027c5f14c57846a088c62b4ed19abe088c6914eafa2be13c2755c6230fe91d163a2880085cb0b941454e378cca41a267fc5d31ce933ce67f8cf29c433a4c2e98e9499ff175c2ea8cfe99e733d42e98cf29aa31ad4361865899ab1b4c3224c5b9ad2076468a4c3d8c2a14c23b8c75b0fe11cbe39787711e5d1e6e61e85d50f3530f66b885d71abd30c61aa8d5097ff06442d4479b8ba635723b9c3351fb6113c3cd87728eeb1dd42784be380e2097a5ecc335089d2f3e0f7819c979b09ac45f4bc988e208de11b84f0975f06e452246498c4619225c9c8cb16ef09bc4b84b7186e201348a648e7878a239a5a8c07101192d0e1ab8c8c967f0e9c79f4b238a02430a58fc04d06952c7629c83610abe1f2c3e987290ece3ba41914b19a2ae0c8a586cb0d046608c46354b0d98b608d469f4b0987523c4a15bc50d0a120adc868801705192c0608b80ca876b3d1c1da4afd9efa42ca57dc4d9210928f65328a3c91670084459484d804e213257bc023167d1fd636987f495e7146486d4af183be43a2511c3c5214d286e5118a1a95df12cc82f4aeb85f23f3a341c0c50d052b8e01091248cb70c5c32d4adf8a72455256ec023064d2b6e28c911c94d7147c77c4a578a3244c2513c0a31d5d)) (q (ReplayFast.packedGroup 6 0x37406b901b1d8e265c84643f9a2360ea436183f90b922d060788ffd01f22cec59fc27f05c640fc0cc824e8b933e3c2e1818b0c920b248da90ea87f31b0c7c785c303160b14875846723be241c82b85c907f12cee5978248932f013c0528a4522ba0a224c6c6bd0d6a0c1434f8f8d0bee45ea38ac18b206a13ba09bc5c3103612c48db82e1021e1d5c3dc8715145202ac09b497fa0d613ba41ac46d095a41b225cc4b91fb91ffe17c893a8c0f16e42db86bd060a1dc47d386070a2912ee25d91548c0f1ad435e86a30c0e17dc82584ca8ee3066c1274661866a11a433090928d1f1b0c22c46618ee2401a32fc4b1060228a43d987e11f0a198432f86ab0d1e1b540c48fab08e214dc28c900d0f7e1f2a3f5c3c513b91ede6f58b3a836f01140db4707824e456a323d1510e910ea688d83a90b761c1c0438085031a191c167905e8c8f1c1c88d83a90c8e1edc12187eb22a51ede1d486470bc20eec2dd8707031a1edc27d8e2b239e1af488d84c5010a16bc3ff8193047e422c41a8def013a248416487458da60c4c311897f04ee199417c874492ff44144a0409d92ca265c234809c906b0a1400b8de08e8b2d043a282a28fff06348a98247131a046c8e947eb831a021409d898c8e0f1c1c07887b703221faa3dbc3a90b76191c87947078c8e446c843911b0c8e1edc0c883a90e0e268c2db85bb0b5e24ac31182c90ffe475c41a897d134a136c180897f2222250c1238277217e064c8ba497f8f6e05a435e82f100e225fa3ffcb3f0bc11ede323911b210e1ad43db8647075217844bf84f7093e01bc0388b0f234644a42dd91611c56473c1dd86bd0b5e0bc414287ff0fe63aa48d48983012a470c65e80d318b6207a65eccbd04a6331a62dcc5b10511ffe6f787ff103e24c4491891d124e1b4c8ce47ff8c461ffc6f88831132e25044bc86d3229d37c688282771be247762348954a20b23dc04a91048fff1ffc04a917d220a25028bec2f705f220ea882c939220a24f26f7c9ab125e26544b18981128e3e2419a82771bdd1ede323911b210e0ea432385e122362cfc38386470752268c49582c90c4616ec2d791d70f6e064c41a897d134a136c18091dd22fa250a8eed11b047e1af4178806f12fd421e12187b6967f2cfc3dbc7b722a53e2617c89469c531c3c3ea47eba36625fa1d4c7070b861fac7f3911b0e0e1ad42e1864703221fac3f98f8f0d961af42d7897f00ba01cc038806f00da46cc7c490851dbe03c4483864905923fbc1d4846313110ea60c886b50b5201844c9832b07ba0ea40808e289fdf0b2436b826b1216421c47b497f80ba022a3f5d11b0c8e1ad438385c31f1e1fac0438061132625fc4c986b51fde3cc41ee83a90c2a0cac7468ea306ae39ea4bfc97f07ba3fba3f5c7070b8606447c786cb22060174045806f00da46cc76f80f1120e192416487eb08d201844c947eb9f1e1c1c2e191e323aa477403087eaa3bb18543db8e3e8fd71b4c0c886b50d8613dc2d4849f096a0f741d49039120e424c3f587e11f0a198c4cd4bdd97ba26228edc2c9126140d61e28966931b16ec36586c900b204048784913931a0fec4cb47b78056041c08087b68fff244c17c88f68f6f46cc04547078e0e191c3ff4707a2d647948ee818b206a1b6427887b70e0e01fc8ed51e589ca46d28eec06109ca40d44c985550c8e0f8c74951db921e025405751b580c2477a8b9c2f91289454e0fb804b234543ae36c881b22a6478a82fc6c301f23ff4054905f00352cfe2db8b3f0d7a1ad487541cf83ee01640e7503580c240d2875c2430332066c7d386a301163ed403786070bea127426550b9878a276a81acf8f0c8e43aa804c3150f8a24bc3128994846f1b643108467046d3786054905e8c8f0184361864703da2912323c6b50c8e25640c885a90bb2427a323c6b50c8e06448b98de0930724044c188f09bc307d429e8f8f0afa24b4229464783ea14f42a8807f1bc215c42ec85bb0c8e25cc164891f124642e4804892a8c8f16ec4b980ad0b7616bc361916901e646d44be8fb5012e38d481a86469bc33e3c8ee892d859219268ed892c815b22a485c80ad0c91316e4168de11061260e4828c5b121102764988913130602744cb481b906e09ac40d51e3935209ac489477387821dca8eed1df08a615f28edc26b11e1453e26d914ea38b1b544e951b583161b647d784f09793062c5e45169a36a062c36c8649123e248c47883bd124d3bee31189791306418c77d8cd4a06b1fc42fa875b206a1172324c6230db22f2432489570fe21ee48b44bc98db20f2c5e4409d813a44c227cc16909f1427e84f91dea2d70f3c4b8509f9f1e47144bf8993a3b625824bfc6b50d8611a4483819120720ea42d44907921209ac4c945c3a3ba26821fcc5af0d86119c23686d90316241c1358095106e26244c985c31ee240e44bf83f906660f1484f899a920f062c2d786c312123dc481c8333067e243c482881b120e0f3c04b83f913a612944854959a3be15c48f1895912be25642378469130e45ac4c8495988e211b48e4916b12b1478e8ef89a323c3258c2358465131645ac4ca51df9f1e477c4d0847112c1477e135890d08e224027c7cf8f134d4776135890c8b871b0c2e18534a3b709ac48051cd8d8647347da51cb84961af48e991cb0506006a587c00f161d455635e86b522a9) (ReplayFast.packedGroup 6 0x165c1d3881f1d5620bc840845b10660ccc25191c4874f1b6425883a68bbb16ec4918623097211c403089568b2f1af42d786c3031a0c0c7c3811b05de127c0ac917f13a5113e09b807d0b7640d40c5844f124e188c16484b900c2472225cc6d91d5d113e0c586d90b7616bc233859509e20b243da87b10f3a1e0c030844e838316ec2d784b8826f02b403e85bb223616bc36189a3217226ac4c0891503161b5409b868f02b207041818839099b12c47ca89d2838302b488d807d13561a3c2dc85b707521b2c35e86c90d861dc412782ef0a2a06640b481750236049c1fd85f51072283c2668aef131504de03e85bb122a26ac88d89a321721af42d78911132a24bc18a80eb0b2e0704162813702b20bbc179823d22a615e42b891e1237d04de4d189ab223601f42dd90b9132a24544888315125e03ac2cb8137060601f42dc85b722360ea43b8824f049614540cc820700b2472a09bc911134626ac36a84d50b7642e435e85af107204dc514837d0f62127483c90088383446c03e85bb217224544888315125e03ac2cb86d50316260435e85af03820bbc18188390962274c19a85c980c2258a2cbc18b09aa042c08d871910721ef451441c1925e1b540c5827502b2418c3a687b9038213bc4ce849f214513061278249061a06343ac43ad85f20eb21d3c65f13a5059e59f89971f6902b603e85bb0b5e039407980f1074e0ad405682c923b624ac48e8923124e1b4c26a818b062219941e284670c423ce2056d11b075201f42dd80f301e20e9c2d780e5056a059c17a80ad0bc20eec260818b0b2e1654493459783161b6426a84b90b2a0eb44a045958db24492056c5bb0b5e15442bc8959015a45a2142c0f1033615c4080915282cf03c4076828501e616bc12781f30bc20eec0b384c1a3ae250c4d290691255059e07980f10b7616bc26a86d90972130448e8927062219943108a9102cd13060c980f30b7616bc03087448973018404e42b5934626ac7c485dd0daa251c4888995125e0c4433282770c4a1f1c3f2874b0ea642cc15a43f989b60eb6332874e874f446c03e85bb07520e9c0f990f2826f268c85c8136874f09241039016826f268c41c89ab1302245483b8a2880fb1ad409b911b07f213140c887f300fa0ea425c8759049206641d381910d961b2435a85a90212018450783ad07b90e9e88d813703220ea425c807d0eb207bc124407d826e0fe40c883a9202e0044260807d0d6a16a427b84b7074d130688d813707f21ad40c887f30b2a28740cd8f8f01e2192416483a901e6241c0b984b9098a1a0410d86bd0b5e44248428fef1d4208f4260915d072e07bc6418e1d1c2e385428f8a408b2b3e3c0788649059204048a98061213e447225cc13707f2446c1d4890a87f31ad409b819122360ea48f183f90b9212e43ac824b049206447ee814b03de042225cc6b51f1e16bc07980f1120e192425c84d90da63fbc8b989510e9e25121fccf8f23c604dc0c883a92236206c1fc830d049e092c3ac80f301e2241c32482c90b2a18542cb45958626188426c86d303221ad42d784f7093e12d47f789511f150fe640d8f8f0752446c10d82d70eea192416485950c2a0fe412481ef191239146e6859121b23b940f987d72186390a1fccf8f0c920b2409b911b0752081c80b83f9047a165e0f78e1e87f3081c0c886b50d961b2412782e7030a0fe42cb499b815632222cac6b5026e064488d83a90b5213dc25a899b049206641d3807d03de1b2c3648f530212048c0308f0d01420f7203ec17302f601f476343a78b2a0e9c1c6499b826e064488d82071ea607bc35a81370322446c1d482071ea616a436586c9049e0b9c0808185075a165a40dd1e30602206a323c6470561242e182824f049606640cd820718b613023bac6c3059e2d022cbc05901510fe61d685a8826f1ad47c783a922361af42e186d903160fe409b8597031a0c1c351824b22d6127c3ac84ef01e603c43da89070c921fb416481668b2f446c1d48f8f07f204dc2e186d90d86206c8db810f05ee3e645ee8775059e03c47fe80f9167609d40c581f90b2e0b6c7fa8757207e1ee48aa849f22d613ba3bad11b07523e3c2e183f9026e46dc40d82f7021e3e645ee86490c460b2413b87750336242c07280f30562241c23391a08eeb0fe47c7911b075204dc2e186490b5e46dc40d82f709aa1b643118f7f021e3e645ee8a07050e09dc164818b049207e43ba82db18fe1d5c05587b9236a13c2485c5af09aa1b648db86231efe1b0c503853504ee0b24188818b121609ac04a8afb1335242e482890b012e2bee57d9081120d281e2d786c309760fec4cd8fef120d1dd613b8f8f05921b2c0fc859704321dd416d80750eaa1d2c8318907020e3b7a4cbc19b049104de2e186d909aa16bc36191e3026e06348db82f90cca1d3c324880181e22cec3acc6cb0d92165c10c877500ea06123a7c3110c460b2413b88010e9e1d640afc2b102be0b7a09bd1e3061a092c8db917d03f204da1fcc6b51f1e446c1d486cb0d7a1b2436185c907f20c14127824b0332066c2cb8207132e316c28a8a071f220b24522864898b71af435a869f0bee0bbc08f9010940f446c12585970d6a1af436586c90a2a14d450383df1c6225c24cbd11b075217241fc830503de093a2e4c6bd0d921b0c0c6811b0606422c0a782ef040e))) (q (q (ReplayFast.packedGroup 6 0x1c567a4885311b51c46466826f13111c1e7bc88d28df71444028464780c6011c02683b682bb00ec195415b82ba056c32346f18d7a1ac42ef468f8ace15bc048466d8d7a1ac42f146698ada1594048466181e20b0a32fc5690ae20242004c009026519160c886e50b51189602583770c0f00c403145dd8a820dc42c045478b1e08bc86142fb901e220417d886c84b7096c0e5453d8a3e2bda1d0c523074113ae3389084899b06443f944c58b6a401a260c62f137912fe2908ae2897719c425f43fb8c5e0fea241c63720b5113e2a68ef8856b009c8b14285850a0ad2226c78d0fb1112e29e85270b0110162028e6906ba39ca202c36306aa3a1a1fcc35506c60d7c74343bd9cee109c20c8cf88397012c0e543a7874e226a1d4c1d91b190e9e44c83c311210e8628f851b1ae10cde28e85210a4639fa0e5c54703950b863bd8aa4856b22344448467110d0a168d8846908e222aa13fc51f1e99095e78b822f194208b478b41c1894a27820b3c5231f9d04de06484428237080408d830305e104461008305048d042e33181110956120a068ca291d4e0b8204ed081099d02061ff84d080870ea488d86c3008606440408801223601f4040804322c238ac4b9809d019f0b24490409d8b76064435a85af019e027426287f32352260c18a809512ce25ac4909131127220a413b81872375033e36980cf09b60ad40688469127238dc48f40d18c42136c36990930fe21fa43cf90bf12722f6448e40cf927a248c71b8978815b0eec2f0408180fa0ea488d86c302ce070403e804322c238ac2dd85af12e6027404080ad07822552056c07d0b76010c7159161038225cc2d7809d0102025c26d86d30b720d1c05682c9123e23c44938335062a188423483a10f0a1e1c3ce86af0896198c1f28929214612d430a8e8c815b1ad403e85bb008638ac8b081c112e606442d7809d01021b4c05691a909ee3cc424f84b523ba249c484895b1062263c31187fd0602198c34640ad8d6a01f42dd80431c5645840e089730b5e027404083a92236260c0568f310606185412781ef1c7d02b64b58315012e136c36986bd0b5e18843309093123e20a43f887e901d6061c3cf875b0f8a1bec22690ad0cc6042c1f2837d093a2572040c6d30d7a16bc482892312f2255c18a8623059203ac26c84691df6191413a87f10fd21e7c3e2844d0cc60f94383897a808701f488d83a9015a0a1409b897312de1ad435e82cf0d863ff407885b71fea03e41de91cd0032464c34e849f1f4e0bd414585bb148a37ac78583a704ea069c36c87150f6a1ec43d987430cda40d43c187510e721b640c580650b5e034479b82570086119c236898f09762612021c18b012e16bc4e987511e6e019435e86c314460df4021827f1065010e3a88f370622062c26a80cf09d6043c04090550df619a402186f084af20b44bd8f5f097625da068c21b104a250447b893d019e025412b90ad200e07e47b6833704921cd40c986f701a20a9a1dec50d033640fc12443a7831a0c1c1d3428592de01f42dd903522360ea403e813707f20a1436c818b0b7616e42db85af0d86113c16488f1124624747da83bd124e03cc266892508da13c43d887830f56401c199845d07ca101449484a111d90ef603e88f10b76248c36c818b0b5e119c1de8061123d113e88d83a900fa04dc1fc8285015a16e42db86c3098203cc266844f0b9311b44b4444fa3820bd4183844f123a24947cd881e898313042cbc46712d51306490844f8db2062c8af84f0874f1d641254285850a0e9a1fcc137015a01f42dd86b52236268c85c8981122a13540c58947125e0c441fc844f132a03ac38c87a120021722227c92f1222251c03e85bb130216e42db911b07521af436180f3074e3ed4266898b089e1c442608f5f1072116418385f51f4d130635e86b5093e12bc35183071071113e35e85af0d861d443c190070666117420285f5133a3e9c17a907287f3043c08a8839133a0eb61838f3c874f16e40cd85710492073c0838758838301f488d83a9060a1dc4127824b0332081c62d8fb4826f02b488d8305075201f43b8898d0c0d02b688d83a90d8602b409b84c1165e070213fc1250939070609b807d0b7616bc0e089a323ae2694495894312fa0be41fc41c1a2360ea405681370982066c03e85b90b6e16bc361818b0382111c13f83a7099a0eb4164844e899b0fec28a43ad875a113e48e892505f2199441a43ad8db2135475583ad127d0e9e36c818b0b761b0c49887eb23b6188c7da891308da3aba13fc18b22360ea4260819b00fa16ec36190b913563e247da86d507f6251c4c58665095a25fa0e0c18b09aa04dc03e85bb0b5e09fc36c81c1056a40d431084670db213542ca84f105921ec485f891c856b25041d6892684ff0ad44ca80eb125d04de03e83a922361b0c09b8167859e3ff407c827f02cd04de056807d0b7604dc1d389a512560c4c31182c9089e243426685bb12fa136c8eb85af0d861a3c22d8333200e1e143c387ed0d5e190c3318551133217842028b091f69113e1d3807d0b76113c266c3bb22ae22a2227c3a7121a01f42dd897d132204dc49582c923ae16bc330806112bd0e9e09b80ad00fa16ec1d4911b089e40d40c586d90b7616bc3618975074e0b244788923012a165c266881e874f062c36c85cb03a216bc36185dd012e) (ReplayFast.packedGroup 6 0x190c28c85510e7e0a9466a8425054600940ad87050e960abc158906303aa14e40b180e502ca039c3a785af0b9a162c27a80af004a261c4d089910bbe1acc7b8908107ca26642f784ab0f7e1c2406a40af91ee0eec05782550e7913d621284b108e20354714855e82b70b2413b815a82bf1d1c3a8815e88a3113c05388cc87131834302851487070c6c2e286ce868b15041a34005800a136c4b34341805a038a092c125123105ae015834082d304740c68150800b00141c1816b07760d14228880109aa26ca002c34508a20eec400816b09aa248c1a286b308a20e240b48005201e1b8c36f861088a31e2c0b5c4d912d600140b483450dc21b941dd83890d6605ac3088383100225521d7c1ed0b090e2627c879107760d14400867882d305a426b84d90712263a0b4c169068a1ac400285f5075e12640b986b309b2135422c89e882d30d141dd86b1000a17d41d7849902d213d21d7c3af096a0fec3c543af87121e2c1a280050d2e1b9430a4389868a00142fa86b31ee10d1600283bb0f4a19f41a285f50be20e241d7850708b10ebe00285f509a61e5448f4389800a0d142fa867d09a60eec48f83af0f450d1633e87a5000a13541dd83450a5614941c1904713650d161dd867d124e134c29a8345104e0cbc28a83891dde060422886ce924f1e9427c4383800a14ac29283828cfb1e943c54127824e19f417747a587762ffa228c6bb08a21e92491c8b11365105e3eb913c8707105c1c1491f906617d42f8817d08b124760c8904282d712d4840816b09e9200635a86b310010d162888345104d2466090801a904f14d41d983b7071205ec3f9c8a90a291f462a08aec8a0f05cc0bd850709391e960ba83b109391e8e22b845502f61b0c1db479589ae135426c8a190d863dc23c8c4d909ae279a3c7c6e117fd19e637384d70cf20f344d8467989ae27ca27cc4d509ae27c225bc6e1096e13e4275432f8cea19e428a403b80760cba3c5c4d909aa27a2317c079072514fe29f862f0a291dbe36f85e28c8f00dc413462b806a068a2eec351065911de3d387d088e73bac48c444d82920e02225cfb30649105e1b0835f18410e0e5dd836517650e060158826868301cc00d403980e2006a002c039000a310201cc341140a2f12002c381170e0d045e2803909b21354002836b18562f7c31f838308ee1e9c3b7400586822f140188381170e001454c829f15aa0fbe297832c871701b40398eee87030d045e280310702310429390d4870300e41c0878b0ed61e443d38341178a136426a838317be0dac6158473082a413a1c1c4db09b22be21c0c341178a00c401c84db09b213541dd83d10b960e04620852706ee07d42c085850896177408086451152191c5044341985600e40028a9909b2135421387a50eb900e601c891d178900e66158365070500166238005178a0e2c6208c2b00722fdc1f78ad906821e8c26c84d5082a11ca1f7c03917ee163c0028bc507163104615852706821f5c01d835106b20cbc5ef8433089a07cc2ea8ad50a4208bc2d3438b80722fdc1a0878b0703136c26a8c2b06ca175c1e8434189b6135c77583810b1e311a01cc005178a00ec01c8439188e057450e8b0b07de2b546208721142e413452e4039800a2f1401d84d7077630dc623803902ba0cc4286852718821744615834113c23e5c20b8c16868330dc26d84d5185623dc4f189d713f2105c1a0838b182e13ce05f801a8073311c2ea8005178a10cc01c90a309ae13541dd89f113e61b9c279444d8a822bb42c183f18c563dc201cc005178a30ac623803b09b613541dd8039065a149c62085d106ca26d44d687f3136500e60028bc50866311c1f7879500710fbe1a88005178a136c26a878d07a217441c1ca05188100e620a8c1709ae13641f883ef154a02c42f4828b16c9001648e800515aa148c01c826f04e23f3a01cc4db09aa1e3a002c4db09ae136426a80390156297448e844d1882146c2eb83d10f161e343b58eeb0f261d841918003000a3b6c1c18bdf17ee0134039801b017e02f460b8b650bda0fda226c91d015629744e184db09aa086c11f8b37188e16442ea851f0b4e11341e8491d86be30aa48cc58f070d24562918a8a922700f476b4911901a24362848ff2890300bc0258480921726cc1e289ac92130c6431686ce920b01ec8a148cd80ae233247bc19109e923c62b685650a29236e0098a6c919b15341a5483d8f920d7441e48a98c66116a448c3fd1f79214e287850b0b050e4605d88530721023e120808e90c317f42fc86ce88bb18bc36785fd08b9214e04f8ef28e7b08b450b81df0e791e3e508878f07a120e68a6854100a2015c77e478f8f1e1d8a419c5f30be21b3a418c651223d20be2968618905b19cc17948298daa12b4332906b09d118a65bd8b790309189e31486270a29207e2de85fe903703c40c8862d1f760b440848f092141203e168880290030cfc799817b076d1ff61ea87f38b761b9c2f243cf8db60f3a3f5c38b07710f3e0c583cf09e11f1e0a386a28f6707fc56181d5183d1e86315845a8813102424e479f8a1e144c208801706951e1608c887c8f073e3c2378bdc8ef7013402e8f408eeb07bc7b347718a5e0cba08cc26b10c1037606e80d706363ef40c2811920351d6600d8fbd009609923a2c1d303ba363a220c4451232110239cc61d1489)) (q (ReplayFast.packedGroup 6 0x2e5c614817d030205bc0bb81ab052a2b0c7e581ef051e18a20d5c00d172e0a5c5434083a23223e2006c31b062e44245f38c290a3e07fc18c8a71149e008c03482e1150e02cc00685810d36306c0978429103a208456e81ab1fc10036614831b062e44245f38a71149e0b84543858f0a3e00342798c0b0bea008c0be818102de05dc0a8842d01060a4c31440838d360c5c4188c1f06161854417821b0c722b0c3d98af1032d003618d831722120b8454380b314e2293c61481ff0a762f440d6869b0b0204ac00681b1035e1612006c31b062e44245f380690046163c28f800d0dd21da43c086fd064e213419183871daa020c20a8c0b06a211e41cb821b0f3e084a2c2c319063623ca2c0c317061906b65438a4f03fe05bc0bb83190636054460d812f103a06b441042e197ce30a4360817714ea126c60d8435181611ec20e82e08a6b094c0fe45078a2214342c144f989c240b227ac4370a560cc2279c84d0bda1cda24ac02d09e50f2623886db079243a2057c2f9015d08461088075235d0fbe51e8a3287b3147c28d8ea4871b146c6b942e98a120d3216ccf0b1d890a9618d86e70b7a1b3a146d03b029d09ae37681b484ab0c6418d8277117506a612a828d14ca2d140d48a2f177e0c5c36586b906320c6c5dc85df0ba623fc13b88f484ab09ac0d48a2f062e0c6c12a82d903ea0a9442f42d9956a0a34532911316890a960d4828d14ca2d145178319063609dc42e425584d60a345328b45148e06a45178b1b04aa0c5c18d824303e62e2c16c885e851b06a412a81ff00fe092414681d905490a360d48b1b177e28bc0df87330e5607fc7f18ba9051a2eb40d48b1b177e28bc0df8ee50fae095403f82490b22086c36590c31772058c16ec3a516e10a360d48b1b177e28bc0df8ee50fae1cd43bf859104aa086c76a90c3072e2dc45dc41a984aa06a455a823d1716449c5a282e905b906a61468a4704d606a418d831722122eb45df858f04aa086c0ff84bf06e61c7c2e987291dd62ee47f18ed517520e5c5b842dd852e29e2135c1ff03a607641528ab4835307fc18c826b03522482135c31b062e44245d68bbf051a291c860858f04aa086c1358373156a08f45c59127168a0b743ee870106ee0ba453c4377803e04b404142dd977e0a34523825504360c6c18b9109175a163c1b98ab5047a2e2c8938b4502de05dc86184ff17862ee434082dd03e6053c17d43738a42448425f42e997860b767e581ef051e2daa152c77d17710a3612a823f156a29c45c5807f170909565df82a51046291c11a831911860c5c462831b0426144c1088019051a0952152cbbf163628bc1118319063622ec18b88bd224e095613b8b4483c314e42af41638a820dc40f985290b02160c37185e282c303c418c86cf05860ba4341415b8b2216aa05bc84313ca12c44f1406b83c2058c099806b0776056c56486c903061adc26e84e30bca175c05b81e704ca3afc47385c2816f058403581630266175c36486b7077617940f0815b1592138c7a285090a16467c2d28bd5016e2fb20f0c06b02c604cc2eb86c90d6e0eec2f2815b1592055435f817102f2058411f8243173a0bc40a98ea082c301ac0558a52822700f41f7406b980605845db816302662fc46018161176e058c099851b02b62b242a9802706461d8c37c875f03c22fb40898a53054a2cac0358254854b056c564823f232230e2089c161176e058c099851b02b62b242a9802706461d7c3b186f903c22fb40348113001230e2089c161176e056c56481630aa6009c08986e91e0e01145ea425582c22edc0ad8ac902c6154c01381130dd23c1c5ea8c39008a00220f0cee502c22edc0b181330a36466456681e11656294c61a81bf04d644f20f0d199159a2cac52982291869058e0ad877d159105860ad8ac902bf14bc8a3415b82be2edc62182550266147430f815b06a207840b085d7180505860af8375176d056e12a861f026605840b18acd17da056c26e84e3186a0a941ec8c02854b1de48a0425582be28145db41e182be2edc0ad84fd0abe1f2c3ea876b0e4e065c0008025151a466c87a8bd5181e0cf42248c1c82c346040af8bb702c63b3c36486b70bc5057e291802902b6057c099861f032e1c943b38bf10645057e26e84e302be0de41ed415f89c6058c26f815f1e862fb20afc1611806138c5b88bd50a4600a40ad839906463f3c3af81d10ed616b4582804b0a8607745be810521a2057c546416394a6058c30f81e106f202ac60141e183c227445db84dd09c6300c0b0890a83c3058c502861e82c7294c26f84e302c62edc8cd8bd504aa2fb461a84bf0e421bbc502838d0266142c56d81e084ab058c5db919b17aa138427182550a3a30e40998373234a0ddc6018c0f183a0e641ac844913750956529806902c62edc010815b032e30e4392919b17aa095408986f7008a002458281ed0c4909565468135087a2b620b1ca530042056c29181970e4a1d9c0b18415092a30e20b1cf6f186905862718c0322e20d4c0998b7117a9057e14c8b5882b708bc61a4113816a02cc5ac918f181d039e81e8196815f0b2413b86230cca1b4c0af873f0fd21fdc15282a319aa190c346868b004a109428c80af0eaa28e416f82dd02c2044c2c882250e9e173406a86f30e1502be33286d304ee0b240af87f70d161a3424f86230fd2) (ReplayFast.packedGroup 6 0xdac1b883510132064c19b838714363f3c73980ab19350e1e1b58371013200141b78351009a00ac00d807107ea39cc6d38e7f070e37621fac3370552378c10e8fce855308bc7e74217994a175464f40998232026410b809f055200bc7de42a986e20dac0268d4b1ad210642138d63092a32ca10bc09906d60dc4026826504be0aa46a58d69042e106421388cb1ac632cc10184948553013401782a9003502660268099005e006c08c8fbd04ca097c154c20322350466154800500c20462154c36f06e2178400282a380c2226a04cc36f06e20dac1a88d4b0f3635c41d0831f0ec61be404c82179ae201341118a1b1a5200e6015803881330dc41b78d5d009a169c2c78d5902d610b2002c36f06d60dc41a8804d0e6e1aa463e873d07421e042ea80050132075c0e98705042e0c7c3b186f90546009c15483f5005610b60558c6887eb1e041d083f50446286c01c8d2887eb458c89e873b1a520e8e03d801a85530dc41b587370e7a0a8c013835106de31f41d086a9000a02640e981d70e0a085c18f87690e1e02c406a812b015644a463442a386e21cdc002809903a6075c3a88704842f109c3a84099800a0dc439b8d190dee0dac39e8781045e0dbc63e8351142217541d087630df244f46bd87451b36169c2c7873b0e7e0a646c082e3042e09040558c74800b076439b81df06a20dc4354836f18fa0dac39e83a10f02347454e81e30e0a175400280991a1208cc151831f0ebe1da43b087630f261c3c37786f90b4e13fc52b85010a0a16342c586810d0e1a242ad8d170c7218ec30a87e5085a10ec3d68d13195602d41fa8027090a035204cc3710e6e078c38281df03b20dac39e86a901320a8e213874681330bd41a8873706e21aa41b78c7d06d61cf41d0878103be076454e81e30baa0ccc18f826d0ec61be43b0878d0dde1d7c00285a709fe295c280858d0b16156c31e863b0d5e1f943c387410fc20aa4151868d004e02cc27383d101320e8a3c0c78103b2077c68d47819ae2074c6e1473786de0744406852d0f2a07646dc879503b20744406852d1b8e1e542eb81d90f160744406852d0a2e067410d837106d61e041a8831f0ec61be489e8d7f047e02ac39b479583a22034296837106de3a640e8880d0a2e1e2c1a8837106d61e040ce852d1d4a086c2ea831f0ec61be489e8de5047e02ac653478b83a220341b5878a882f3b9420b478183a2203429687810f1714b477681d91b551e063c08dc51b82078c2138d93020a330a3c0c1d703b2390c082877f9a02109c75140f784c23f5412f861f0d86151407b8fbc8eab423c2684751820a32ca3a5c01901511d1e0828caa8e8b0a8439fc105197d1cf639e8d0b03b2352a39ec1df03a6369a39dc73b03be074c6d8473b9ab20764687473783b231e230fc5130c3d1cce1388269121d1cae13889708b9317244b745978b2e25ba203c9d9011903de1a180f708b2101c28a470b8a3614e458c47058dee341c0ec8d388dfb1b7c2f246f783be1d12379c5bd00851bb674981e11b651ba61278071048d1a5e11f87c08d171d843b186838dde1be4591855e8cfb078c0ee8d688cf3038408443cf86de17821dfc09708ca0efc83a83ce8aff114c2bf8e3a8c87062c86946298dbe3f1a312c0f100a5155631b90a6879315541e4461f840a1fea308c2f904ee41cc84b906285b30b647df427b885a09ea306d027142d18160ec85d3046a06ac399873b225917c60c28107057d17be12881be891b166424683928bdb0e9446645cd8ada189a2d2c5110a1a15f20e4c1cd0392013c779415d887205722c2cb13074a0cb4007801121fa0d2a279cf250fa909ee2fa8487082106c60d88299054237ca0d8cceb052a333a0d7c62d101d06b63db8f20801b07fc0d88b97184a09ec0d78ac30a4206b45278a71164a08940068c1f0f66094c2e99028801b30940d78ac303622e5c0d68a4f14e22c9400681a903fe3b3c5fe8387844a14840e982530baa40aa170c437223d06b661281af158608e401081ad03fe0c5c18d81d3097e1c7c3928ee50e0206ac592910915c22f9a0d7c00d035206c45cb8a15149e3094489823d164a07fc12981bf1dca1f5c10d827b21861df460f41ad984a06c45cb831702560c2410d830d0d0207fc13d81ad158614840d78a4f14e22c9412981d31dc616aa0d7c1ad15860b8418b8c1b02fa06040b78177063204bc5439071035e2d520d6c6c105c20c5c0d88b9702560c3435c869d18360c2400681a9142a08f45278b25025e06b45438519087a2b6460f42e183622e5c18b812b061a1a6c614427b862e0c6c2c8858f164a44245f3427982a62a7c0a741b1985206c4543829721f62d52109d17d104906c600681a91d9a30a2006cc25062e0c64614800d15ea2d52006cc2902fa06040b78177001a06c4561852d006a27ac5cb828f034607bc31441b1801a01fc18e819311f205f40c0816f02ee06be14881050c5100360068b250b22147c0ff8a4f004608a403381b10256437c0d786fc836300345928a4f03622b0c14a8b9700ce08a401185910a3e07fc10981af9dca43640df827b04f21efc0d786e884270c5c3eb815b0d020c320d8ca4f004600345928c290a3e06c409581ad172e04b440c8a86835b08a40ff8317061a1a040ad81ad0fad06c611481ff21be1bf40d6cee50357094c0df400d801a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c31282eb06e214b432b8217033a0dbc13dc52d054609ec166887c84f714b413d4217842e21fa175c18d01ba0422151c2f51d42475480f909484f7387c71a8fc11335085e13889a681ef05b4084409983de0674026802f03de0404083810504f60c6c1c3836f06e217841b58217047e090c7ea80990a9a3b247df82d91eaa41bc406801b07fa031c17582a30b521b8407b8989090a251417c89a881ef3884679827101ed0a8e10b823f03de09ec7ea838706de0dc42f084f304e20a8c1d38e9889e7085c026802f03de02642a68f5504f608fc7ea82d9020e0c6c080906f00360dc41b783871d8a0b447df83fd0bc226244d389a1238e11b474b44859cbe33ac2138e4e81ef0a8c43b84271dd9026610b823f009a00bc0f7827b070e03dc1308509013111ce0028874885b09c443b4217870e0dbc1b8821681331ad404c43f58636027c03c8184842f17844b882a3042e02ac74c43a386022522151c5d70ba63a6a13dc1ef089e00141b783710bc21e120edc46d08be22ba04cc0030032004c1b783710bc2001402687851d8e09847ea86c3069e194c22c82d501921552036c36f06e2178444d401d847a2f3a001c00506a2026400e851b00da076c2eb83a305520a8c216831f06a2001404c801d03b60e8c151851b0552175c1fa806d0846000c6338d1700722c741298d26800700741fa842708320d440ed83a3000a026428d806d0bae0aa4151842d1eb2000c2428c5518da318c625853904f610d42af8c5f08f211cc3e54485803a0fd4213841503b60e8c1a880050132146c15485d700da00e424285910446430c3eb87d91dca1ca4377806f0ac632ac31f81051a0d12168768cac885b1d8434586ef0446157c29c8c55007234121d1c09903b6175c036801d0a3600141a883a31a3614e42af87d30ece019463580391a56094c58e43a38132076c2eb801d0a3600141a8802914221da43b087270dde285c3c4855f0a7231dc01c8d7c83b70fd40368099003a146c002836f06e20d442168d5f1b6e00a429c83a30abe076c71884f30ed21c9c50b8197090a414a279c51b064a109c0828cf487470dbc6af80290a360d443e987d50ece1c9c1d18197090b00e4768442d8a3600141b783510ba610b468885390abe1f2c3e98ee50e521d9c0378d2300720194630442d8a360aa21fac06d0132007428d800506de0dc41a88e2107ea3a546ad86ed045e00a489f43f586e20dbc710806d0132007428d800506a210b46b58dbf005214e42af83f50faa328c39380391b6a065a216c51b000a0d4415482a31a2a319458e825300723492151c5d30a3608d4345806480df088c216406d813201b4002836f06e217842e982a280db0134017801b0132007428d800506de0dc41a8806d1b6e3a5429c806f090a15843e587d31dca1d9c1d1816b00e23a446ef88071cb227ac74d44858c7e38c41c38e9a80df02641b7806d1b6e14e474a804d005e006c00e851b06e2178400283510abe1f4c3b383a300e22f8c0378ddf0c7e094c71981ef10cd0e8e28d8065194101be04c800506de01b46db8539003a146c1a8855f0f963b94026802f00360dc42f0816b00e22f8c7488ddf100e094c72c8867123627ac0f7865680db0134017801b0132007428d800506e20d442eb83a3026236fc27985630fa61d9c0328c7700de01b424244f38c7e36441c38dc6890b07fc3ae8f0d19810e8e04c85d7009a00bc00d801d0a3600141a885390abe1f4c3b38065074601c4037806d163a0c8c1298027166233245998f0c8747146c1a885390abe1f4c3b38ca306a21d746288ca900c23f2a032c023064500761b7836b003a39d40328ddb00720e8a1fac4f30b9d019604c836b003a36a429c836f1cea00141b8835104a601946a683370b9e08743e587d50e521c9c774819680cb0dac00e8da904a602641b78e750bae001403283a381563272032c04d005e006c1b783710bc22f8c0308866803b02641b783710bc20dac2e9801d00ca086c11a822304660e8c6908c7b1b9e27ac6ee43a386d60dc401c8c5d193200bc5e78c850c7e27fc7c186568073013401c4065803a02642e9851906de00141b5835107ea14e42af87cf0df201946a383a314ae3512216c2530b223b9c00381fc87470dac1b78d47009a05ac0558c5c80cb026400285d30a320d4400e83f50a72157c3e786f90f963b941b7836b009a00bc00d8065085a05ac0388edd090a295c29a83a2890b39bc3e18dd6885b174c28c83510a72157c3e786f90f963b942168c970356375c03d8e191cdd10b62e9851906a214e42af87cf0df2295c216807b01563252216c5d30a3214e42af87cf0df22bcc2c880ab18f50fd628c836f06d60d440268da31b4a342c017801b07ea158c3e786f914ae368403d8d790b222bca1fac63f1b0e36ac1c3c1ef2191007604c85d30a3200141a8822f003a0e1c0cb401d809a0d441b5836f000a026400e802b0ba614641fa8da30a72157c00d87cb00e23b946eb82531ded0fd6012804d06a20dac1b780050132007401581a906e20fd40988cbb1e1e006a1fac22f06d60d4429c85cf0f961f3c39486f91dd2295c12983a3805601340b5801b00e2375200ec22f0a320fd450b819718e2325c00e85390b9e1f2c3e787290df23ba452b8253192a0e8c63d43f58ba614641c3c7230d061c8204cc00506de) (ReplayFast.packedGroup 6 0x171c8de46ed8a8607b47c946d580e638e2001c36b0006044c0fb46a79f6e26ba34cc9cd107e12ac4e3467b8a7214740ea8560891f009c37a8324877b39dc1de848e8ce319dc33d88f0893b1ccc3c24497893a125c33884d0885b10b44c446958dc64312349c62305923352346c6d909d11a2e33983051f4d0f9e310914507cd0b2e2ac82cb1791133637084cc8d0f1bcc2ef46838aee195a33fc3651cd90cd619a84c48cf30b4431690a08c1305e4367406586a60e640328f1b1da90ea60f183a8882f105c3f146039ca20d5c72d45f19ce20d4c1b08e8a8baf148c8c14563854233ea2a2c523032d14d678f8324836f14ec0db448f99f6108474e447383163b2a228c37907c10aee15d81cc876735bc14c8e0c87431b8c7e341638b760eca094c0a70d4d027604e887481fb0634846409d800609b44654003813a21d400183b50bae15541c188cd08e60ccc07e83a5208225d207ecef507760f544b780fd0db225ca04ec87500060e0c1da85d7119a15542398333013a0eec1ea896f0daa03f60c5895504f625ca04ec681013a0ed41c180030bae11447eb8205041e15147fc88cd009a3bbc2f0816300c600ac016824f072605a4186409d876a0e0c00185d708a23b141d088cd041e3fe42aa831b009a018c240802b049e14d42f18eef20821b9c04e8edf091e04a204ec0fd031a027229ac481009a018c015824f08a23f5c10285551d8a03f41d0820f1ff22334239831b0e2e0f542b18fc70dbe14d409f809c8ac7141c2ed86cf0d2a158c33f436787960d9a2ebc38300060ed48328b710aff3f1c37390d68ac7122422c45559fd641948b34473841e1b8c23980a716e23f1a239cefd1ff211cc762454580223f4229ac0fd0be237ac22c41298026004409f812888e70fc46f58fba88c706c465a82971a5d113e832891704c9027604e84d0882334f40ec8d08876b21d413489028763458c55d43a786063f121d0c5490c6e2bb216ccd7303a63712154c47106cd0a8e4088aeb10dd09ee238855906cd096e00683630351085e37b8f690e09083e2dd91a6823341bc87840998a4642f203ec5cb070501b62de86fc800b17d430c4003823202641b7836b06e20d4403e820f06d60dbc1b8807d01321e6c036811900060d44082827b19e6001476482991c1d083e0e8820e80fb0dc41b7807c819341948de821680db018408c800301320dbc1b5837106a2041403680030552040408380190546032418d809906de0dc42f081a70a9a1f9c5c98249040a096412d838f01860b641c98eee85530a8c15443838e5621d21a1c50b17010aa6064809906de0dc42f0804d00be006c5c9820304910a8e0648003009a00ac08381010546006c8d989d885470dc41b58099019200ac001804d020a041c08088db08e61534764836f034e1f9c47d8fbb06a2046415182bb00320c6c42282a9030a0cfe81d808a855315340d387e7063605d412e82591e8e032c123889105521a4c34c86ce8553185485242a38bc209ec43e406d800a01b413dc3370f3638841518cf3084e42f2107c337055104661b783710bc22dda064c003023207a4227400380c20dc41b7809900060e0c03ec5e112e1000e001833f00fa0b647628f21019243341a184e101320dbc1b8804d00da1e6c718805f00363f0c14f8cf31bd6048c786407d8006083c1b783710bc20014241887d058e38c2001c20f06de0dc42f0804d000615142e3807d0769085e05d8260800709ec001801900260dc404c81f7000a083c1b785e1009a0e841a785090a223b1c10b878504ca05b408480d90c2e0e9c43e43a1a0ca1e1213dc36f1f7e09ec77a8061089d09ee2a6820f01320dbc1b885e106d60d4403083a11c4209ec33e887c84f7178413d8d3503be15fa1d0cfbf00c2113c7ea807b07620e84208837106de38c4227804d0a9a3d5404c85e106d60d4431282eb16ee2e4c7fc8ea108c6077c7138e1b1c8200a41868f590d021d8c37c84fe88c738c42f08d331d4234c412080ab18b11046107836f06e217841668216874301342a68f55219a083c04c836f06e217841d0879b1c62017c00d829f190e33ca1d0c8b9115a18942338463116a22940708fa2841f018410743838f360774718420f86e2195c1c181a7001235447ba8ec512121b94227854d06de1784026805f0c4a3eec5c982eb20b202f4084816d041d0e0e1b780030026006432283831d8e063406b81088707083c0b6818302f60e84001801906e202640fb80051eea195c1b785e1009a04243c2849520ca0fc41a785090a2215242088382874305ec0b680030032013433c420f86e2195c7ba8d5100c2083c1d0854d0a690e861b88d5100c20dbc2f083a08a6b01347aa83711aa23dd404c836f0bc2113c76289090dba2e4c7fc853500560c341274535813213ce186808b049d104636e8618876b113c0028784874300141328784841f0dbc1b8804d0022006400181a70a9a113c76280091f864164779820b121201ec03b820f20c21b741da900307120b642fa8410866f0cdc1d08d4d0a32352a242c6030c121452154c79b1f9e0a8e15185d719fd0a8e73985d51cfd09ee7118e3d1a6a0e84154409980c20dc404c880d0a5a195c02685091eaa06741b785e1042e0e9c151800500061e1407682eb04f50e9e7108e310c7e27242ea8e988547013440685091eaa)) (q (ReplayFast.packedGroup 6 0x1ac0b8829b0fba1f84375843b02111f8604d806b07d2138434d8b9917222e5422488948fbb0b14362817f0f8e0b041a281ed00111f1e162817f02e21efe1478108868b0d14162817f0f5b05c408446eb8d6e1b1430a878b0cb111de56b829f15350d1616286c502fe069c160828f185a0b14362817f034e0b04147868508ee2b5c04d806b05362d9c5d380bd20e2052c1718b39043a0d0404d806b082a10e45e3809906a20d541a28be088ef0b14362817f034e0b041478685013601ac8b680cd026604d431f8a5f18322d9c0a480bd1d520a2420a91870a222f1c8cf836315be2f8423b8f7a851f0b1404d806b1d7a462c3758aab051e2aca38bc7170f5a29cc14d8a768f5b0a7c1508b688e2f2abc531829d15651a161488ad68bcf112422090f715fd16865a3829914f514ce15b8154849b09341ca434589c2138c1a244af94fa0a645a544ab87d613842719167175512860ec856088fb304c5ed844188923cba20ec4df09c21edc7a58c18882f163c2c88abd23322a9a206cbf91672174c1118253082d0f7e38787de856b2f1c62482b517f10f0e38b8bd28453076409941a189ba138435388a6832b29441168ac482a32d4c2248b4a8137127c35f86b701361a8c04d83c3093e05c40bc84df083e41f423e409b8786137c0a883c30136137c18384d28137137404d896e82a341ec415409b893e1afc35b84df0882071c257819502a2026c50e8abd0d3a45bc7668ac10fba298a0a8c4df088205e424f84ab038e12bc0ca81710342179c2998151081a0f7c55b8ac1146a466420e8aa711be08a456841958b4212844708195112d168646f8195112514ce24f86bf0d6e137c2718f430f8e138426f85a10f6e14cc7a587be8b43137c8b783df0f7e0a642d090ef0bee2d4c3ee8b4c8b4305fc0b88651021114ce27084df0f6e3d2c2998c18834346040d045338fba2fe2257c4ab095e14cc0d04441895612bc0d084410a67018436486b709ba138c3a283db1fee2dd2220c4ab093e05e47f48441005644ec0314441893e05e47f480df09be068436486b709c2236c2208a0506ea1792269c96d094625d2258c01500c512be25787f7094225a2257c2c502fe05c481b44ab9056137c83d44a5979e04220d0c4df034241ec1e1447d89ba137c0e389f113fa129c4f141a1834220aa1efc4df15822adc3428abc8343068406f83c30e22137c250896c878713744b741c7838e12b425089f6838f279425189e08343127c0b8817907860544415849f02f205c41e181510956068426f847d07be071c252812f095e182c4fa846714a112be24f817902e20f0c0a8847d0d7e1adc34e44ab87be127c0bc81710786054426e8849025e27e452c84ab0ba604ca255c4dd11c605fc0b889c3021207d451a8195113111f626e84df08a3107c4fe89f10956212220fc4b1109e128c42343df8366127c0bc8171078605443d684dd09be138c1ef84af08a10f7e1e18a3109ba238c11a8a948787107c1e186bf0d6e127c351869d13d6298c3f38a948787107c54a84dd09be138c7b989cf0a6616844ee83c307be2a0a20fc49f09ba107c8c7847d09a6273c5b08c490532464456844d3883e463c26987e1232211ea3f0c4df231e13843d98f610a1a236c20944d389be127c20f847d0a6627bc26e8f7309c611942738801137201841c144b1894a12c44fb447d8d7e1adc34e88db126d11ee5ab82991589107e26f84e31e86127c35f86b709ba1384269841f0fc211ec5168bf3100e1a7435189eb0c160bd455e880f13d2238c4eb89f113f227ec112847d0dae16c4310829916421f945a6875305c63cdc4a7480f88f6137c2718f43101e139c5f4480f89be138c7a184dd2371201e26f84e31e8613744e78f730a6616844ee83c3237111ee3f0847b0fed20062d083df180d1fde26f896c8fc3127c35f86b718261f8434e86a313d62b043f3c22f11951f8626e84df09c6273c7b985330b4227741e183df17f514ce47084a311c9107e24f817102f2137c0e38153083e1f746098c1909be1f744f58ac10fc210a42998bb08fc308bc46f441f89be138c7a18be5083e1c423eec47b083e27823dfc4df15022a143428a7a8f6f2a6c3d9cb6705322b5a257c3c3109612944f941c789be071c0e0c7b3095e07023d9c8470942210a3d6c4dd09be138c4ea89d7094a2102228c45115051e96007913a838f137442484dd180a278a0d0c1c703411e8e36185fe835f0b4431681af0cb2150c7f947a180ee041c62b42b78a520ada3cfc5250ca2233a3cdc6df0bbd1e562dd83d320090f2616483c88f17149430c405580aa23f23c4d03b02a1085603d859d042916661c985990d451e160d38f910a860022052c0a500351dc60c588348ebb0bcc0c282591f91047625e811c8ea3021c04280fa856f07c47a741ad835a233424141a383ca0adc0d14157860e055a2cdc7511d8112262fe848908250e26782859b07111d46116822f19510c8601183208c1305dc30440658a3e0192165c6230595118e17a84628e8f00a448a474591d2242a2a2c0290a890e36291838c8813079c48842a589ba0a92090c121081116161b485848e8300f43b847138da61c4a140c63105011cfe2bb910e8e6f1b9c798411d823a063483e472b8046437a382c0f30f411bf64168308852734b4699829319611bde68f8d3e8deb) (ReplayFast.packedGroup 6 0x654099879f03470e1c555419586a20d8c2554151808205541c38ac4829b08e40b340418082002409981d5029a026c03583e902a206540d18a4917622ed40d78509233e2f045d584bf0f9a11020d7c15100ce068c5a3814d149202cc04d806b008204cc0ca800903aa147427e869b119e18e430641a38166026c0358041026605440ca800903aa147427e869b23160fa403382e1086e14ac8cd86390c3215842fb87cb16a62d5c257876b0881065604d806b06a212ac21b90e682a30104099831d02a20d441f58363078505460208009026607540a68193026a026c03583e902a2303421081950131054618e8041001204cc0ea851d029a04d401280b3013601ac34d83e904c60c9404c875f0ed21d843b587270dde19ec31c8151119e14248cf847d047229342208a4a82a30104004813303aa05340338a3f097e2d82020c135004a02cc04d806b0d36462c0aa83e900ce138c328852510621e7c1708613082a2d4c5ab85a1008217a429181f516e2141c0a88351226905360a680b2826b02cc04d806b0d36462c0aa806703661e7c53740b382aa06bc09a80b305422152059c1a3035e0024099813503aa02cc0b88b95057e2e645d1841b068a2e341b1822f013104d6059813515a108ee4678639094104d605981a3158a06bc0048171158204cc04d806b047610dc55b83630a3604d4013841b064a1d7c3b584411572138c270916706de2afc3b186f91566105c2e885a305fe169a11dc0b303462b140338aab035e04d40b8800902660d1455b836315a214645608ac5083613f427084e3156e0adc0138325233e459c3b0850906de1bbc2c38abf0c7217442ad41af816608ec0d78ac484770ad40d1809b00d602cc135823b086e10542718b7102e20adc01282a1172a2e445c683550882148c29a42b795822ae45688ab706aa110428f80270a690ad60aa80b304d617ac0bf8a25154509ae0d1809b00d608ec21b843b082a138c5b88155016605c40338a63151229f45428a6f14f60d540148523064a1d7c3b5844102fe299a11dc1a30a4a055432880b300ce161c2f5810514dd06be0d1809b00d606bc21d8b9905422a220d7c52502aa1944033858716ad068e0598ad7174e0a840bcc179153505fe0f58543141905e6082815482e3026c03583e507d245b420e40b380ce026c03580b307d2463c5b340b382aa019c059838716cd02ce3be81710166154c0bc801f025a055429981ef070e3d9c0ce8b39178e3e9410d8b5d189105e609986bf02f205c4178815509c607bc1c3802f101a297c0d185170a1631240988f3f081905c60aa877d0266154c1c3919902aa14cc0f78f67033a3e9410d8c490ba60ad2059c0b302ab08ec5c4823b00ce2cf404d806b02fe138436284e30bee05540998009034e0b0475e82870512005c0b88717155e1a6c17181d5162e06bc284852b069e2db45c18b6f044a0d5c0b341af8d6e1b145eb41718476019c59e85f70d8a05fc0aa8009034e0b0414480131d7a0a1c04d806b0d6e14b40d281710d3619647b2417194e604cc36486bf0d6e05c40bc8b6905e208fc5c18a43074e177c09685d3109505560bf81710212149411d8067167a17dc04d806b0d9a1afc0bf86b702f21b148c58ebd1e1210ec16082f10b0e18643c28485041a07b40d740678476019c14b829502aa09ac557877d0aa5055654d8ad7056e0552135c387020a298a09ac09b00d6137426f8553036604d421d8a011469019e13a823b0682019c5b485eb01670e1c5d340678682267c1a08299019a09d404d806b064204cc03387b707d2002423d8ac1083602cc55c809b00d60fa4560841b0d3613f427084e32356467c8b38ab70a1214441a880270a360c9430987610c721bbc2b081d1013902ce1ae85e680cf0d04190813309fa02cc364818303de0e1c00e8f67101a3f047798b39178e142452f840900ce009c8cf8b1117c2094c0ec804504d50d1604d879700d50c863be8299019a09d404d806b09c61edc1f4869b10621944292847b1582105421b8613156e053451a81f516e2141c55c8351070a1e643b28320829b026c035869b09ba137c0a684ce868309d411d809b00d60afc1a08a73036610fc3db8a6307d21a6c41886510a4a2a245428415086e184c53d80290a4609d427181f516e2141c2578351068910fe3be81b2856f2e2415b8ad6868b112c1c24341813601ac8c5823b18450afe53b823b020a2da2147c4dd09c2068435381db83b622da11dc23b0efa0b140bf823b02aa1eb211dc341058a05fc0b886c50476069c16087be84770d04162817f02e200242928109068208ec0e882c5013601ac36686bf02fe1adc0bc86c5051e10ec8c582bf058217dc2c38f090f0a14540d7820d05e10d0623b82c504760b3436286b7013601ac32a8c2d22da07440bf84e1058e265416081a703ba2b04224871a847708ec56b823b08ee1a1405e809b00d645b41a282c509c20a6c60c8b11087e2e9c0a58c2d08920d0420a8439178e148c0148355064a1d943d38475224604cc0f688788d0b1a145b3423b858a05fc0b88953068a002416286c502fe1f1c16085430a4a0afc2fb8515013601ac1f486bf09c205e43758ac51582298c38d843b231602f47848449156643b41788ad1146a082411d81ed10b51bae27084e3058a1b140bf87c705823efc15f85f70136))) (q (q (ReplayFast.packedGroup 6 0xc3c37084f71062166a2bec5a100a2086c10e81910b0e03f44e18ec30b361494030870722361c542be846f0a861c44132809f1ea5168610e81910436446c2c380fd006a2764402901714d108762cf858700a203f410e81ed00c2419410f421d80a2087410d87072236161c07e807f03da01841328715012640c22cfc21b138603f22c3cebf00a303f40fa821b138644540f68efd013e41142bc90650ad201440bd816d0aee446c0078ec314d23d4c24a8b5f235115fe36c8fb1213115862cf85148103020426745579b32427213fc52304fe35d2296c23319f913f6114823b0885101e2948f6a82a30c5c09a8151080d13e6363817d08b5126e2cf853e842335241a98d52834b06941084345900a126a07ec0fd2229095e4a582571265015602a834c82631a9c09840fd868a2ddc7eb809f01fa086c822819d0441113e1188134809f013c0e6400f802a003a1a2cb77068a3f1c37386e30d6603f410d819d013a40e42278ec284db09b443a44e38dba06ca270c5bd06361b8c313813481a3204c0688870897302741bd441d8dbe0c2a07ecb770c522ddc07e8eff037206f47eb804f02f600d410d88fb056a0c3a203c6770a2903f65bb862901f9003e00784e2869f13e431985148683079c83285e11f8e1b9c80c42e78c460b2425c40fd843600d4185830f00ba03f483280610afe2dda137c41d1ad9099e0c587710d561fd212bc0af139508d637383d70bc908ce21384251cf908c631a86310a29082e18d820b05ce08aa10fc3e11d62095a10ec26f134103f612c820b01f906961738132806b00d410e821b033900d610e821b1386086c10f8035043a00bc0d2852d0462099a10fc21b043a270c10e84fd043e17847e386e703ce088e83283da843f087c01a821b043a244c1a084fd005e079c0d290650a122c7c1a7871506ae138411a8e62843f00d410d821d174208c201ac21d04363d848c8850b006a1f0410f8e670446374a10fc21f0466379a01ac21b043a446c01a84068aa7197c351434f9caa08d464643419c9a08d46454267843a13f4133834f068114d603a80a8868314d411a8e630682393229acc9119160d8c64744dd80461372299c6b90d96177a288c5111c960d74723451186aa0d8c72944e189c2324227ec21d043601840ce42bb8a960aea118c233046232a2265c497099508ae7638132843b08ac1a2821c89c7005c3ac44df82ea05b40a9444f84da21ec43f846710f108be0a1813d0265087610e84df0ded08b602688cd089d08ae586821d845608bc10e8dd1045a0d1464944e19686322a141c2830a2903f676380fc89bf087c1198d2a89bb146c58c44af820e040413142eb80ea0baa046c263011912ae81d8132894302f400d40058a5610c4002449b811211f6763870c88f701640c6903b02a511de35986c30bc511d62c78556873b0e74384445d9f1e241c234899288970a7c6b0443f8d82126a1e2c3c5110510de18b86710269108609a869d0b01107667d82991c15105e20b829f0522333220bccd3053237a2206c8eb11ba235c23388d8881736ec0e98d668787030c00d413987820f2c44f4049806603fc08182630786022c09c8048880b101473840f581ea032a1fac31901e204ca13dc6d9031609ea1f5c31b031a3b7c02e903a87d306c46a041238416048c80e8ef28787098c019901b01150e260c8838581e604221a7c21b122500f6297803d0bb90d16015821b16a10d061b18e5c8653029c51d432180ee04ca004c0090eb90156004805485d700243d042bf80120e2215bc00907e90466004811881fb002407e42b580120baa108c009042105860048160851f002422e426b8012199a06ec00901b9098e004906e847700244304229801220ca0edc0091fb106ce0048908835f002450741a380123c320d0c0090cb5065600485fa818700240614049801201220c2c0091011060e00487ee82f300247c8417180123d5a0aac0091e0905460048f348173002405c413580121b3a099c009030904c60ed88a6816714442fc82c323a23fca04dc04b03da3fc2035c7db1c31019e39086ef2019010628886168013002402080b302aa1b240c181ef0efa00745de81311de62432004c09b00d6026c0d381830d92099402080090166055435b84dd09c21b140f7877d003a04cc32980670bbe0764129886710d2219443185d308ce309a04dc1550eea0102033c155008214cc00480670d6e138436284df164e2c547a581ef0efa110c099865303b20682035c155008214cc004806709c2137c5b38f4b1f490106020800902f101060b8800909c6033460c809b00822dc4502844300d611245f0406b801205c460c841b09c22612020c0410d921adc03583bb0bca018426e84e31d6101ae00484dd09c601848c083e11811010600487b30d6e1b14329806b03061b241328041013603340b884dd09c20a3c142844306ea179424e409b801230b2035c0b302aa1b340c1840a808300243d980b302aa1b340c181d1045204c40258328801302cc0aa809b00d60fa434d8135008205441a281950f3e04cc00484fd03462b045628ab70842009c28d83250ebe1d843b586ef08822ae48cf85090475068e1c38154832b019c02081a302a9054602080b3013601ac34d806706a2054421b852b0e8218642fb8aaa82a30104059809b00d61a6c0aa806702a2) (ReplayFast.packedGroup 6 0xf5c3aa818d074e37ac030836f00b6017c08082d5141640ec31482f50c321e8485586610de20f5c1dd82c5076a0614368896f09d225cc38989748eab1e84221844507ae1d5403082d5076a017c23247a18aea42ac34a4629831a18a22fac01907fa17d23cfc03511a51a460dc90648ac71a4443585628be325a42f8896e809f3f5c02782608ccb186c7a9428380320a0c10c454f8d66153a268c6650cc62532040c08109a103d634c80f50d091e6604380852076006c07ac40301e901de03b80e08a6b096429a479784fa180a2bec56d0af901be0ec806e8bef12f42fb443b8876447a004c3170011126e361849a8afb1b8c2be459980e61662001ca050005117e36e845e8aff11c42bf478b8372120a314c05b05190a6e314829b1a820a7465a46299c3e18a469d4785a122017c02d801a8dcb131c372429b853e0a6c675477b81e23e8a2b1ce5f0ac635b21e3c3c712e10ece1d98cfc8ecb012c30346cd8032032c20083928c073ae400d448b83764162137c26f09160a12118c23105a9144628886031c910e36366838d1a9d1d76563812f14c10f0e175853507851bd683286f48e970c6c24e4711814a0eda37ac7110de90cfe76f8263067d103e20782d48e8f0c6c4c9474186de0f8a398d0cb0df73f5437d471b8ff63fec0d746fb8df623342848f7c8a7f14fc81c427184e220da313d10900f6189a38bc1a9013207ea38ac5c31f1e11b45ee42a3911e0a8c44441af9f7a097a071c80b035e1d2c071471181763c62384c70910e51c367ea8905025108c611886608e1309c44b046fb9faa23343fd86fb04bd053e0ba816d029d1c1e7de8ef28dfb0c5c10943a3885e3dc2109c3a30425029605080a48def20ac375c2f712751b9606f81568d9f22c475a89b48a9f1ad42a746618cc20b5220cc41918290fb61f681328d9b0e3428e8e808d9339846b782951c191a4672f8e0b052a35b2060c0c10511193e0a1813d0231193632685a68a1f0c6c42c42c9924a0b244c543c5806a23221a4c23110050c86067897280eb01d419041a59d0a06921a3c3470692143c558412780f6049a09cc1390789193639883228bef10044e042f990da0be444045f384c6022a2a5c5f710e511962de8698868b1a147eb42bf857e0d12230c5bd20cd05760ae84f688ab10ec22a8154878b0f1444441cd81e6282c45481cc857f0afc455846111450afe232846b114101562a0805482e30afc0b842c184620b020e4c543039105c6327864d02e208a43c544558be61a443c540539e163b1422a84570a96014a296cc55025a32aa251c7ff12e9118e2968232882725944af84a312b90f1e1e3896687d3118c1f4430192ea0c044154141888a104c221413b828204ec09946c597263bf442c46bf8dca1b8430a448b8f92077c0ec8d1c8913074c6d740c585c60c32060c0c50182122414344138916104a35bc03503ba059a09bc51d227d02f605e813681030204221428b85c60a2a227c0290d6d104620881df03a6366a207c319089d049e0648126877b103c1de4685840a1a122c3c0230b0d1ade0108025189d049e4828127221119f633e88ee8d4f3a8c0ec8dc08d33070c82c4685838a145233fc445088612d4209459b882a166a300c7e31da62b9a2f3c8e511c6205c57588c6886f1b8c21b40dd831a037217ec2fd0bcd03f60f680fc84f70f2c13d40b38c0202ca30fc50b0c3d19ee01a8bcc8c2700d48614273806a09ca2eec6130bb9048e04f81228ceb0dac7e94671878e3f92333c0350e8d196e1b887d0824319d40904179834e05e232ac18d0ef50dce11c83728c6b0be44144633806a232a317d03512dd18a61508cd68c4f006c141c11f050514b6211852c846739ec1198cec8c33165c4b9407780ea01dc0d1426d84da38d22fbc269120112c600884b08bcb17dc2f245578aae160a166c875059a25ca20fc24904320b8e12482e3049d0d6626884cf0916110a179c20705e50a0e14182f084230d641088d5b05223812108c211052237fc1a98df886b30d6420f82911bee0d546fe435984220d7c1ac82911be9184e0eb81fe8c1b1b8c32a45dd8bba07fa147c0f320721b1c14745fb907a09ba12bc257139917e61aa8b8e85df01fc29989df11f10a0e104828305dd0e8e8be83a28beb03ec22c45619f6a15822f8c4ad12e917ae33486511f4d0bfe17f84448bd3197c09a434f869e04d22f3c81511a917962fa80ca8bbb074c55645a3845243ba2d0c6bd0d45126e35d849a8b3f1bf4187417983fe05e221fc177087d166e7d083bc87df0fbc47c44a9824a18ba202c289143d07060e089f113c612a442443f9880a0fe42f88e6b06b639e21fcc3f906b219fa147c28f0fe50c7e28d8c11063d161e0138c4a839716f40e5457d8c4e10da244c3170265117e242869e817302e40618442872b01e4092839488973b1c00d80b902110846108835906be350a20fcc311a8d0d16443888508be222217fc48908850bf617e82ff10750ae620f869884db112c67b421f82f603da10ec17b0572099201ac03504d907ae015806281fb027450586ec80a341fc77e403581fa161c01a81ed20c900d601a859f03d603f42bd8051043e0f743224035843600d407e858703d60b4c0f68be300560d120f5c5a1043608740c8911b0b0e03f401a857d03e207ac132817b013e028c534901b01c2)) (q (ReplayFast.packedGroup 6 0x157c3e587cf1dca1ca437c8ee900de386412881428233270c70889131bf6008c0ce81e703a2384c6c185d301b61c2a05cc63302ae02e46fd80db02c102e605c8ded0232320470985d30aa237cc11f8f6703421bc47d3868305da382c31f8f891355068629780b91bda37cc709829d199e3f3470686a50d1226a20b0c1191902058405c8ded03c615446f9823f03421bc47d382ed00c20be20d0d10d1c25058608c8c811c2608fc6e481a11c0212046c1825302c1068605c8ded03c6174c28c900d0f963b94394806f0902360a0b0c6fb120104660b080ab1c0e079c6c1819b03a21df470881a1228e04620d0c0ab1c0e1df470881a1228e37ea0d0c02303061c2a0b0c77d1c2200bc7b3880d1c2637ec28b80230342058419187610dde02742e9900d1c0106863be8e110172078c6f641838ba6384a0b1c63f1c1505861a883571fa2380205cc0b902af1df470840b983de055c02d8e0b013a04146678107020200d40178e1316c615442e981611b0610245de8f670a1637ec1bd8427004e458c70182b70036058c09980b9072a0f4c2164163814e09741c84161813a380429b85d30a3205545b1804503b240343e58ee50ed61ca4037833b08823f8c6e483971c1209441e1415783de02747058155020e00bc7098b630902076c6c181750efa38440ec85d311163bf42a541559c020d741aa8e1102a728146fd41439c0608546e4413d86ca382a08ccdfb01b70d8c70540a5897e0dcc39085010ab901e6013802318a501560348a6b205e408a020c30700821a9402a81430292021404380791d8e29a2020c07900c20102048c0d7160101062928079060e010436e856b0ca20244351847d00a9010602080a50dca058a052c041014a131c0b140a5860e010403c80a5010e11ea052c0df02c501e6020838280ab1df489940418dbe0c1c020868f0d46131c7d3856f0af215d402a90490dbe01e408c840e80ab01042b78579101901067f3804107b641043be81528083010418380550a5207cc052862b029d029618380410b76029402a80db0a521b7c1d6858310a615041dc85bf1e76092a06dc5290bfe203202ac307049e010405284c71f7216ec36f830700fe23e402a81551f4d015602080a5098e3ee403f88f9028604f404285bb060e19cc337848d01b604cc1dc875100a9036e0539116814b16ec36f83ad060e1a9435181570a4a02442cc854109be0ee2020c6df075a0c1c0d0852503060e4c351855302c219a404885410452093c04385990772010406d80a4845305847f383db2082054a0d0c3070d4a3e9c0a4865f08d1060e0a48307049e05860f98f7680831494020858282a7026c36f830700f217ac0fa82d502320c640c680f1020a3ea4023813302c21aec81986311f4e131c877411980f20c1c36585bd072608c42dd85b70b72121416a80f122660214023822e80f30c1c03c86cb0b7a0e4c2dd824f028604f40438085008e08aa03cc6df060e01e43b785df049e15e42a9865f02920bbc26383591f4d01e6183807908fa093a03cc79b0dbe0c1c7f386a5023240cc3518525045206840c1866901221a3c6cc86170a82005c0c680df0692464c0a982c702ea01e41ed8745082e34ca23ec149010e021423e447f80422c1c16144699eee093a227c0ff01b9111601781f31fa1110e832883887ab0f5478042358af208d220fc02308fe408a201c44f0b0d081e12486e9040e0c321ffcd370bae38921c9c6b50b410d662ec815582aa168a00ac01500223caa174cfaf21350b962bc857723510b0e0108196815307fc59687c317dd005e009801700c5011e02380a8857313f433f42939c723c8c7ee427fa2120ee2126c2e9065908c635a86bd0d3d08361c38b48833f1b8434f41638b4a43ba03cc3b900f2058c304418584fe3d3201dc52b0075058e24983928083142402041458aaa1c3209fc3d91d02146474141198d72414207ac4170525031e063807909220932061c50d065902f6171912b083d02ce15c8a03138a11a451088571431014608280c30166455c02886df088617842f18f1d0ace15bc2db809b21b608c2059c5752295014602882d51416030c1b885e080a302cc061818505aa03c422184450bc211dc336856710b202f4187830b027e051425e8f4b0012014205ec19f07d23d2c6f590db041a4592059c2d501e2110c22280c30bc211dc33685670ade0d6435a816301661df402f81070d3202f4063866101ea002489b82488167030c23b85e101e20c64221877d00b6017c04d810701660dc416182e5017a37ac17187110231058e061844305aa03c41ac86b50bc215bc23b8ee1088a058c80f81c31bd61984201824f048e1a141ff8799099d100e061877d0bc1058e06185e10632110c3be824706e217842b785670cda016c02f81070786189c0b143598bc215bc16a85e31e3a02cc7da41858ade0612061c0c30c6506160ce85308187030c1bc87a108861a2c6f586df2156177c37981cb0cc1030e1bc87a1088a110c1e983d7082a0d4437890ab0a6606141ac812b097a0214043813d02863d0c27485bd1f8e046c51390591bd602c41fe84030186018430c82d50cc2071429a85610a2e39ec2478cfa89d31114763805b0c9d0d660c2844506b216f44ec8f2886b30f5c1ac8061161e14cc3d083d305aa03c40838118830b1e84222849f0886) (ReplayFast.packedGroup 6 0xec00382951749035e06b814700761b0436586b90d8e108206bc03b01ae04e4019807f14ca1b2206bc03303520c6c00a80d700fe04e40fd86b900761b043508140829b108c0064141806a170c8f184ad0bad04e600a803b0d821ae418d81190d42478c18b831b220645cc5d2411980fe00cc53282430279035e0e880150e9502ce08285dc8067005418d849d00c21ae40b7815d01ae00ec019832b001a05f436086cb0d7205dc36384330872116434e849901be1bf421080b31735035e01d86b90d8e194c293857b1e0501c61af8f58802b1b2c35c85df020a1b2c35c80d70bc6003401d803321c201c400a837909f20a4c1428f5d0bb9035e0f981d10d961ae401a85e31d9e01fc0fd81a90a8a1c8c37c803b030a172c6228e19227a2fd48858b3480771b2c35c80d71f9600ec0f985de8077035c3be80d7070e04641a8803b03520c6418d800d21ca0d8c01b8b7e8233035c7e580610e8d035e08c80d702631b2c35c831b024b177c24e41198232194401980d700e213e403f8a0503f606a400683191d7a1b2c0c0831b0bba04c40a083b7024a15d424e4125827204920a0c31707760de415f80df0c16160417d85f9054504c635c816f0c8a13dc00a8f228233003406b86b9006601fc0a0807109f2177408c84b105260a1208cc1410bba003435c816f06a20de42d4850f0262086c08c414186323af40ff81a70d8e198206bc0d70c6504f64118177028e167a06bc1d100fe086c030803b035207ec06b84150bad04de32d83e31795035e08281ff034e035c0fb4127a20e30ea06bc05900c200ec03f81fb06323af436581810d7205bc363813709ee035c093838b076e125409e4127801a1b1c5b8903905ca049a06bc16f0d7213dc006805901ae10fc0a0843507c22dc45af82e481af1b5406b816a82831b2c0c086c7087e0ee421a813d9ee2196a09bca750292214412341279d6204965a7829116e500ee21e803a8233105421e8716821b008c08640fd85a607cc32b40fb831a1e1205cc52d1a11029604e8a0a80cb19ac26b83e680a70c6c22185550476014a01bc92d1f1d00961b085ce800f019470880071c0e04f401b80b91a5e008464080250232333a01bc0371b0601947088539017234bc0ea80071c0e024601a81370b9d01960a980371b0602e46978065011f28443b487270ccd01c61b88fd080cb001c703835f1c15001e01b8d83017234bc0e98e130a42019470180070e3e1f2c33384bf1bf6320476785851c22380470580578ba60d74806400780ca380c02b80b91a5e384c29080371b06074c01a8ee50e521e4c7f18e010b0a2c0c1d28dfb1b9200a42c881bf00de07f46408e11000e002c7a1836d01ce11e41a38503088e0fdc70484871c1a382c21185d680cb01946408057017234bc7098521006e360c0e9803500e2199c0cb8dfb00023b3c70885471b963b9a038c0651902015c70980371b0602e469781d3006a2d8c38f87231dca1ca437c87e31fc6151c6e48e011c2201c4428865b16e202741d5865480cb384c2c780b91a5e148401b8d8303a600d425f83730e3e1c8c2e98eeb0df238441bc8f1480af02e46978e130a4200dc6c181d3006a023c64084bf0e461be403280b91a5e384c01b8d8303a6023c64084bf0e4a1d9c38f876b04a6372458180bb1c020e5c2d680571bf614f4705405780ae2814708408f806e360c1298dc904a2023c701812704820852047ce13011e384405c8d2f01221c8c37c8546812302e46978e130a4200dc6c181d3006a2d8c7d6816080d7148401a806b0ccd023e01b8d8304a6372403880b91a5e384c29080351d9e37ec33387230df24114120812700cb11d4701403780ca38440c18e13017234bc0328e1103be00d409280371c02023c70380ab228232040128779199e380c0828647028e3aca047c125017234bc0328e110096077c28e83750c0e07a46f6808f1902058c052408f817234bc092804b06ea181c0f48ded16c6012414f8cce80af0d747054037813a07a409280911c0e0da402b854d069a23341d58f2121960fac39880371c06163c05c8d2f00ca38440ef83731d66023c6404091806e380c05c8d2f00ca38440ef803514ae1f5c3ef836b01f900de02b85851c0e02ac640803700e605ac1c0836b049a03ec82783fd0121049605c8d2f00ca38440ef851d006a37ec01485450e4a1c8c39087670df21bbc70c91d91c06380419180651c220d441b085ed1c0d03f67758727119a46541cb8ef081b70dd42f0406583da027403281551c1501960328a051bf6055c64080b91a5e0534709406583da027470085430c4a026c1288a051bf6036c0258157190202e46978b6303ba37b408281071c1603f4709853d0ebe3b940df8dc904b204cc03280170a0e05048d440659c020de402f8e072112049403291971c05055e01a80b91a5e2d8c0ab81ed140a012c01581431bf61ebc1a885230052381c70581a103ba37b408284af199e384c00d84270baa02c424791390256164484182411b91068605c8d2f16c6026421381618092333a0abc0b902320fa20a1c1ed009607aa08ccb630091036e7dd86ec80cf14740338fac817302e406d8e13047a37242c8824319021df470886050c26360c3eb84091dca17ba06dc0b9122637ec08c8c811ec6101c70983d903a238440f38d83006a174c29c80db0e16)))) (q (q (q (ReplayFast.packedGroup 6 0xdd485586f102120b540f48047054a088a023c10905aa01640f780310bc20dd41dd853321561bc402380e70b7628dc2ef850b0a1a14ac36886df011a02f403f82630be6006c09d83030bee024c1d582870bf6095c2098472817b092403a801b017a08648d68f2d019610ac20084510765023608482c505ea0eec18781a5011a035c1108405093e17d4206879f11a2404c46a40e78bc20dd41ed40478a661b9c1ea84cd1e6217cc186830f1e5a081c023813281b7116422b85490695035e0c6878880f710541de400b803e0c8c3b4870f0016107a026c01f06ee04b4005c00b01a9001e0038d01006a01ec0268ced00f232d40ef816680f733ec0268ced06c601ea02bc3a5163d01360038021152e340402b8c5301ae036c1f183dd009a33bc08c80d712a90136018804d049a0eac0798191067d036e67b8d0101ae340c67d85d100420d944da40d79a0201e465a851d06a218cc1b58375043633bc67b8cfb1a0602fc67880d7199616440ef871c81af14dc10d80bb072e077c2e791410f961dac76d40bf8ba20e6452b80d70fb1015e02b80ab19ed015e03c8cb51a021474681823901b612fc38f87230e423bac37c86ef017e33bc6818d0100f232d428e805719f5036e1ba8079196a34040e881d50eca330a010c11d00f232d40038d0101b6012c66181d5009a33bc29b803f0a3a172c681813718a600841b9823901ce16442c78251027904de08e87a501b5047610d8079196a001c68080db0096330c0268cef007e172c681811903aa14740f087cb0faa1f3c3b587270df23b641618e190b4e0e5c62990f919e1036e003813919de04dc06d813919de04dc018806303a2001c6808079196a14742e5811d18a6285c0a08720823b18cc09c8cef026e340c80581470b22163c6658cf110a2090408e8904828f04e46778137000e00c40318d0303a2340403c8cb50a3a172c30987d902831bbc08c900c827b332c10a8cf0827304e400383ce8273027401a813900f232d40038d01041e04f46768d030bc217fc054858507b633c41cb85470fae1f7c77587271de2465209ec13900f232d40038d0119f60d8c01a81668273001c680807903be32d209bc079196a33b40038d010b9603f6014851d006a077c8ca902523b1035e29b876d0dde1e3419c855b08ce0f4203dc0071a0101e60038d0100f201ec676836319f501ee06b807b000e02b203dc07b0c66066c03c8351000e340407e8361146e33b207ec0071a0201e41a8848100f607bc67b813719ae33ec07e863f1f1d035e319807b0336035a09bc35120ca0f841c4855519de04661ae8cfa80f701e40038d01013a33bc1ad835700f501e603c819d00c201e41e2407b99ee057c676407180e2152a03ccd0300f233b403d811918a501c60178481002e01c208cc52f0156035e8a38cf680f7001c68085d30a3214bc01a823f199644f43eb8ee50e5201bc3bb8cc280f300d40038d010a36340c2e9807b00f2090c11f8ceb1996035c89e407b800e340468185d30a3600d40178a97064619343b087630a0216242c8858f0dde1be42af8ccb19e213fc0f181d900f608f466b8cc319d63b1c0838689081233f412c83ec81af1f5c7728729044e01bc1288409198502662a5807188c21c22003c0070efa32d2003c035013201c45028ced000e33dc04e8cef21120d4c04d915902cd02665028ced0a4600a40038cf716e233bc1a9809919e20c8c3b186f9006a340c2ea8e188133001c67b8a0519da2dc4677835319da00a42918cf706461d8c37c80351a06175489e80bb199501c668181ed140a33b466186670e4a1d9c014800719ee01c467d4007800e28146764007813207d4003837919f6035c677865b07120f8a06bc09903e632d40f68cc30cce1c7c3b5800706aa046204cc00706f2027467781390e11001e1bc8a970bb617645028ced026e001c0f686ed0902012c00b8cb50132335c16882bb19f6282c09a82ff2351026667680d719f5001e6818a0519da04dc67785d90bb6172c6618007013233c4035813c81330de42ed85d91a062814676813719de330c003851f013204f67ef8cb482730d5467d4099896214ec022803503a600a42a280e70e3e0944129876b1996167410c857d19f60d544468fdb0131001e29d8045006a172c54b81d103e607d42b48571196a335c2a2806b0e3e33c439481b722ee0ab46658007032a3e7a09bcd030b960de4222809d05ba32d40f68cf100d6330a08cc37907c60f741cb85ad19861bb433c83ae81af1adc04e835519dd02fe1b485851e2a33c2054c6e70d0d01260fb8179039d00ee00a80488067440c4b8401580fe00ec01980d7002a07ec08c80a90d820c5c0cf8213174902a60b780d70d72052427b4015802a064c09c401580fe00cc532813d001a035c01981a900761ae40b784f7002a02fc20c401582de1ae406b84f70b52086c01981a9032602cc2a2871f1dca29c40a380150d960604363831b01320d441b1844d07ba2c3c05483b917ba0e8c87140d7801a01fc0198141023207ec0ff81d3006a035c0d48015007605f43638155219e02fc20c845901320d441af8355026d055606b801502fa1b1c18d815308b210bc38a414181ae005401d817d0d8e0c6c09c80bf001a11640a081538b86241c2338f8e8283438486781f10dfd02fe05f8f80827300cc03f81fb14ca) (ReplayFast.packedGroup 6 0x7b401b8025013a336a01bc00103da012c1bc87af0902093c1e240258666000404d8cdf21120094014c0ab1899009666f8ce90baa00d400081ed0dda026c025802b0286009401b81cb0aea1dbc4ec804502fe2ef465780290362024c1a1858f0219011607882b5043e0a041a28088806f00040f68382804b00042948525195e06c40bf829a800332e4674803719ce174c29c804519b60004657866700d61c7c3908cdd1dca1ca4377806f004a33145818cde800333a401b8ce70ba632e40ec851f0002331404281e10f963b94394806e800332e401b8ce700d20002042c0370165000629c8ce90ba6076428f81e109ba1c2c3e587cf189a000439486f91dce184c12885890d2d011667485d303b200d41ab8045010a030c12987cb0f9e33143b586f91db2032c01cc397007100de65c803703ea338c04e8cdb011e1df4657408f86aa023a01cc0bb19b900de65c877d006e32bc01486670e4a1d9c66d803919c6049e1aa8954807333a41a88f58806f32e466881d70efa32bc333871f0e52049c674865b013a1504241813104a6331401b80390cf608540358cdc826302746688131006f15c42b980368263150401a88bf007332bc6748247049e1ba401c81310b3a3374881806a8263145410c86770505049e65c825120ca3f8c5b88cda824b0d54671411f844a44f2086cf3f19b903be5028ce6816701a46734085a0ba030a034c36319c50156100871a802b016402e8f2c801b080409182f1048a047c0cc801b037606ba001c0850d961ae418d8125002a000c18d82d300c200344aa85330f05005600180150d7205bc363831b010a01541698061001a25542998f8f08ba11c47b890ff0b8501560428130800700545028069002a281400a80ef0d7201540ff81a702fa1b1c32c800308b602ca077c913002902ce00680150a5e1b2c35c816f063628148a385df0b52054a02ac77d00a90216502801480d307fc0d386cb0d720c6c0fb8124802b01a400a808380c2255200ac25b002901a600a8551026101560f7820c802b06a4034808501062cb400a8a5506360c5c8848bef173e00d461d80b30d021bac02a40b380d2020c18b84a3173d020e31980b301de005603f8015010503be12781ff034e06040f980ee816718cc059877d048902ce03f80150efa23e2042c06903f2021400a8035049602ca042c1f900d202141238035016707fc18d88c0810b07e403481ff0efa2e7c5478253010a01fc532829716b5021601a80690636092c45f4069824e01a43be831b00660c6c1da85cb06360c5c31988f900fe092488481a9004600d40e88577010a043420a8615016504362eb83b1159d02ce0ff8ad3188a01ac5fa40858af2074436586b90bc6172c18d83170c6623e403f8249221206a401a81ff0d020104042869b10561d7433385230bae1c7c39180d31dd61be45498f1514fd0216569803503fe199c7938c4480d3049c3be8035002a06a436083170d961ae4363831b0166021409c849f030a1a74210830b025609248848a5b001a108c2eb810d00d22aea09cc085002a296c0d48085016600d400a83170636061409c814b061209248848ad3062e052c1868681006a07fc33387230df22fd45358c4482731b0418b86cb0d721b1c18d84210d3a2b1c095830b08fe09248848bea810b02cc01a912f035207fc18b86cb0636021409c813b158e199c291871f0e463b9477586f902ce0d4461981ab165244245f580ab1e2a300209dc1a90272008c0598035002a07fc0d386c70276175c554813d0ca207d4330413d83fe2ab4156803503520c5c18c831b0c92172c4658acf0492458c8848aba827705340d44127835200d409d813d187e29d46178127159602cc0a685d6824f29d46178023006a07fc8c28c3b024e08f428f8b2d03561cd477287010ece1f5c3958327096616aa09ec13d15962a3c61f90fb05322d6a09ec1a90276008c01a81ff062e04f411e8c3b165a147c0d587351dca1c043eb90df21ba056a09ec17d02de129209dc03503fe0c5c18d8a6514aa2d6c00a8a7111f22cb4121825304aa22f209cc3ef002a23e209bc5131d8e0864833826502ea179208ec4310c950466119846308523a7a05fc519017d044e1da8383040216f410186f701f6003a077c3b51dfa0e0a073c1070b51003e00780628197147c70c40c38a364762009c0130be9021653a808480af0dbc02b40c18b7a08d205ec31d0805028605087ea8127147c326408d8a4a05c2042c455087501de25a8f9c80cf1e8c39f4049810e0664145404786261b4c31186ae80431bc485582a50bc216f4007831b146e0f6c01080771fa90086023852b0a5e14342f083750092008478983ab01820fa2010d0ab2072172c14d82d503a20fa42b18159006a00846a08e5719d639941ae8066804300846b98d571aca0d741cd402185420082024c1070535011e2f083752156011c0b68107031a06441ed8a37022616ec284850d0a56177c36f830f061a3fe40e787650cea005c81c828904dd011e01885e106ea14cc378804702e605ec08080ef01da3b1c0ed808d012603041798085061a1b7c0af8048810b00c476380f301de05ec1ba8085137e130c1ed85bb0179030601883750186030205ec03106ea021418183db0226093413f82488127244c8bc81ce811b16f47e3870720b2082c20e40478bc2)) (q (ReplayFast.packedGroup 6 0x240c4b384db0b6a13148568335217e0ccc1be896b12760a3c104849a804f000c1da80230aa200a44b486330016010c36f801d0082168c30e882b01a61fe44b780070322247401680e280470ed4005804300460096855801c80470ed4005802512ea25a42568027019a002c01580290c660ed402190ab0bbe17841dd86350d1a1ed43a187ed0d26248449d82cf1ffa03e402e802304ea1e5c0c982f5054d00ae01483b508de11b44aa916112dd00a60058972804f002c30a8969000e034c415818d12e600a423780270b9100a6005897312d2185400380d3105606344ba83b5005225bc0c5909b0f6a1fb4349892101e20b3c0844029801602a41da402789f62552012c0a912dd008e001800b0c2a18cc1da805d03ee012c0128eb30536008c250402585ea25d44b4800b12e60ed4030895508de240c04a8633215602a42f0896f0776099c8188635019e01fc49d82e31ff9008e01d80ff020601d4122401f8af242aa00ec0030dbe17a42ef400b8066019c1da400589a241b2000c0010016007474080050eea000400582d8803b002c002810500021dfc0058005020a001c00580011d46002c0e88001013a0094001801d000a12bc015800b063a007c011802b03a200da00ec00b003a000416c401d800a002c18e801f004e074404e800100520c943b487030e1e1d7c77280351b8a329c752804d0356399400e8de480533a8c012c3551d1d007e28b8bbd0719002e0e8807d000600141c3800b0e7a07443548001020a36f42138029066e017c02d809d003e0d540808107005e12bc00d80b1004a17ca017c005070e002c0e88781013a000400f86a90e7a0d540808107020a00d405e8093076a163c39d82b7019100a6002838703a20274000801f0d52002c093873c801714ac0058a36803f12246aa400b800a0e1c1ba8c7d0016419400f806d0f1e471a00fc37500164194002801f070e31f429580310bc22e4c02a91c7061a039c0c786be803f00141c3837500b614ac0188107020a104400f8c7d001600a402a87810bc21754750402985fa01b45c9401fa07609e2005c5e10e6500160e882172192000400281d71b8900160e882172192390c000c1d1013a00d40f181df03b200040058005003e085c637803b00e2364465b85d30a323d9c6c38027084e458c6c580730051007e00f802e806f005c04c401f83b2077c00f85d31a3500be00181d103b200040ef801f18aa12bc04e8d0d03c6002c0028035005e00dc1ba8d110f02178405f8d0f0192127201bc02f03b200040ef801f18aa42d468e402f800607440ec800103be007c62a84af020a32ac083809d03c6002c00280350e7a009c213802f0e76458c68d402f8006146c2138027064a1d7c3b5802b1a1a14dc014806303b600fc76c833d072e111c22480c71a2500a6015802380b6006c0588022804b04ac247401f83b200041c38c79000607447b38387020a02740f181df03b2002c00284af1b5604fc017801f0162001c2138023891e04ac794401f8036016c4aa400b8d520ea41c386a6800307640ef81e303a20274000800503b2077c0e88d151b5a0d5c7b38da4800b0d741b18d0d1b121dd46cf4001800a01fc0ec81df03c6074404e801f001602e401183871ece31cc000812d000d000601a8d951b3a2b946cb8ae90002174c01240239b0a04b465b401f83b2078c0e88105042e3f2c6c9400b8016001403f81d903c600d40e8801f00463614038805b006e00a440b4037831a0a32014c1130495008e00181d100fe001400f809d070e3d9c0ce824b05d601c407d82712156014481c86950cc2166c421401f806a093c00f400b800a01fc0ec81df03a2027401a802d005e00c465580b90d52343419b873d06ba109c005401f902e053c362400583b2077c0118d1d0046074401a82f50f021aa40ec81df153a02746868aa10ba6078c68381051956009439e852b003e174c01a80050c720b8408e80291a2e344c282812f084a02d430983df01a9001629b835d0a32156c3e987cf0f521be427f8681000a344c20d8f7a805314ac00f82e1023a345c689812f084a02d4224839d01a9009600f853706ba146429e842701260c7c3b180250b16163431e863b0df21f148a484fe804707640f181d1013a00d40148d911b12174c0118d77047a0672011c59106fe361c0118357012500a60e890c903b200747b38d7f1b562ef428b810503b200a403c84271b8100a601181d9064e1d7c7728269037e371a012c12f001500060008cd9004a00a48a3402580023364018802506d60cb4014c52b000d009666f8ce319d2000466c8031004a32bc66d802915b607440ea8cb9000e012c29584f5039a0cc467288f70862139c670844913d100a667485d1004a32bc29087cf0df200a408f8cc480531f2c3b5800119b200c40128caf03be14dc1b28025195e33a44598c4d16a2086c04880bf00723b6a012c00119b203bc0128cdf0002057c66c40258002336401e80251972076467485d30a3207843e58ee50e5201bc662800119b2244c11f8028804b000466c81e71ecd00060128ce719d200dc66f8001195e0d842c940018002079c2408025006e0c7425c4037800200dc0f3802f218e001a01bccaf004a339c0008ce9006a174c0ef80fd0a8a336c391854d00ae1be40658cdc804b00040f68025013a049466d40258002) (ReplayFast.packedGroup 6 0x1400784cd12e225bc8b5806112aa0f8c00b838507f605b457e819b0c1e09b200bc00512d615541df908912cd003e3198001000a01844aa8971001e0f741e6801d01da03dc00b401d80ba0164005801b0d86080c5d781af03ce03d475d826c802f000c000805d00b20064225800500020184827800f045a0f744aa86330322471c1fc877d03da1eec12f82010011003e000806100ba016431980051faa171c348906504060814100875903ce3b1c007819107c61b3c004400f8006029c2e38133071e12a40a2870d1dde0e243a0400b8916419a004c26d15ea03d2000c383001618e400082d5001d0006000801d0012001400b83db1e39005e00290650b7a070c0058875000200744aa8559001225bc00782c5031609ec1e58237066607344b5400190ea002c31c800105aa00240058639003e1b7c4ba8017001225bc0058023031220aa011c0050b7a070c36f8975002e00244b7818b0d6218cc005811b094603c406e826709da25a424f84d31fda17dc0b58168802f0b14000400f90ea0006004896f001618e40028017058e24841658955003a1acc04e9039065218643178453001e000200bc005001600244b786330c720274505896b0c42005c232805f12aa15641668bc8802f02740028009001618e400b801d065218bc166802308a638b42ed880d0cf9008e004800b0c72007e0528618801f069c00e86b30012002c762896f0c72248481c896b0c320acc7a886428003007436f8633001200142de800b0c723bf413090650c3e05ec05181f90402007c16082c7001e000444c889d14260ad4068400f8d66176c04e80051dfa05ec22d800912de003c0029065206a38b200fc00520ca16f413080bb0c66080477e809f0c3e007436f8009013a017c0828bbd0eb2007c28a8137024221d44b78001140a014426481c712d2118c205401f8ace153a00ec0050b7a177c1bc8f1c801f00242cb800a80130014373800907ae3c72004c91d000a1b9c2de800b0c7200242ef800f005a1bb416a80051dfa05ec7d14009802e00143198465001200b43bd4009800600142de86e700120b5c135800b0c72177c41c8507043a155c29285271416041400180050dce16f415c807b12d1002600286330dce16f449d82011ff209840ba816d02f6028c004893b000a18cc37385bd040209840e48fc68013071400486bb02a2177c29481eb049100260e282a5057a0022005c00b12e60e0c2ba801d000a16f431684370dc618cc00f8f1d10360f6a00fc56d0aca1b8c2de81b3065e15d47ea90650e1a014c342401d8006001431983830b7a002c4b98565009e080449d856d040a1384197896d11e217f42e68921011a00741f8860d12d60b14308401d92ea25cc00580050c660e0c2de856d0aca19a427084e3040a013a005c97307060e84002c033004600a41da801d10561cdc4b7800b0d6600142bc8955079600c4013862122010016056800b0dbe25d43598023003a20ac39b896f120602540148633076a020c0c580df031a11c41738921059e03e402e903b20620fd403f814f01ae0e9c17a849f097a0012005c00300460074415873712de062c01486d909aa240c18a83b50016010c2f183bb0056007c81c81350c3225ac32e84f10c421ec43e285b512ce1e544aa80310bbd007e1da8023003a20ac39b896f0052187400f8955005e00c62a8857e805f0ed400580430bbd00ae1da800b0086178c1dd83330bbe009e011801d10561cdc4b7818b00521b641da85510af20aa44aa401d92060c540118029076a002c021802b005e0ccc01b801d12de1b9c03b84cd0ffa178c4b6897512ce23341dd84d70da6198c2da84c50f0e011c35787391241007601b802b12aa008c01483b50016010c36c847121321ec43d5803101e642ac00e8459201e009a018c0290db200ac4aa847121321ed43ce802f06660ed44b58feb00623ffc5228920806f00bc199802b12aa061c0148551006e25bc36c847106cd00de017891d16e100be0158955030e008c01483b50016010c017861d0d66178c1dd803112d603cc31b84572156154401b896f032242c42178a68806f0c847884031a15613641da800b00861acc2f183bb0c3a00ac4aa8903062a008c014803712de01dc266891d12da25d44b386630da600c201bc551005200ac4aa861d0afd00be01589551206008c01483b50016010c00e89750da600bc2a8803712de11c484c87b50fda40e4857896a806f000c18a86e700ee40e448e8036805f000c01483b50016010c00e89750da600ac4aa8903062a008c017896f0dce01dc81c87fd006f178c09a879112d6259c1dd865d0c4200c62da9015066900be1e584e5231a42a457582c5019e25b449d805d01f23ff42f0827d07b6028400d402b80c20ed2013c97507ca042c4b64023800625a401580290c660ed40058043004615442bc85690ae2255401389750da600bc018896f0dce247409a8151065e240c4b3893b12da0c542da80af094e0194490896b059e06b2018c18b079615fc17382e90c6a1aac49082c512761dc47fe880301f209f475b815105ea0c040248602805f00a401389750da6008c2a889690056187423b864107761fc43dc802f12de12b4346402f804615444b4802b0052009c4ba86d30c3a19043f8875b0fd20ed423b83bb0af225542b886330016010c48e86b30c3a))) (q (q (ReplayFast.packedGroup 5 0x1400382010002000c02e81ef020e04042f98248801b00040028975002a0c143398123001a022c0cc8110802b24ec4ba80150012248200ac2ab001e0c8413b810f05ee005c831801502ca03a400d87570eb6007400081d1000a09444b9896b216e069c832861f12ce007c3a786d70db225c44b785bd004a03042b888390a7d007e2d885b304e61cb40da401d800609dc8318001000a1aac32e866b055e25cc4b6896b034e187c00e85bd0dbe00942b8834e803b00140d3906512ce00040e8825112e219c41f9837d0e5e0d441e483dd096e25ba00dc27720c60bdc087800505b641cc16f81f90d560abc4b9896d12d6069c130825f0dea1b0c0ba900f09d625a47cc896e802f09dc0028251006a1d343a4875b0ea60b6c83982df03f218043568fd512ce19c404b8971073e16f41dd876e802b0ac44b9400f800e0b4c000400980020b3c003c0010012001400e81ed1f8e003c003401380060634255400f800a00d430d88ca800f0024000801d03da17841dd80051f8e1b7c40f80a900ba016400b80350036001c00a811709e6179a003c0050002002440f8061003a07b40078fd5006a001c10288ca800f000c00380010012001400e81ed1f8e1b7c02c805d1d8e207c030800f014e0ad4180808b0346006c85581bd0372005c01a8515003e0084009855512aa04a428886cd018a232a00fd04f1879001e001800100b2001402e8ec70012207c030801d03da003c05382b50346006c7e386df015206e400b81d1006a14342f28a37010246240038119016e0b241ff401d800a0024000881f00ba018400b8efd20ca11840fb816d02f615442b485710c66187c28a83490982042406c82e5003a276c4f68935136e0f04810401d92d6259c49089550c4203ac3b940178012000400281f30681003e05490d6801300243198001000a017401d800f0032080c0d781e70491003e001800f000201841ee8955000a002402c844f020603fc02e80e1092a112c250904f01b605d42aa83f90efa07b4064801d0f1e191400b401d8d9e125c26581c1042238ba007c003001218cc00080051faa029c832820303760174081844a801318cc0008005001206440308059001e0f747ea80a70406000c02e844a801f00040048061000a0e242aa89550322003c3198645002e19945ff4017800a422430a896b078e3a244b34009802e0f8c004401780c20002004c00f12ea18cc000800512aa1b3c004897112d217c44b78f5b08d6005c3da86350f161fb449d89210d2608044b986fb0e0900264b886cf12aa18cc000800512de005c3c5838507f605b40c68afd003a066c89480f505c60022007c6330002) (ReplayFast.packedGroup 3 0xb1436d916b0316002c36185af0d6a1af42e285c70b820e4c1d6845f12ce127c4b68973012e16547ad89d3022a25ac3d887bd06661c643d580e5217623b2005c005000200540018fe712de001c8b589710012248400580130023003c4b9400b80220064005401380063f9c4b780050002062c1838017037607947568247010e09647638012802f188c0018fe712de1b6c0028a2b12760c4426a830720ca032413289670976028c2d8896d0cd61f143d884ef2036127c26f40158b7a0092006c3030402005412340039056000c340800c8007001c0008975001224841698973015e000c49d401583ca066c0cc80548007)) (q (ReplayFast.packedGroup 1 0x25cc002800d0001002e0088007001625d40018001000a0024490800d801a02bc49d400b800600040028fe7060e28ac4b7893b09aa0c4400a800712e2) (ReplayFast.packedGroup 0 0xc66003c00380091242000c005804112ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29259 : (runProg 6 (evenMask 217) (s29259,get4 s29259 0) p29259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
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
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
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
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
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
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h58 h68 h72 h76 h88 h90 h96 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u8 := (R (R (R (R (R Z4850 u32 32) u38 38) u72 72) u96 96) u102 102)
  have u26 := (R (R (R (R (R Z5533 u32 32) u38 38) u90 90) u96 96) u102 102)
  have good : Claims4 f s29259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1051,(R (R Z5815 u38 38) u102 102),Z1051,Z1051⟩,⟨Z2116,Z6638,Z2116,Z2116⟩,⟨(R u113 Z2958 113),(R Z7604 u58 58),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z5267 u32 32) u96 96),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1277,Z6140,Z1277,Z1277⟩,⟨Z2313,(R Z6970 u58 58),Z2313,Z2313⟩,⟨Z3177,(R Z7767 u58 58),Z3177,Z3177⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z5454 u32 32) u96 96),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u26 Z1519 26),(R Z6276 u108 108),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2514 49),(R Z7171 u58 58),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3378⟩,⟨⟨(R u79 Z754 79),(R (R Z5730 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6486 u118 118),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2696,Z7329,Z2696,Z2696⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5118 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1079 24),Z5859,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2145,(R Z6679 u108 108),Z2145,Z2145⟩,⟨(R u63 Z3024 63),Z7643,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z5292,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1305 26),Z6171,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2349,(R Z7020 u118 118),Z2349,Z2349⟩,⟨Z3226,(R (R Z7846 u108 108) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1734 u33 33) u38 38),Z6320,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u49 Z2548 49),Z7192,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3489⟩,⟨⟨(R Z913 u81 81),(R (R Z5747 u32 32) u96 96),(R Z913 u81 81),(R Z913 u81 81)⟩,⟨Z2002,Z6524,Z2002,Z2002⟩,⟨Z2768,Z7354,Z2768,Z2768⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5157 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1110,Z6054,Z1110,Z1110⟩,⟨(R Z2184 u108 108),(R Z6707 u58 58),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3092 u58 58),(R Z7685 u118 118),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5318 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z6212,Z1392,Z1392⟩,⟨Z2386,(R Z7066 u118 118),Z2386,Z2386⟩,(R u127 Z3256 127)⟩,⟨⟨Z711,(R (R Z5657 u32 32) u96 96),Z711,Z711⟩,⟨Z1798,Z6407,Z1798,Z1798⟩,⟨(R u113 Z2623 113),(R Z7247 u58 58),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3564⟩,⟨⟨Z952,Z5776,Z952,Z952⟩,⟨(R u8 Z2037 8),(R Z6564 u118 118),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u127 Z2847 127),(R (R Z7391 u58 58) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R (R Z5211 u32 32) u96 96),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R Z1177 u88 88),Z6102,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2244,Z6910,Z2244,Z2244⟩,⟨(R u63 Z3126 63),(R Z7729 u58 58),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z5385 u38 38) u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1471,Z6246,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7122,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z734 15),(R (R Z5714 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1830,(R Z6444 u118 118),Z1830,Z1830⟩,⟨Z2671,(R Z7277 u58 58),Z2671,Z2671⟩,Z3633⟩,⟨⟨Z985,(R (R Z5797 u38 38) u102 102),Z985,Z985⟩,⟨(R Z2081 u72 72),(R Z6600 u58 58),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7481 u108 108) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1058,Z5824,Z1058,Z1058⟩,⟨Z2128,(R Z6652 u58 58),Z2128,Z2128⟩,⟨Z3002,(R Z7622 u58 58),Z3002,Z3002⟩⟩,⟨⟨(R Z294 u72 72),Z5273,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6152 u108 108),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2327,(R Z6981 u58 58),Z2327,Z2327⟩,⟨Z3197,(R Z7781 u58 58),Z3197,Z3197⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z5458 u32 32) u96 96),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6284,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2525 113),Z7177,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3412⟩,⟨⟨(R u15 Z762 15),(R (R Z5735 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R Z6492 u58 58),Z1911,Z1911⟩,⟨Z2700,Z7334,Z2700,Z2700⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5138 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1086,Z5890,Z1086,Z1086⟩,⟨Z2154,(R (R Z6686 u58 58) u108 108),Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R Z7655 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z349 u72 72),Z5298,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R u26 Z1314 26) u58 58),Z6182,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2355,(R (R Z7036 u58 58) u118 118),Z2355,Z2355⟩,(R u63 Z3233 63)⟩,⟨⟨Z669,(R (R Z5603 u32 32) u96 96),Z669,Z669⟩,⟨(R (R Z1759 u97 97) u102 102),Z6334,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u113 Z2571 113),Z7199,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3498⟩,⟨⟨Z922,(R (R Z5751 u32 32) u96 96),Z922,Z922⟩,⟨Z2009,Z6534,Z2009,Z2009⟩,⟨(R Z2777 u38 38),(R Z7360 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5161 u38 38) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1125 u88 88) u118 118),Z6064,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2191,(R (R Z6712 u58 58) u118 118),Z2191,Z2191⟩,⟨Z3096,(R Z7692 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5363 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1398 26),Z6220,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2395 u102 102),(R Z7080 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3260 127)⟩,⟨⟨Z715,(R (R Z5662 u32 32) u96 96),Z715,Z715⟩,⟨(R Z1813 u97 97),Z6414,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2634 113),(R Z7252 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3574⟩,⟨⟨(R Z965 u81 81),Z5781,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2047,Z6572,Z2047,Z2047⟩,⟨Z2855,(R Z7422 u58 58),Z2855,Z2855⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5220,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R u8 Z1188 8) 24),Z6110,(R u24 (R u8 Z1188 8) 24),(R u24 (R u8 Z1188 8) 24)⟩,⟨Z2250,Z6914,Z2250,Z2250⟩,⟨(R u63 Z3139 63),Z7734,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z529 15),Z5397,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1492,Z6251,Z1492,Z1492⟩,⟨Z2475,(R Z7126 u118 118),Z2475,Z2475⟩,Z3317⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1845,Z6452,Z1845,Z1845⟩,⟨Z2680,(R Z7284 u108 108),Z2680,Z2680⟩,Z3641⟩,⟨⟨(R u68 Z1004 68),(R (R Z5803 u38 38) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2089,(R Z6612 u108 108),Z2089,Z2089⟩,⟨Z2912,Z7571,Z2912,Z2912⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5063,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u81 81),Z5839,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2134 u97 97),Z6664,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3012,(R Z7631 u58 58),Z3012,Z3012⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z5277 u38 38) u102 102),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u26 Z1290 26),Z6160,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2339,Z6989,Z2339,Z2339⟩,⟨Z3209,(R Z7801 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5462 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6292 u58 58),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z7181,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3451⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5739 u32 32) u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6500,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2707 49),(R Z7341 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5142 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1090 24),Z6032,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2170,Z6692,Z2170,Z2170⟩,⟨(R u127 Z3057 127),Z7670,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z5302,Z406,Z406⟩,⟨Z1364,Z6190,Z1364,Z1364⟩,⟨Z2364,Z7046,Z2364,Z2364⟩,(R u127 Z3248 127)⟩,⟨⟨Z690,(R (R Z5607 u32 32) u96 96),Z690,Z690⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6342 u118 118),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2593 u118 118),Z7227,(R Z2593 u118 118),(R Z2593 u118 118)⟩,Z3517⟩,⟨⟨Z937,(R (R Z5756 u38 38) u102 102),Z937,Z937⟩,⟨Z2016,Z6548,Z2016,Z2016⟩,⟨(R u63 Z2814 63),Z7374,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5170,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R Z6084 u108 108),Z1129,Z1129⟩,⟨Z2229,(R Z6899 u118 118),Z2229,Z2229⟩,⟨Z3112,(R Z7700 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z5369 u32 32) u96 96),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u76 Z1430 76),(R Z6228 u118 118),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2400 u102 102),Z7107,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3264⟩,⟨⟨Z719,Z5699,Z719,Z719⟩,⟨Z1818,Z6424,Z1818,Z1818⟩,⟨Z2647,Z7258,Z2647,Z2647⟩,Z3589⟩,⟨⟨Z970,(R (R Z5789 u38 38) u102 102),Z970,Z970⟩,⟨(R Z2051 u38 38),(R Z6582 u108 108),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2871,(R Z7442 u118 118),Z2871,Z2871⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5249 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1201 8) 24),Z6122,(R u24 (R u8 Z1201 8) 24),(R u24 (R u8 Z1201 8) 24)⟩,⟨Z2259,Z6922,Z2259,Z2259⟩,⟨(R u127 Z3153 127),(R Z7749 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5432 u32 32) u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1497,Z6258,Z1497,Z1497⟩,⟨Z2479,(R Z7151 u58 58),Z2479,Z2479⟩,Z3321⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1854 68),Z6464,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2686,(R Z7290 u118 118),Z2686,Z2686⟩,Z3649⟩,⟨⟨Z1011,(R (R Z5807 u38 38) u102 102),Z1011,Z1011⟩,⟨(R Z2105 u33 33),Z6620,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2940 113),(R Z7583 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5087,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u81 81),Z5853,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2138,(R Z6672 u58 58),Z2138,Z2138⟩,⟨(R Z3016 u90 90),(R Z7638 u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5281 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1296 26),(R Z6167 u58 58),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2344,(R Z6996 u108 108),Z2344,Z2344⟩,⟨Z3216,(R Z7831 u58 58),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),Z5503,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6308,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),Z7185,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3460⟩,⟨⟨Z902,(R (R Z5743 u32 32) u96 96),Z902,Z902⟩,⟨Z1978,(R Z6516 u108 108),Z1978,Z1978⟩,⟨(R u113 Z2743 113),(R Z7348 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5146 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z6040,Z1095,Z1095⟩,⟨Z2180,(R Z6700 u58 58),Z2180,Z2180⟩,⟨Z3071,(R Z7678 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),Z5310,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z6200,Z1375,Z1375⟩,⟨Z2378,Z7057,Z2378,Z2378⟩,(R u127 Z3252 127)⟩,⟨⟨Z702,(R (R Z5653 u32 32) u96 96),Z702,Z702⟩,⟨(R Z1786 u33 33),(R Z6348 u58 58),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2598 49),Z7235,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩,⟨⟨Z948,(R (R Z5760 u38 38) u102 102),Z948,Z948⟩,⟨Z2029,Z6558,Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R Z7382 u58 58),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R (R Z5197 u32 32) u96 96),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1167,(R Z6096 u118 118),Z1167,Z1167⟩,⟨(R Z2238 u108 108),Z6905,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3122 u108 108),(R Z7716 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 Z489 76),Z5378,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1452,Z6234,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7118,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨Z723,(R (R Z5710 u32 32) u96 96),Z723,Z723⟩,⟨Z1823,Z6436,Z1823,Z1823⟩,⟨Z2667,Z7269,Z2667,Z2667⟩,Z3596⟩,⟨⟨(R u24 Z977 24),(R (R Z5793 u38 38) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2077 u102 102),Z6592,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2891,Z7450,Z2891,Z2891⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5262 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1241 26),Z6130,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2295,(R Z6931 u58 58),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z7760 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5445 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1507 26),Z6266,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2504,(R Z7162 u58 58),Z2504,Z2504⟩,Z3326⟩,⟨⟨(R u79 Z750 79),(R (R Z5726 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1863 68),(R Z6474 u108 108),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2692,Z7297,Z2692,Z2692⟩,Z3663⟩,⟨⟨Z1023,(R (R Z5811 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2110,(R Z6628 u58 58),Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R Z7592 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1052,(R (R Z5816 u38 38) u102 102),Z1052,Z1052⟩,⟨Z2119,Z6640,Z2119,Z2119⟩,⟨Z2992,(R Z7611 u58 58),Z2992,Z2992⟩⟩,⟨⟨(R Z272 u38 38),Z5269,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1280,Z6144,Z1280,Z1280⟩,⟨Z2318,Z6971,Z2318,Z2318⟩,⟨Z3185,(R (R Z7768 u58 58) u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1534,Z6278,Z1534,Z1534⟩,⟨(R u49 Z2515 49),(R (R Z7172 u58 58) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3380⟩,⟨⟨(R u79 Z755 79),(R (R Z5731 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6488 u118 118),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2697,(R Z7331 u58 58),Z2697,Z2697⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5126,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1080 24),Z5862,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2147,(R Z6680 u108 108),Z2147,Z2147⟩,⟨(R u63 Z3025 63),(R Z7647 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z5294,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u26 Z1310 26) u58 58),Z6172,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2351,(R (R Z7029 u108 108) u118 118),Z2351,Z2351⟩,⟨(R Z3227 u118 118),(R (R Z7847 u58 58) u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5600 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6328,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u49 Z2551 49),Z7195,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3491⟩,⟨⟨(R (R Z914 u81 81) u90 90),(R (R Z5748 u32 32) u96 96),(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z2003,(R Z6528 u118 118),Z2003,Z2003⟩,⟨(R Z2774 u38 38),Z7355,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5158 u38 38) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1119,Z6056,Z1119,Z1119⟩,⟨(R Z2186 u108 108),(R Z6708 u58 58),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3093 u58 58),(R Z7686 u58 58),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5341 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R Z6214 u108 108),Z1393,Z1393⟩,⟨Z2387,(R Z7067 u58 58),Z2387,Z2387⟩,(R u127 Z3257 127)⟩,⟨⟨Z712,(R (R Z5659 u32 32) u96 96),Z712,Z712⟩,⟨Z1799,Z6408,Z1799,Z1799⟩,⟨(R u113 Z2624 113),Z7248,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3566⟩,⟨⟨Z960,Z5777,Z960,Z960⟩,⟨Z2038,(R Z6566 u58 58),Z2038,Z2038⟩,⟨(R u127 Z2849 127),(R Z7395 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3769⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z5216,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1179 u88 88),Z6104,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2245,Z6911,Z2245,Z2245⟩,⟨(R u63 Z3127 63),(R Z7730 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5386 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1478,Z6248,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7123 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z735 15),(R (R Z5715 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1832,(R Z6446 u58 58),Z1832,Z1832⟩,⟨Z2673,Z7280,Z2673,Z2673⟩,Z3635⟩,⟨⟨(R u24 Z988 24),(R (R Z5798 u38 38) u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R Z2082 u72 72) u102 102),Z6604,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7486 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1063,Z5828,Z1063,Z1063⟩,⟨(R Z2130 u97 97),(R Z6654 u108 108),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3003,(R (R Z7626 u58 58) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5274,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6154,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2328,Z6982,Z2328,Z2328⟩,⟨(R Z3199 u58 58),(R Z7788 u108 108),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z618,(R (R Z5459 u32 32) u96 96),Z618,Z618⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6286 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),Z7178,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3415⟩,⟨⟨(R u15 (R u8 Z767 8) 15),(R (R Z5736 u32 32) u96 96),(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨Z1912,Z6494,Z1912,Z1912⟩,⟨(R u49 Z2701 49),Z7335,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1087 24),Z5902,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2167,(R (R Z6687 u58 58) u108 108),Z2167,Z2167⟩,⟨(R u127 Z3050 127),(R Z7662 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5299,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1341,Z6184,Z1341,Z1341⟩,⟨Z2358,Z7037,Z2358,Z2358⟩,(R u63 Z3237 63)⟩,⟨⟨Z671,(R (R Z5604 u32 32) u96 96),Z671,Z671⟩,⟨(R (R Z1760 u97 97) u102 102),Z6336,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u113 Z2575 113),(R Z7200 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3500⟩,⟨⟨Z934,(R (R Z5752 u32 32) u96 96),Z934,Z934⟩,⟨Z2010,Z6536,Z2010,Z2010⟩,⟨(R Z2778 u38 38),(R Z7361 u58 58),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5162 u38 38) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6068,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2210,Z6884,Z2210,Z2210⟩,⟨(R Z3097 u58 58),Z7694,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z455,(R (R (R (R Z5364 u32 32) u38 38) u96 96) u102 102),Z455,Z455⟩,⟨Z1403,Z6222,Z1403,Z1403⟩,⟨(R Z2396 u102 102),(R Z7081 u58 58),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3261 127)⟩,⟨⟨Z716,Z5668,Z716,Z716⟩,⟨(R Z1814 u97 97),Z6416,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2635 113),Z7254,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩,⟨⟨(R Z966 u81 81),Z5784,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u8 Z2048 8),Z6574,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2859,(R Z7429 u108 108),Z2859,Z2859⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5236 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R u8 Z1192 8) 24),Z6112,(R u24 (R u8 Z1192 8) 24),(R u24 (R u8 Z1192 8) 24)⟩,⟨Z2253,(R Z6915 u118 118),Z2253,Z2253⟩,⟨(R u63 Z3140 63),(R Z7736 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5404,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,Z6252,Z1494,Z1494⟩,⟨Z2476,(R Z7127 u58 58),Z2476,Z2476⟩,Z3318⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u68 Z1848 68),Z6454,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2682,(R (R Z7285 u108 108) u118 118),Z2682,Z2682⟩,Z3642⟩,⟨⟨Z1005,(R (R Z5804 u38 38) u102 102),Z1005,Z1005⟩,⟨Z2095,Z6614,Z2095,Z2095⟩,⟨(R u49 Z2926 49),(R Z7573 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5064 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1071 u81 81),Z5840,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2135 u97 97),(R Z6668 u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3013 u90 90),(R (R Z7632 u58 58) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z300,(R (R Z5278 u38 38) u102 102),Z300,Z300⟩,⟨(R u26 Z1291 26),(R Z6162 u118 118),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2341,(R Z6990 u118 118),Z2341,Z2341⟩,⟨Z3210,(R Z7824 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5463 u32 32) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6298,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z7182,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3452⟩,⟨⟨Z864,(R (R Z5740 u32 32) u96 96),Z864,Z864⟩,⟨(R (R Z1922 u97 97) u102 102),Z6504,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2719 49),(R Z7342 u58 58),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5143 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1091 24),Z6034,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2171,(R Z6694 u118 118),Z2171,Z2171⟩,⟨(R u127 Z3061 127),(R Z7671 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5304,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,Z6192,Z1366,Z1366⟩,⟨Z2367,Z7050,Z2367,Z2367⟩,(R u127 Z3249 127)⟩,⟨⟨Z691,Z5613,Z691,Z691⟩,⟨Z1765,(R Z6344 u118 118),Z1765,Z1765⟩,⟨Z2594,Z7231,Z2594,Z2594⟩,Z3519⟩,⟨⟨(R Z939 u17 17),(R (R Z5757 u38 38) u102 102),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2024,(R Z6551 u108 108),Z2024,Z2024⟩,⟨(R u63 Z2823 63),(R Z7378 u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5172,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1130 24),Z6088,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2230,(R Z6900 u58 58),Z2230,Z2230⟩,⟨(R Z3118 u108 108),Z7702,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5371 u32 32) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u76 Z1440 76),(R Z6230 u58 58),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2401,Z7111,Z2401,Z2401⟩,(R u63 Z3265 63)⟩,⟨⟨Z720,Z5700,Z720,Z720⟩,⟨Z1819,Z6428,Z1819,Z1819⟩,⟨Z2652,(R Z7260 u108 108),Z2652,Z2652⟩,Z3591⟩,⟨⟨(R u24 Z971 24),(R (R Z5790 u38 38) u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2062,(R Z6584 u108 108),Z2062,Z2062⟩,⟨(R u24 Z2872 24),(R Z7443 u58 58),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5258 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u24 Z1204 24) u32 32),Z6124,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R Z2264 u12 12),(R Z6927 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3154 127),Z7751,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5434 u38 38) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1499,Z6260,Z1499,Z1499⟩,⟨(R Z2501 u108 108),Z7155,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3322⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1856,Z6466,Z1856,Z1856⟩,⟨Z2688,(R Z7291 u58 58),Z2688,Z2688⟩,Z3652⟩,⟨⟨(R u68 Z1012 68),(R (R Z5808 u38 38) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2107 u33 33),(R Z6624 u118 118),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2943 113),(R Z7587 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5091 u32 32) u96 96),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1076,Z5855,Z1076,Z1076⟩,⟨Z2140,(R Z6674 u108 108),Z2140,Z2140⟩,⟨(R Z3017 u90 90),Z7640,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z5282 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1299 26),(R Z6168 u58 58),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2345,Z6998,Z2345,Z2345⟩,⟨Z3222,(R (R Z7832 u58 58) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z647 79),Z5506,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6310,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),(R Z7186 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3465⟩,⟨⟨Z903,(R (R Z5744 u32 32) u96 96),Z903,Z903⟩,⟨Z1983,Z6518,Z1983,Z1983⟩,⟨(R u113 Z2744 113),Z7350,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5147 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,Z6044,Z1096,Z1096⟩,⟨Z2181,(R Z6702 u118 118),Z2181,Z2181⟩,⟨Z3079,(R Z7679 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z437 65),Z5314,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,Z6202,Z1376,Z1376⟩,⟨Z2380,Z7058,Z2380,Z2380⟩,(R u127 Z3253 127)⟩,⟨⟨Z705,(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),Z705,Z705⟩,⟨(R Z1788 u33 33),Z6402,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2610 49),(R Z7237 u58 58),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3546⟩,⟨⟨Z949,Z5762,Z949,Z949⟩,⟨Z2030,Z6559,Z2030,Z2030⟩,⟨(R u127 Z2840 127),(R Z7388 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z5202,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1168,(R Z6098 u58 58),Z1168,Z1168⟩,⟨(R Z2240 u108 108),Z6906,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3123 u108 108),(R Z7724 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z492,Z5379,Z492,Z492⟩,⟨Z1468,Z6236,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7119,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z726 15),(R (R Z5711 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1824,Z6438,Z1824,Z1824⟩,⟨Z2668,(R Z7273 u108 108),Z2668,Z2668⟩,Z3613⟩,⟨⟨Z979,(R (R Z5794 u38 38) u102 102),Z979,Z979⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z6596 u118 118),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z2902,(R Z7451 u118 118),Z2902,Z2902⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5264 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1242 26),Z6132,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2300,Z6936,Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R (R Z7762 u58 58) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5449,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,Z6268,Z1510,Z1510⟩,⟨(R Z2505 u108 108),(R (R Z7166 u58 58) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3327⟩,⟨⟨(R u79 Z751 79),(R (R Z5727 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1865 u108 108),(R Z6476 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2693,Z7304,Z2693,Z2693⟩,Z3665⟩,⟨⟨(R Z1045 u17 17),(R (R Z5812 u38 38) u102 102),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2112,Z6632,Z2112,Z2112⟩,⟨(R u113 Z2953 113),(R Z7596 u58 58),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1053,Z5817,Z1053,Z1053⟩,⟨Z2121,Z6644,Z2121,Z2121⟩,⟨Z2994,(R Z7613 u108 108),Z2994,Z2994⟩⟩,⟨⟨Z281,Z5270,Z281,Z281⟩,⟨(R (R Z1282 u81 81) u90 90),Z6148,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2319,Z6972,Z2319,Z2319⟩,⟨Z3191,(R Z7777 u108 108),Z3191,Z3191⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z5456 u32 32) u96 96),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1535,Z6280,Z1535,Z1535⟩,⟨(R u49 Z2518 49),Z7173,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3392⟩,⟨⟨(R u79 Z757 79),(R (R Z5732 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6490 u58 58),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2698,Z7332,Z2698,Z2698⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5127 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1083,Z5882,Z1083,Z1083⟩,⟨Z2149,(R (R Z6682 u108 108) u118 118),Z2149,Z2149⟩,⟨(R u63 Z3037 63),Z7648,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z5295,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u26 Z1311 26) u58 58),Z6174,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2352,(R Z7034 u118 118),Z2352,Z2352⟩,⟨(R Z3228 u118 118),(R (R Z7852 u58 58) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5601 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u33 33),(R Z6330 u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2569 113),(R Z7197 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3495⟩,⟨⟨(R (R Z915 u81 81) u90 90),(R (R Z5749 u32 32) u96 96),(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,⟨Z2004,(R Z6530 u58 58),Z2004,Z2004⟩,⟨Z2775,(R Z7357 u108 108),Z2775,Z2775⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5159 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1123 u88 88),Z6060,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2188 u108 108),(R (R Z6710 u58 58) u118 118),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3094 u58 58),(R (R Z7687 u58 58) u118 118),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5352 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R Z6216 u108 108),Z1394,Z1394⟩,⟨Z2390,Z7071,Z2390,Z2390⟩,(R u127 Z3258 127)⟩,⟨⟨Z713,(R (R Z5660 u32 32) u96 96),Z713,Z713⟩,⟨Z1808,Z6410,Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z7249,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3570⟩,⟨⟨Z961,Z5778,Z961,Z961⟩,⟨(R u8 Z2039 8),(R Z6567 u58 58),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u127 Z2850 127),(R Z7396 u58 58),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3771⟩⟩,⟨⟨⟨Z194,Z5218,Z194,Z194⟩,⟨(R Z1180 u88 88),Z6106,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2247,(R Z6912 u108 108),Z2247,Z2247⟩,⟨(R u63 Z3128 63),(R Z7731 u58 58),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,(R (R Z5389 u38 38) u102 102),Z512,Z512⟩,⟨Z1479,Z6249,Z1479,Z1479⟩,⟨Z2454,Z7124,Z2454,Z2454⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z737 15),(R (R Z5716 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1835,(R Z6447 u58 58),Z1835,Z1835⟩,⟨Z2678,(R Z7282 u58 58),Z2678,Z2678⟩,Z3637⟩,⟨⟨Z998,(R (R Z5801 u38 38) u102 102),Z998,Z998⟩,⟨Z2083,Z6608,Z2083,Z2083⟩,⟨(R Z2910 u88 88),(R Z7487 u58 58),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3886,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1064,Z5833,Z1064,Z1064⟩,⟨(R Z2131 u97 97),(R Z6656 u108 108),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3005,(R Z7629 u58 58),Z3005,Z3005⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5275,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1287 u81 81),Z6156,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2329,Z6983,Z2329,Z2329⟩,⟨(R Z3200 u58 58),(R (R Z7790 u58 58) u108 108),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5460 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6288 u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),Z7179,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3417⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5737 u32 32) u96 96),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6496,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2705 49),(R Z7338 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5140 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1088 24),Z5922,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2168,(R (R Z6688 u58 58) u108 108),Z2168,Z2168⟩,⟨(R u127 Z3051 127),(R Z7668 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u24 (R u8 Z373 8) 24),Z5300,(R u24 (R u8 Z373 8) 24),(R u24 (R u8 Z373 8) 24)⟩,⟨Z1343,Z6186,Z1343,Z1343⟩,⟨Z2360,Z7038,Z2360,Z2360⟩,(R u63 Z3238 63)⟩,⟨⟨Z688,(R (R Z5605 u32 32) u96 96),Z688,Z688⟩,⟨(R (R Z1761 u97 97) u102 102),Z6338,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u113 Z2576 113),Z7220,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3501⟩,⟨⟨Z935,(R (R Z5753 u38 38) u102 102),Z935,Z935⟩,⟨Z2013,Z6538,Z2013,Z2013⟩,⟨(R Z2779 u38 38),(R Z7365 u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5163 u38 38) u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1127 u118 118),Z6080,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2212,Z6890,Z2212,Z2212⟩,⟨Z3099,(R Z7695 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z459,(R (R Z5366 u32 32) u96 96),Z459,Z459⟩,⟨(R u26 Z1409 26),Z6224,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2397,Z7100,Z2397,Z2397⟩,(R u127 Z3262 127)⟩,⟨⟨Z717,(R (R Z5675 u38 38) u102 102),Z717,Z717⟩,⟨(R Z1815 u97 97),Z6420,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2636 113),(R Z7255 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3578⟩,⟨⟨(R Z967 u81 81),Z5785,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u8 Z2049 8),Z6576,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2860,(R Z7433 u58 58),Z2860,Z2860⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5247 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u8 Z1194 8) 24),Z6118,(R u24 (R u8 Z1194 8) 24),(R u24 (R u8 Z1194 8) 24)⟩,⟨Z2254,(R Z6916 u58 58),Z2254,Z2254⟩,⟨(R u127 Z3151 127),Z7738,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5406,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1495,Z6254,Z1495,Z1495⟩,⟨Z2477,(R Z7136 u58 58),Z2477,Z2477⟩,Z3319⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1850,Z6456,Z1850,Z1850⟩,⟨Z2684,(R (R Z7286 u58 58) u108 108),Z2684,Z2684⟩,Z3644⟩,⟨⟨(R u68 Z1006 68),(R (R Z5805 u38 38) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2096,Z6616,Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R Z7577 u58 58),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5077 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u81 81),Z5843,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2136,(R Z6670 u58 58),Z2136,Z2136⟩,⟨(R Z3014 u90 90),Z7633,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R (R Z5279 u38 38) u102 102),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u26 Z1293 26),(R Z6164 u118 118),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2342,Z6993,Z2342,Z2342⟩,⟨Z3213,(R (R Z7825 u108 108) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z634 15),Z5486,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6300,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7183 u108 108),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3456⟩,⟨⟨(R u26 Z875 26),(R (R Z5741 u32 32) u96 96),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1923 u97 97),Z6512,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2738 113),Z7343,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5144 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1092 24),Z6036,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2172,(R Z6696 u118 118),Z2172,Z2172⟩,⟨(R u127 Z3062 127),(R Z7672 u58 58),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z5307,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1367,Z6194,Z1367,Z1367⟩,⟨Z2375,(R Z7052 u58 58),Z2375,Z2375⟩,(R u127 Z3250 127)⟩,⟨⟨Z694,(R (R Z5623 u38 38) u102 102),Z694,Z694⟩,⟨Z1770,(R Z6346 u58 58),Z1770,Z1770⟩,⟨(R u49 Z2596 49),(R Z7233 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3524⟩,⟨⟨(R Z940 u17 17),(R (R Z5758 u38 38) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2027,(R Z6552 u108 108),Z2027,Z2027⟩,⟨(R u63 Z2826 63),Z7380,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5173,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1136 24),Z6090,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R Z2236 u108 108),Z6901,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3120 u108 108),(R Z7703 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z5372 u32 32) u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6231 u58 58),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7113 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨Z721,(R (R (R (R Z5708 u32 32) u38 38) u96 96) u102 102),Z721,Z721⟩,⟨Z1820,(R Z6430 u108 108),Z1820,Z1820⟩,⟨Z2664,Z7262,Z2664,Z2664⟩,Z3593⟩,⟨⟨Z974,(R (R Z5791 u38 38) u102 102),Z974,Z974⟩,⟨Z2064,Z6588,Z2064,Z2064⟩,⟨(R u24 Z2875 24),Z7445,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,Z6126,Z1235,Z1235⟩,⟨(R Z2266 u12 12),Z6929,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3162 127),(R Z7752 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5440,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z6262,Z1500,Z1500⟩,⟨(R Z2502 u108 108),(R Z7156 u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3324⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1857 68),Z6468,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2690,(R (R Z7292 u58 58) u118 118),Z2690,Z2690⟩,Z3656⟩,⟨⟨(R u68 Z1016 68),(R (R Z5809 u38 38) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2108 u33 33),(R Z6626 u58 58),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2946 113),Z7588,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5093 u38 38) u102 102),Z35,Z35⟩,⟨(R u24 Z1077 24),Z5857,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2141,(R Z6676 u108 108),Z2141,Z2141⟩,⟨Z3018,(R Z7641 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5284 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1300 26),Z6169,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2347,(R Z6999 u118 118),Z2347,Z2347⟩,⟨(R Z3224 u118 118),(R (R Z7836 u58 58) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5587 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,Z6312,Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R Z7187 u58 58),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3467⟩,⟨⟨(R (R Z911 u81 81) u90 90),(R (R Z5745 u32 32) u96 96),(R (R Z911 u81 81) u90 90),(R (R Z911 u81 81) u90 90)⟩,⟨Z1989,Z6520,Z1989,Z1989⟩,⟨(R u113 Z2745 113),(R Z7351 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5151,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z6050,Z1107,Z1107⟩,⟨Z2182,(R Z6704 u118 118),Z2182,Z2182⟩,⟨Z3088,(R (R Z7680 u108 108) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z440 65),Z5315,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z6204,Z1382,Z1382⟩,⟨Z2381,(R Z7063 u108 108),Z2381,Z2381⟩,(R u127 Z3254 127)⟩,⟨⟨Z706,(R (R Z5655 u32 32) u96 96),Z706,Z706⟩,⟨(R Z1789 u33 33),Z6404,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2621 113),Z7245,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3547⟩,⟨⟨Z950,Z5774,Z950,Z950⟩,⟨Z2035,Z6560,Z2035,Z2035⟩,⟨(R u127 Z2841 127),(R Z7389 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z5209,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1174,(R Z6099 u58 58),Z1174,Z1174⟩,⟨Z2241,Z6907,Z2241,Z2241⟩,⟨Z3124,(R (R Z7725 u108 108) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z496 76),Z5380,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1469,Z6242,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7120,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z727 15),(R (R Z5712 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1826,Z6440,Z1826,Z1826⟩,⟨Z2669,Z7275,Z2669,Z2669⟩,Z3620⟩,⟨⟨(R u24 Z981 24),(R (R Z5795 u38 38) u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6598 u58 58),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R Z2906 u118 118),(R Z7452 u58 58),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3816⟩⟩,⟨⟨⟨Z244,(R (R Z5265 u32 32) u96 96),Z244,Z244⟩,⟨Z1273,Z6136,Z1273,Z1273⟩,⟨Z2301,(R Z6944 u118 118),Z2301,Z2301⟩,⟨(R u127 Z3166 127),(R Z7765 u58 58),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5450,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1517 26),Z6272,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2509 49),(R Z7169 u58 58),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3372⟩,⟨⟨(R u79 Z752 79),(R (R Z5728 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z6480,Z1871,Z1871⟩,⟨Z2694,(R Z7305 u118 118),Z2694,Z2694⟩,Z3666⟩,⟨⟨(R Z1046 u17 17),(R (R Z5813 u38 38) u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2113,(R Z6634 u108 108),Z2113,Z2113⟩,⟨(R u113 Z2955 113),Z7598,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1057,Z5823,Z1057,Z1057⟩,⟨Z2125,(R Z6648 u118 118),Z2125,Z2125⟩,⟨Z2997,(R Z7617 u58 58),Z2997,Z2997⟩⟩,⟨⟨Z290,Z5271,Z290,Z290⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6150 u108 108),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2326,(R Z6977 u108 108),Z2326,Z2326⟩,⟨Z3192,Z7779,Z3192,Z3192⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R (R Z5457 u32 32) u96 96),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1546,Z6282,Z1546,Z1546⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7176,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3395⟩,⟨⟨(R u15 (R u8 Z760 8) 15),(R (R Z5734 u32 32) u96 96),(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6491 u58 58),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2699,Z7333,Z2699,Z2699⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5137,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1085,Z5886,Z1085,Z1085⟩,⟨Z2151,(R (R Z6684 u108 108) u118 118),Z2151,Z2151⟩,⟨(R u127 Z3045 127),Z7649,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),Z5296,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u26 Z1313 26) u58 58),Z6176,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2354,(R Z7035 u58 58),Z2354,Z2354⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z660 79),(R (R Z5602 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6332 u108 108),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2570 113),Z7198,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3496⟩,⟨⟨Z917,(R (R Z5750 u32 32) u96 96),Z917,Z917⟩,⟨Z2006,(R Z6532 u58 58),Z2006,Z2006⟩,⟨(R Z2776 u38 38),Z7359,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5160 u38 38) u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6062,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2189,(R (R Z6711 u58 58) u118 118),Z2189,Z2189⟩,⟨(R Z3095 u58 58),Z7688,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5354 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1396 26),Z6218,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2393,(R Z7077 u108 108),Z2393,Z2393⟩,(R u127 Z3259 127)⟩,⟨⟨Z714,(R (R Z5661 u32 32) u96 96),Z714,Z714⟩,⟨(R Z1812 u97 97),Z6412,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2633 113),Z7250,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3572⟩,⟨⟨(R Z964 u81 81),Z5779,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u8 Z2040 8),(R Z6568 u58 58),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u127 Z2852 127),(R (R Z7397 u58 58) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5219,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R u8 Z1185 8) 24),Z6108,(R u24 (R u8 Z1185 8) 24),(R u24 (R u8 Z1185 8) 24)⟩,⟨Z2248,Z6913,Z2248,Z2248⟩,⟨(R u63 Z3136 63),(R (R Z7732 u58 58) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z524 15),Z5394,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1481,Z6250,Z1481,Z1481⟩,⟨Z2465,Z7125,Z2465,Z2465⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1843 u4 4),(R Z6448 u58 58),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2679,(R Z7283 u108 108),Z2679,Z2679⟩,Z3639⟩,⟨⟨(R u68 Z999 68),(R (R Z5802 u38 38) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2084,(R Z6610 u108 108),Z2084,Z2084⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7488 u58 58) u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5062 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,Z5838,Z1065,Z1065⟩,⟨(R Z2133 u97 97),Z6660,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3008,(R Z7630 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5276,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u26 Z1289 26),Z6158,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2330,(R Z6987 u108 108),Z2330,Z2330⟩,⟨(R Z3203 u58 58),(R Z7795 u58 58),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5461 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6290 u58 58),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),Z7180,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3420⟩,⟨⟨(R u79 Z788 79),(R (R Z5738 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6498,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2706 49),Z7340,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5141 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1089 24),Z6030,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2169,Z6690,Z2169,Z2169⟩,⟨(R u127 Z3056 127),Z7669,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u8 (R Z375 u4 4) 8),Z5301,(R u8 (R Z375 u4 4) 8),(R u8 (R Z375 u4 4) 8)⟩,⟨Z1363,Z6188,Z1363,Z1363⟩,⟨Z2361,Z7042,Z2361,Z2361⟩,(R u63 Z3247 63)⟩,⟨⟨Z689,(R (R Z5606 u32 32) u96 96),Z689,Z689⟩,⟨(R Z1762 u97 97),Z6340,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2577 113),(R Z7226 u58 58),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3505⟩,⟨⟨Z936,(R (R Z5755 u38 38) u102 102),Z936,Z936⟩,⟨Z2015,Z6540,Z2015,Z2015⟩,⟨Z2806,Z7367,Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5164 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z6082 u108 108),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2214,Z6891,Z2214,Z2214⟩,⟨Z3108,(R Z7696 u58 58),Z3108,Z3108⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z5367 u32 32) u96 96),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u76 Z1428 76),(R Z6226 u118 118),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2398 u102 102),(R Z7106 u58 58),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3263 127)⟩,⟨⟨Z718,(R (R Z5676 u38 38) u102 102),Z718,Z718⟩,⟨(R Z1817 u97 97),Z6422,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2645,(R Z7256 u58 58),Z2645,Z2645⟩,Z3579⟩,⟨⟨(R Z969 u81 81),Z5788,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u8 Z2050 8),Z6580,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2870,Z7434,Z2870,Z2870⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5248,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R u8 Z1198 8) 24),Z6120,(R u24 (R u8 Z1198 8) 24),(R u24 (R u8 Z1198 8) 24)⟩,⟨Z2256,Z6920,Z2256,Z2256⟩,⟨(R u127 Z3152 127),Z7741,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5413,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1496,Z6256,Z1496,Z1496⟩,⟨Z2478,(R Z7144 u58 58),Z2478,Z2478⟩,Z3320⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u68 Z1851 68),Z6460,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2685,(R Z7289 u58 58),Z2685,Z2685⟩,Z3647⟩,⟨⟨(R u68 Z1010 68),(R (R Z5806 u38 38) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2104 u33 33),Z6618,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2935 u58 58),Z7579,(R Z2935 u58 58),(R Z2935 u58 58)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5079 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u81 81),Z5845,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2137,(R Z6671 u58 58),Z2137,Z2137⟩,⟨(R Z3015 u90 90),Z7635,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R (R Z5280 u38 38) u102 102),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u26 Z1294 26),(R Z6166 u58 58),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2343,Z6994,Z2343,Z2343⟩,⟨Z3215,(R (R Z7826 u58 58) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),Z5500,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6304,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z7184,Z2541,Z2541⟩,Z3458⟩,⟨⟨(R Z887 u17 17),(R (R Z5742 u32 32) u96 96),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z1977,(R Z6514 u108 108),Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z7344,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5145 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1094,Z6038,Z1094,Z1094⟩,⟨Z2179,(R Z6699 u58 58),Z2179,Z2179⟩,⟨(R u127 Z3063 127),(R Z7673 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z5308,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,Z6196,Z1369,Z1369⟩,⟨Z2377,Z7056,Z2377,Z2377⟩,(R u127 Z3251 127)⟩,⟨⟨Z695,Z5650,Z695,Z695⟩,⟨Z1783,(R Z6347 u58 58),Z1783,Z1783⟩,⟨(R u49 Z2597 49),Z7234,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3525⟩,⟨⟨(R Z941 u17 17),(R (R Z5759 u38 38) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2028,Z6556,Z2028,Z2028⟩,⟨(R u127 Z2834 127),(R Z7381 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5179,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,Z6092,Z1155,Z1155⟩,⟨(R Z2237 u108 108),Z6902,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3121 u108 108),(R Z7704 u58 58),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z486 76),Z5376,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1447,(R Z6232 u58 58),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7117 u58 58),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨Z722,(R (R Z5709 u32 32) u96 96),Z722,Z722⟩,⟨Z1821,(R Z6432 u108 108),Z1821,Z1821⟩,⟨Z2666,(R Z7264 u58 58),Z2666,Z2666⟩,Z3595⟩,⟨⟨(R u24 Z975 24),(R (R Z5792 u38 38) u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2073,Z6590,Z2073,Z2073⟩,⟨(R u24 Z2878 24),Z7446,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5261 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),Z6128,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2267 u12 12),(R Z6930 u118 118),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3163 127),(R Z7758 u58 58),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5443 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1506 26),Z6264,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2503 u108 108),(R Z7157 u58 58),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3325⟩,⟨⟨(R u79 Z749 79),(R (R Z5725 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1860 68),Z6472,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2691,Z7295,Z2691,Z2691⟩,Z3661⟩,⟨⟨(R Z1018 u88 88),(R (R Z5810 u38 38) u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2109 u33 33),(R Z6627 u58 58),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2947 113),Z7590,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5116 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1078 24),Z5858,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2143,(R Z6678 u108 108),Z2143,Z2143⟩,⟨(R u63 Z3019 63),(R Z7642 u58 58),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z340 79),Z5288,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1302 26),Z6170,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2348,Z7019,Z2348,Z2348⟩,⟨(R Z3225 u118 118),(R (R Z7845 u58 58) u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5598 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1733 u33 33) u38 38),Z6316,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u49 Z2547 49),Z7191,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3488⟩,⟨⟨(R (R Z912 u81 81) u90 90),(R (R Z5746 u32 32) u96 96),(R (R Z912 u81 81) u90 90),(R (R Z912 u81 81) u90 90)⟩,⟨Z2001,Z6522,Z2001,Z2001⟩,⟨(R Z2750 u118 118),Z7353,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z5153,Z88,Z88⟩,⟨Z1108,Z6052,Z1108,Z1108⟩,⟨(R Z2183 u108 108),(R Z6706 u58 58),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3091,(R (R Z7681 u58 58) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5316 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,Z6208,Z1390,Z1390⟩,⟨Z2384,Z7065,Z2384,Z2384⟩,(R u127 Z3255 127)⟩,⟨⟨Z707,(R (R Z5656 u32 32) u96 96),Z707,Z707⟩,⟨Z1796,Z6406,Z1796,Z1796⟩,⟨(R u113 Z2622 113),(R Z7246 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3563⟩,⟨⟨Z951,Z5775,Z951,Z951⟩,⟨Z2036,(R Z6562 u118 118),Z2036,Z2036⟩,⟨(R u127 Z2846 127),(R (R Z7390 u108 108) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z5210,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R Z1176 u88 88),(R Z6100 u58 58),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2243,Z6909,Z2243,Z2243⟩,⟨(R u63 Z3125 63),(R (R Z7726 u58 58) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z5383 u38 38) u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1470,Z6244,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7121,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5713 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1829,(R Z6442 u118 118),Z1829,Z1829⟩,⟨Z2670,(R Z7276 u118 118),Z2670,Z2670⟩,Z3632⟩,⟨⟨(R u24 Z983 24),(R (R Z5796 u38 38) u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z6599 u58 58),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7472 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3817⟩⟩,⟨⟨⟨Z247,(R (R Z5266 u32 32) u96 96),Z247,Z247⟩,⟨Z1274,Z6138,Z1274,Z1274⟩,⟨Z2312,Z6959,Z2312,Z2312⟩,⟨Z3175,(R Z7766 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z5451,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u26 Z1518 26),(R Z6274 u108 108),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2510 49),(R Z7170 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3375⟩,⟨⟨(R u79 Z753 79),(R (R Z5729 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z6482,Z1885,Z1885⟩,⟨Z2695,(R Z7306 u58 58),Z2695,Z2695⟩,Z3668⟩,⟨⟨(R Z1048 u17 17),(R (R Z5814 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2115,(R Z6636 u108 108),Z2115,Z2115⟩,⟨(R u113 Z2956 113),(R Z7600 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29259 ok29259)
