import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24822 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123151745310760) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 8264979114614571089974) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081278475) (lf 74772159692808) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121147447) (lf 91266713518118) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 1135006070465789968) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 9150593984532266614870) (lf 64325255864371) (lf 64325255864371)) (node (lf 12470512451469747699730) (lf 1044909887320719368) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754468946108) (lf 9002857885863061717048) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12147925139) (lf 8043699234030272217112) (lf 12147925139) (lf 12147925139)) (node (lf 35737953542185) (lf 1004411579695415334) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718491165) (lf 76973062357004) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375401) (lf 1098986069003436100) (lf 3375401) (lf 3375401))) (node (node (lf 33537050976269) (lf 1116991671687872552) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971869) (lf 111057050402890) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638257863) (lf 1044928579017981988) (lf 15638257863) (lf 15638257863)) (lf 3228003))) (node (node (node (lf 1597587) (lf 123156241842240) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 9298077849736501100602) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 6936741458422261956616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500640313) (lf 7305793452179133595690) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5167521805) (lf 927853678659469328) (lf 5167521805) (lf 5167521805)) (node (lf 64324987297813) (lf 74773166751752) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154513055892) (lf 76971719819276) (lf 134154513055892) (lf 134154513055892)) (node (lf 140754267586782) (lf 1044936275599753272) (lf 140754267586782) (lf 140754267586782))) (node (node (lf 10268893331) (lf 85766202261532) (lf 10268893331) (lf 10268893331)) (node (lf 136351858475188) (lf 1004413779524010034) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555800657) (lf 6789167512429386874900) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359035) (lf 111057922916426) (lf 3359035) (lf 3359035))) (node (node (lf 846764701413228684) (lf 927853678659469352) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 581699) (lf 134148203995216) (lf 581699) (lf 581699)) (node (lf 7449960523) (lf 103359462211620) (lf 7449960523) (lf 7449960523)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 1008926174237950042) (lf 10000375941) (lf 10000375941)) (node (lf 7315365931) (lf 1008919572671742016) (lf 7315365931) (lf 7315365931)) (node (lf 59928820162573) (lf 828737104132898824) (lf 59928820162573) (lf 59928820162573)) (node (lf 1121531563521933496) (lf 6936804531906789441586) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1171591) (lf 1135030259721961488) (lf 1171591) (lf 1171591)) (node (lf 1098981675319574676) (lf 122604942458892) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526963769431) (lf 765688909715030028) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 103359999246396) (lf 3195139) (lf 3195139))) (node (node (lf 84628054252200188107210760) (lf 7527109337371195686940) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 103360469008444) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 882786896731209748) (lf 1892581) (lf 1892581)) (node (lf 3375433) (lf 134148204101720) (lf 3375433) (lf 3375433))) (node (node (lf 1269911) (lf 1135043453861691432) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 127550597431391) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846332147) (lf 115454224498724) (lf 16846332147) (lf 16846332147)) (lf 89620666875920))) (node (node (node (lf 13356032135) (lf 1008892084880637968) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 9298122895628379537484) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122059683872910) (lf 8560172030501967134728) (lf 122059683872910) (lf 122059683872910)) (node (lf 16846250171) (lf 1044932977064804402) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161191059) (lf 810731500105793560) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 122607894986788) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003407855771) (lf 846753703007846412) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424537) (lf 891820484533469252) (lf 3424537) (lf 3424537))) (node (node (lf 3959660571) (lf 8265105201110486532124) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 1044942872669577284) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 765703198936973348) (lf 7047258181) (lf 7047258181)) (lf 3490139)) (node (node (lf 10805813401) (lf 7896125296833490157620) (lf 10805813401) (lf 10805813401)) (node (lf 5973270537) (lf 9002641686692668473352) (lf 5973270537) (lf 5973270537)) (node (lf 16712114419) (lf 6936804525309719674918) (lf 16712114419) (lf 16712114419)) (lf 963859940656201752)))) (node (node (node (node (lf 1138821) (lf 963877534721294388) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 1116992771199598646) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416455883) (lf 1044909887320260616) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130775) (lf 1044926379995136038) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624254603) (lf 1008906378532012048) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 9298167939321234718810) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 666609713080860684) (lf 14430134419) (lf 14430134419)) (node (lf 1056879) (lf 8560172056890246201400) (lf 1056879) (lf 1056879))) (node (node (lf 10268876933) (lf 8043744270026546003992) (lf 10268876933) (lf 10268876933)) (node (lf 66524279119913) (lf 1099000915765919782) (lf 66524279119913) (lf 66524279119913)) (node (lf 105181121531399715726917660) (lf 76973062422540) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3522857) (lf 108858899562566) (lf 3522857) (lf 3522857))) (node (node (lf 85837127663781805736280084) (lf 1008906378532012072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 122609103208522) (lf 138551150198940) (lf 138551150198940)) (node (lf 15503777959) (lf 97861903990820) (lf 15503777959) (lf 15503777959)) (lf 3244397))) (node (node (node (lf 1409359877) (lf 1008918473160097827) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786378424328) (lf 8265123232001670463546) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535388921869) (lf 765686709349597192) (lf 44535388921869) (lf 44535388921869)) (node (lf 113643749955258445145505848) (lf 891806190077001770) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85771370446980) (lf 1117004865827602448) (lf 85771370446980) (lf 85771370446980)) (node (lf 101716973740181) (lf 1098953083654496264) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 6936723446222775697420) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8658067521) (lf 1044936275868319800) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159251) (lf 1116978477548240924) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 122607492595762) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537232) (lf 9002812830075578630164) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3350935) (lf 6174736464) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 1117004865827602472) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 1044950569250971730) (lf 1630403) (lf 1630403)) (node (lf 137454725709994) (lf 103361341259812) (lf 137454725709994) (lf 137454725709994)) (lf 3187075))) (node (node (node (lf 1105927) (lf 1135030262339436640) (lf 1105927) (lf 1105927)) (node (lf 7315169293) (lf 1117010363385823296) (lf 7315169293) (lf 7315169293)) (node (lf 59929625468941) (lf 7231970428395444469768) (lf 59929625468941) (lf 59929625468941)) (node (lf 8389615707) (lf 846774591849726002) (lf 8389615707) (lf 8389615707))) (node (node (lf 82209907356971112272592904) (lf 8264843990133075312664) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855654) (lf 1004411578487455764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882073) (lf 6936804511016068513804) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326211) (lf 1098981670956695612) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462601) (lf 981870486714056732) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126003273486450858) (lf 103360469106748) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876131) (lf 9002902902068126203924) (lf 1876131) (lf 1876131)) (lf 3244363)) (node (node (lf 1826967) (lf 837768491032854580) (lf 1826967) (lf 1826967)) (node (lf 963883583311200390) (lf 6124949611188743929864) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577880243) (lf 7248412708) (lf 16577880243) (lf 16577880243)) (lf 4496818192))) (node (node (node (lf 22541666164741) (lf 4295294992) (lf 22541666164741) (lf 22541666164741)) (node (lf 133603213615283) (lf 9150593979034708475980) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412365) (lf 891787498916200456) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329366109) (lf 1098976173398622258) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 8264952076524132401176) (lf 14161240211) (lf 14161240211)) (node (lf 1107986125593821334) (lf 122608834625572) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126021967331868826) (lf 882782498684698636) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490077) (lf 909834884116725828) (lf 3490077) (lf 3490077))) (node (node (lf 10537361555) (lf 9150566931048665137180) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 1099000917779185732) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693605) (lf 91264834125860) (lf 7315693605) (lf 7315693605)) (lf 3277149)) (node (node (lf 303139) (lf 9298077846437966217268) (lf 303139) (lf 303139)) (node (lf 5436383241) (lf 666607517010395144) (lf 5436383241) (lf 5436383241)) (node (lf 16443662517) (lf 8560118003799113007142) (lf 16443662517) (lf 16443662517)) (lf 1116999920173121560)))) (node (node (node (node (lf 1138823) (lf 1008913531129298998) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 9150548930943806783542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 6936723444023752441864) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781975) (lf 6936804527508742930474) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624369291) (lf 1135009369000722448) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286613) (lf 1004393985495842824) (lf 33538930286613) (lf 33538930286613)) (node (lf 8929206034056095482002) (lf 8559955859918876213260) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 974943) (lf 909828285167910968) (lf 974943) (lf 974943))) (node (node (lf 12147990677) (lf 8265123213309972791320) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023577) (lf 1004411579963850794) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 828743699055018004) (lf 778331) (lf 778331)) (node (lf 3309875) (lf 1098987168514900038) (lf 3309875) (lf 3309875))) (node (node (lf 103914386186381) (lf 1116994970222805032) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 122609640030288) (lf 516155) (lf 516155)) (node (lf 66527500738601) (lf 882806686598234148) (lf 66527500738601) (lf 66527500738601)) (lf 3178869))) (node (node (node (lf 2483134469) (lf 1008919577168183374) (lf 2483134469) (lf 2483134469)) (node (lf 12550758539) (lf 9298167921729048674362) (lf 12550758539) (lf 12550758539)) (node (lf 59929625469003) (lf 7231925392399170682888) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905775456441) (lf 93464394596394) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 918820095354028164) (lf 1117005965339246608) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573461) (lf 1004400582834143244) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 747674511205515276) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050873) (lf 8560172059089269456956) (lf 17249050873) (lf 17249050873))) (node (node (lf 14429905047) (lf 7527082315773431414812) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124557991190806554) (lf 1004413779926663224) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17181712606) (lf 828743702544842772) (lf 17181712606) (lf 17181712606)) (node (lf 3473729) (lf 127550328897616) (lf 3473729) (lf 3473729))) (node (node (lf 221199) (lf 1008923970718318632) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 127550328922200) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960527) (lf 107758045659172) (lf 7449960527) (lf 7449960527)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 810731499300257808) (lf 9597689991) (lf 9597689991)) (node (lf 1400999) (lf 1117015860944044096) (lf 1400999) (lf 1400999)) (node (lf 112713499443340) (lf 846751502910849032) (lf 112713499443340) (lf 112713499443340)) (node (lf 8255135803) (lf 882803388868755506) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389081661512712200) (lf 837753097467265048) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107957911) (lf 1004418175557320724) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901657) (lf 828739303156154380) (lf 8120901657) (lf 8120901657)) (node (lf 3440913) (lf 103361341489212) (lf 3440913) (lf 3440913))) (node (node (lf 101715631349897) (lf 7600977378459460927516) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548349) (lf 1004411581708681284) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 81371108868116) (lf 1892515) (lf 1892515)) (lf 3227987)) (node (node (lf 4362346525) (lf 918833285130879028) (lf 4362346525) (lf 4362346525)) (node (lf 5436399685) (lf 7231754255613330292744) (lf 5436399685) (lf 5436399685)) (node (lf 2007157) (lf 7248478244) (lf 2007157) (lf 2007157)) (lf 123156241842192))) (node (node (node (lf 2751602697) (lf 136347495235600) (lf 2751602697) (lf 2751602697)) (node (lf 8929061901273753084066) (lf 9298122896727891165262) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412305) (lf 945830694042075144) (lf 53331750412305) (lf 53331750412305)) (node (lf 114852675792889672658419772) (lf 7231970454783723536440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29139004497941) (lf 7527091320773662916632) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 122609640030244) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 891789697402585100) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195173) (lf 1044942872669454404) (lf 3195173) (lf 3195173))) (node (node (lf 12550627475) (lf 9298275991627431346204) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 1004418178912763974) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 91266713174052) (lf 16443580645) (lf 16443580645)) (lf 3375457)) (node (node (lf 1400995) (lf 8265105214304626065460) (lf 1400995) (lf 1400995)) (node (lf 7047159889) (lf 9002677715489687502856) (lf 7047159889) (lf 7047159889)) (node (lf 136905641205941) (lf 846767995585265702) (lf 136905641205941) (lf 136905641205941)) (lf 963877533110681628)))) (node (node (node (node (lf 1204363) (lf 112163272884288) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 1008908577555349562) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478226456770) (lf 8560036922513145774088) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2039929) (lf 7231970447087142141994) (lf 2039929) (lf 2039929))) (node (node (lf 15944059559941) (lf 119852807749648) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325255864341) (lf 1004411577682149384) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443285653) (lf 846753699786424332) (lf 16443285653) (lf 16443285653)) (node (lf 2105567) (lf 101162318168120) (lf 2105567) (lf 2105567))) (node (node (lf 3691192343) (lf 9298167903037351002136) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297269) (lf 122606955888682) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827035) (lf 81369766330388) (lf 1827035) (lf 1827035)) (node (lf 3424567) (lf 111056849076298) (lf 3424567) (lf 3424567))) (node (node (lf 103914386137229) (lf 117653516058664) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 14966030416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136355080093924) (lf 1044936275599491108) (lf 136355080093924) (lf 136355080093924)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 1008923977362178134) (lf 4630814725) (lf 4630814725)) (node (lf 4093992997) (lf 981896874993221696) (lf 4093992997) (lf 4093992997)) (node (lf 59928820162629) (lf 9002812823478508863496) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303956185273) (lf 1098971775352045610) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1140973575) (lf 1008926169741606928) (lf 1140973575) (lf 1140973575)) (node (lf 134702859460757) (lf 76972189941772) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 7305676342096147333132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018081) (lf 891816086486958140) (lf 17249018081) (lf 17249018081))) (node (node (lf 48932092846101) (lf 819740898383806492) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399583387) (lf 122607895248952) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 846758099712180244) (lf 942181) (lf 942181)) (node (lf 3178821) (lf 1099005860212703312) (lf 3178821) (lf 3178821))) (node (node (lf 1319067) (lf 1117012562409111592) (lf 1319067) (lf 1319067)) (node (lf 1026932878448541828) (lf 134155384815704) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852679251) (lf 108857020432420) (lf 7852679251) (lf 7852679251)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 837755296490422288) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 8265069198701746569292) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 7305793433487435923464) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980598971) (lf 9002902918560800620594) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 981868287690604568) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669463) (lf 1099000914557960212) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 846753701128798220) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277077) (lf 1044938474891575356) (lf 3277077) (lf 3277077))) (node (node (lf 828746454143238280) (lf 9150503880653881835548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311931) (lf 1004418178778546244) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 81371108933652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)) (node (node (lf 6509830169) (lf 1008905279020466228) (lf 6509830169) (lf 6509830169)) (node (lf 5973352519) (lf 630578720528236552) (lf 5973352519) (lf 5973352519)) (node (lf 13724936103172250681396) (lf 1099005860212703268) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 878300893584719896))) (node (node (node (lf 9195012228) (lf 918833285130780688) (lf 9195012228) (lf 9195012228)) (node (lf 1482805) (lf 9298167932724164952142) (lf 1482805) (lf 1482805)) (node (lf 6510223377) (lf 74774039101448) (lf 6510223377) (lf 6510223377)) (node (lf 141304224719037) (lf 846777890921480248) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86321931657363) (lf 1008889885857677336) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023607) (lf 134155384815652) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 909804097791148044) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326245) (lf 107759388000324) (lf 3326245) (lf 3326245))) (node (node (lf 14698373275) (lf 918833285130780712) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 1044943972181205062) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 882798990016725028) (lf 7047274567) (lf 7047274567)) (lf 3490145)) (node (node (lf 6778331173) (lf 9150593965840568942644) (lf 6778331173) (lf 6778331173)) (node (lf 12101532535098593296392) (lf 846751500763168776) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16443547829) (lf 891803991053746214) (lf 16443547829) (lf 16443547829)) (lf 102265520603176))))) (node (node (node (node (node (lf 155659) (lf 123158389325864) (lf 155659) (lf 155659)) (node (lf 10846928731713944436742) (lf 918834384642506806) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99740291233317385855918146) (lf 945830694041714696) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986667575) (lf 1098969576328790054) (lf 7986667575) (lf 7986667575))) (node (node (lf 9597722763) (lf 100059853537296) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834789) (lf 9298167937122211463254) (lf 33538661834789) (lf 33538661834789)) (node (lf 12470512453668770955282) (lf 1044909887589253128) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139105000128700) (lf 7305793459875714990136) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 86321931657349) (lf 8265060162915189489688) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542169) (lf 1004418176765280294) (lf 35737953542169) (lf 35737953542169)) (node (lf 12839492374438441861196) (lf 1098955282677628940) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3424553) (lf 108857557385286) (lf 3424553) (lf 3424553))) (node (node (lf 51129237020685) (lf 1135006070465789992) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916332548252) (lf 122609103142986) (lf 103916332548252) (lf 103916332548252)) (node (lf 15638257831) (lf 93465736462372) (lf 15638257831) (lf 15638257831)) (lf 3260771))) (node (node (node (lf 7158066364012550996100) (lf 123151745310784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 8265069188806141919290) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 7231889363602151653384) (lf 1679437) (lf 1679437)) (node (lf 113643749955258445950943288) (lf 882798990822244394) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5167620109) (lf 963882476215304208) (lf 5167620109) (lf 5167620109)) (node (lf 93091568025198314593337380) (lf 122604674023432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16376168596) (lf 1044912086343516172) (lf 16376168596) (lf 16376168596)) (node (lf 2105473) (lf 101162318233656) (lf 2105473) (lf 2105473))) (node (node (lf 10268893319) (lf 918820090991149084) (lf 10268893319) (lf 10268893319)) (node (lf 1116994424628740248) (lf 97862910869554) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 70925010313305) (lf 765693305882492948) (lf 70925010313305) (lf 70925010313305)) (node (lf 3391803) (lf 115454627168336) (lf 3391803) (lf 3391803))) (node (node (lf 846763051944411276) (lf 963882476215304232) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 134155384815696) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 103359999082532) (lf 16846250187) (lf 16846250187)) (lf 3473785))) (node (node (node (lf 13221601413) (lf 1008926176385433690) (lf 13221601413) (lf 13221601413)) (node (lf 7315218445) (lf 1117005965339246656) (lf 7315218445) (lf 7315218445)) (node (lf 59929625468997) (lf 828737104401334280) (lf 59929625468997) (lf 59929625468997)) (node (lf 1153058410315186360) (lf 828760193340211250) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13892706439) (lf 1135043453861691408) (lf 13892706439) (lf 13892706439)) (node (lf 1098981675520925844) (lf 122604942622732) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 53332287348761) (lf 801717704855011340) (lf 53332287348761) (lf 53332287348761)) (node (lf 3285391) (lf 103360267681852) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107194376) (lf 8264979100320919928860) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109979) (lf 1004418178241675324) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 8560172037099036901396) (lf 1925349) (lf 1925349)) (lf 3457353)) (node (node (lf 1269903) (lf 819754092523339828) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 134155384815724) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443662547) (lf 5906235428) (lf 16443662547) (lf 16443662547)) (lf 10939072528))) (node (node (node (lf 7305658333200028598407) (lf 1134992876326060048) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031319405306755432466) (lf 8265123241897275113548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 122059683840142) (lf 882780301003620360) (lf 122059683840142) (lf 122059683840142)) (node (lf 16846119099) (lf 97863783284786) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 7527082313574408159256) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277862) (lf 122608163455012) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003407790235) (lf 7305793435686459179020) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490073) (lf 8560181070686570725444) (lf 3490073) (lf 3490073))) (node (node (lf 6107144219) (lf 9150548916650155622428) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 107759388057668) (lf 8389107771) (lf 8389107771)) (node (lf 7047258149) (lf 828753594659684388) (lf 7047258149) (lf 7047258149)) (lf 3539291)) (node (node (lf 15100813469) (lf 8043699249423435006004) (lf 15100813469) (lf 15100813469)) (node (lf 7047012361) (lf 666607514057605128) (lf 7047012361) (lf 7047012361)) (node (lf 136905641320629) (lf 7231952430489609371686) (lf 136905641320629) (lf 136905641320629)) (lf 963877532842246168)))) (node (node (node (node (lf 1204357) (lf 1008913530995081268) (lf 1204357) (lf 1204357)) (node (lf 12282290311) (lf 8265060179407863906358) (lf 12282290311) (lf 12282290311)) (node (lf 129206509478091) (lf 74774038741000) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712130743) (lf 1044926380263669798) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476787339) (lf 1116992771199516688) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 9298276025712291807322) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309248211) (lf 7231790286609372577804) (lf 16309248211) (lf 16309248211)) (node (lf 1056863) (lf 882806689282687032) (lf 1056863) (lf 1056863))) (node (node (lf 12147957909) (lf 8265105198911463276568) (lf 12147957909) (lf 12147957909)) (node (lf 66524279119897) (lf 1004400584847409194) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839492374438441746460) (lf 76973062455308) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3391789) (lf 1098987168514834502) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736280076) (lf 1116992771199516712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913244) (lf 122609103372362) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1108013067185733798) (lf 1044932977064558628) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3260781))) (node (node (node (lf 2483101701) (lf 1008918477656555596) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 9150566947541339553850) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 8560054936911655288840) (lf 51132458688581) (lf 51132458688581)) (node (lf 113643749955257345633878072) (lf 891806191956049962) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 918820095354028164) (lf 1135019264605519888) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025331) (lf 1004384090159480844) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 7231871351402665394188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658034785) (lf 7305793462074738245692) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642899) (lf 1134992876326158364) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 122607492759602) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537184) (lf 6936804515414115024916) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3375425) (lf 127550328864848) (lf 3375425) (lf 3375425))) (node (node (lf 270351) (lf 1135019264605519912) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 122609640243282) (lf 1663171) (lf 1663171)) (node (lf 8389501029) (lf 1098981670956531748) (lf 8389501029) (lf 8389501029)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 1135030259721961539) (lf 2617319431) (lf 2617319431)) (node (lf 7315365901) (lf 1008926169741606976) (lf 7315365901) (lf 7315365901)) (node (lf 112713566560397) (lf 7305757404690416893960) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389615675) (lf 846774592386596914) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035389073414974177288) (lf 9297861658262689251352) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407855638) (lf 1004413777510744084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967257) (lf 7231952416195958210572) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 945859281747066940) (lf 3350935) (lf 3350935))) (node (node (lf 88520954912905) (lf 1008892084880932892) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126003273486450842) (lf 122608163848252) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1925351) (lf 81369766690836) (lf 1925351) (lf 1925351)) (lf 3359055)) (node (node (lf 1826959) (lf 8264979113515059462196) (lf 1826959) (lf 1826959)) (node (lf 1035941177349128326) (lf 6272523563778688778248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846315731) (lf 134148203872292) (lf 16846315731) (lf 16846315731)) (lf 13086752784))) (node (node (node (lf 2751537157) (lf 112155286634512) (lf 2751537157) (lf 2751537157)) (node (lf 102816619585683) (lf 9298167931624653324364) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523155985) (lf 891787499184635912) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329366077) (lf 1044932977333436466) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 9150395792063801491480) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 122609103093796) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 882782498953134092) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522845) (lf 945863679390908484) (lf 3522845) (lf 3522845))) (node (node (lf 10537361547) (lf 9298140883638609985564) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 1004413780866187334) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564549) (lf 91265370996772) (lf 7852564549) (lf 7852564549)) (lf 3293533)) (node (node (lf 319523) (lf 8265069185507607035956) (lf 319523) (lf 319523)) (node (lf 7047159877) (lf 666607517547266056) (lf 7047159877) (lf 7047159877)) (node (lf 16980582645) (lf 828753598149492774) (lf 16980582645) (lf 16980582645)) (lf 1135014318682636312)))) (node (node (node (node (lf 1204359) (lf 963877535123947578) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 8265123229802647207990) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206375243915) (lf 747672310303211528) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577781943) (lf 828755795293700138) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624500363) (lf 112155286831120) (lf 13624500363) (lf 13624500363)) (node (lf 64325524332597) (lf 1004400582565707784) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443400389) (lf 747674506507878412) (lf 16443400389) (lf 16443400389)) (node (lf 115457138689183988937637950) (lf 909828287046959160) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12147925125) (lf 9150566928849641881624) (lf 12147925125) (lf 12147925125)) (node (lf 66524279021593) (lf 1004413778987139114) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 846758097832935444) (lf 778327) (lf 778327)) (node (lf 3424565) (lf 1044943972181180486) (lf 3424565) (lf 3424565))) (node (node (lf 88521223348365) (lf 1135009369000722472) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 6376063056) (lf 516151) (lf 516151)) (node (lf 8121032745) (lf 101160438923300) (lf 8121032745) (lf 8121032745)) (lf 3228021))) (node (node (node (lf 4630618117) (lf 1008919579315667022) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 9298276008120105762874) (lf 15772115115) (lf 15772115115)) (node (lf 51132458688525) (lf 801715505831755784) (lf 51132458688525) (lf 51132458688525)) (node (lf 141303956283625) (lf 93464663031850) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 112160656171140) (lf 1135020364117164048) (lf 112160656171140) (lf 112160656171140)) (node (lf 103916265447573) (lf 882782499154460684) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 6789167508031340363788) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105597) (lf 882808888305942588) (lf 2105597) (lf 2105597))) (node (node (lf 1253401) (lf 8264952078723155656732) (lf 1253401) (lf 1253401)) (node (lf 103916399648939) (lf 122607895183416) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101313184) (lf 9002839851673342902292) (lf 15101313184) (lf 15101313184)) (node (lf 3506497) (lf 7248511056) (lf 3506497) (lf 3506497))) (node (node (lf 188431) (lf 1117010363385823272) (lf 188431) (lf 188431)) (node (lf 15369609413) (lf 7248535640) (lf 15369609413) (lf 15369609413)) (node (lf 2105577) (lf 1044942872669356068) (lf 2105577) (lf 2105577)) (lf 3506557))) (node (node (node (lf 10134560903) (lf 918817891967762448) (lf 10134560903) (lf 10134560903)) (node (lf 1400975) (lf 1135030259721961536) (lf 1400975) (lf 1400975)) (node (lf 13758972044) (lf 8560136001704948105224) (lf 13758972044) (lf 13758972044)) (node (lf 16980599027) (lf 8560172053591711318066) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 83567179005976) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 81370236518420) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 8560117989505461846028) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 1098981670956761148) (lf 3457297) (lf 3457297))) (node (node (lf 6789122479188201341064) (lf 7896125283639350624284) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222026805) (lf 1004413780731969604) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 1098959680724140052) (lf 1990891) (lf 1990891)) (lf 3277139)) (node (node (lf 6509830173) (lf 927840484519837748) (lf 6509830173) (lf 6509830173)) (node (lf 5973270597) (lf 7305541231908302716936) (lf 5973270597) (lf 5973270597)) (node (lf 68727597867123) (lf 134148203937828) (lf 68727597867123) (lf 68727597867123)) (lf 123151745310736))) (node (node (node (lf 2751668233) (lf 138546786926608) (lf 2751668233) (lf 2751668233)) (node (lf 8929043885775664726162) (lf 8265123242996786741326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 74772696924168) (lf 6510223437) (lf 6510223437)) (node (lf 114852675792889672658288700) (lf 7453331383668640809016) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83417800140907063963435012) (lf 9150404799263056248856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 6376063012) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 891789699281633292) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227941) (lf 107759387934788) (lf 3227941) (lf 3227941))) (node (node (lf 14698111123) (lf 819754091852234792) (lf 14698111123) (lf 14698111123)) (node (lf 4094074909) (lf 108858027212870) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 1098969576328445988) (lf 15638241477) (lf 15638241477)) (lf 3408225)) (node (node (lf 1466531) (lf 9150548929844295155764) (lf 1466531) (lf 1466531)) (node (lf 5973352457) (lf 747672307484622856) (lf 5973352457) (lf 5973352457)) (node (lf 16712114357) (lf 8560136018197622521894) (lf 16712114357) (lf 16712114357)) (lf 981891931620196380)))) (node (node (node (node (lf 1335435) (lf 113262784528448) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 1116994970222854202) (lf 57728185999399) (lf 57728185999399)) (node (lf 8043708269824413548682) (lf 747672312182259720) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528306077785) (lf 846770193803214890) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140957189) (lf 123151745286160) (lf 1140957189) (lf 1140957189)) (node (lf 33538661720085) (lf 1004413776705437704) (lf 33538661720085) (lf 33538661720085)) (node (lf 16376283332) (lf 882782497342259212) (lf 16376283332) (lf 16376283332)) (node (lf 2056439) (lf 1098979471933440056) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 810733698323644444) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297241) (lf 1099000916034355242) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 1044916484390027284) (lf 1827031) (lf 1827031)) (node (lf 3506487) (lf 1044946171204337738) (lf 3506487) (lf 3506487))) (node (node (lf 6936696433977169445004) (lf 123151745286184) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601568) (lf 127550328922192) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 101162317971492) (lf 1925227) (lf 1925227)) (lf 3375481))) (node (node (node (lf 9463472261) (lf 1117010368419266646) (lf 9463472261) (lf 9463472261)) (node (lf 2885984269) (lf 1008918473160097856) (lf 2885984269) (lf 2885984269)) (node (lf 44535388872717) (lf 6936804508817045258248) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153058410315284712) (lf 93464663097386) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5301739535) (lf 1117012562409111568) (lf 5301739535) (lf 5301739535)) (node (lf 846777897163571348) (lf 122604942393356) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1108007568553853078) (lf 765688907835981836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105569) (lf 8560181066288524214332) (lf 2105569) (lf 2105569))) (node (node (lf 48932092846089) (lf 7527091322972686172188) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001394393259) (lf 1044936275599810616) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 8560136008302017871892) (lf 942183) (lf 942183)) (node (lf 3260741) (lf 134148204101712) (lf 3260741) (lf 3260741))) (node (node (lf 1319063) (lf 1135026961187029032) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 127550328922204) (lf 1630279) (lf 1630279)) (node (lf 7852679219) (lf 108857557303332) (lf 7852679219) (lf 7852679219)) (lf 3408255))) (node (node (node (lf 13355835527) (lf 85766202163216) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 8043744298613848326220) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 882780299124572168) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315739) (lf 945853783786258482) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659219) (lf 1008889885857480728) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 122606686879780) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 846753701665669132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293461) (lf 9003056046445689634876) (lf 3293461) (lf 3293461))) (node (node (lf 828750302635278472) (lf 9298077833243826683932) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124085) (lf 107758515585092) (lf 4094124085) (lf 4094124085)) (node (lf 1876069) (lf 1098959680724205588) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 4362346513) (lf 1116991671687970868) (lf 4362346513) (lf 4362346513)) (node (lf 7047094343) (lf 630578720796672008) (lf 7047094343) (lf 7047094343)) (node (lf 13724918087124272316468) (lf 134148204101668) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 837759151089598488))) (node (node (node (lf 83572078723204) (lf 927840484519739408) (lf 83572078723204) (lf 83572078723204)) (node (lf 33538930286643) (lf 8265123247394833252438) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728595) (lf 1098953083654373384) (lf 1728595) (lf 1728595)) (node (lf 140754468946164) (lf 846777891189915704) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10268876947) (lf 1116976278525181976) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 1004400584578973734) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057741) (lf 76971720179724) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162407) (lf 1044942872669552708) (lf 3162407) (lf 3162407))) (node (node (lf 8043618171440365453450) (lf 963869282075574312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399665309) (lf 122608834936902) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047274535) (lf 891806189405683748) (lf 7047274535) (lf 7047274535)) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 9298167918430513791028) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12101532535098593280008) (lf 882780298319003656) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 9298276040563618513076) (lf 91265371340838) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 10939269160))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136350381572136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 927841584031465526) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99739700883462732043010058) (lf 74772696563720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130803) (lf 1044926379995103270) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403029131) (lf 918834384642424848) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834773) (lf 9298276023513268551766) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698602707) (lf 9003056017858387312648) (lf 14698602707) (lf 14698602707)) (node (lf 140754468896956) (lf 882806687403638840) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 99516339658901) (lf 9150503878454858579992) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524816023605) (lf 122606687289382) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839366271999406604316) (lf 76971988680716) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3457321) (lf 108857825820742) (lf 3457321) (lf 3457321))) (node (node (lf 51131384569877) (lf 100059853537320) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150198964) (lf 1004418179181199434) (lf 138551150198964) (lf 138551150198964)) (node (lf 16577781959) (lf 828760191729549348) (lf 16577781959) (lf 16577781959)) (lf 3309923))) (node (node (node (lf 1089541) (lf 123158389325888) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 8265105217603160948794) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132727140427) (lf 7305676339897124077576) (lf 51132727140427) (lf 51132727140427)) (node (lf 113643749955258445950812216) (lf 8560172049193664806954) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 112710479093899) (lf 981896874993221648) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337364) (lf 122604674056200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 76973061996556) (lf 1761367) (lf 1761367)) (node (lf 8658067577) (lf 1098979471933505592) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282175639) (lf 981870486713860124) (lf 12282175639) (lf 12282175639)) (node (lf 136351858475160) (lf 122607492530226) (lf 136351858475160) (lf 136351858475160)) (node (lf 70925010313297) (lf 6936777493816350752788) (lf 70925010313297) (lf 70925010313297)) (node (lf 3440955) (lf 1044950569250865232) (lf 3440955) (lf 3440955))) (node (node (lf 846764701413179532) (lf 981896874993221672) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 680003) (lf 115455096979538) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 103360267517988) (lf 16846250155) (lf 16846250155)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 1135026965952036954) (lf 13221666949) (lf 13221666949)) (node (lf 4093943821) (lf 981902372551442496) (lf 4093943821) (lf 4093943821)) (node (lf 51132458639373) (lf 8560117987306438590472) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153058410180968632) (lf 828760193877082162) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1695887) (lf 7526974227183351070744) (lf 1695887) (lf 1695887)) (node (lf 1499191) (lf 122605478903828) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 8560090967907697573900) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 1044938474622943292) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 9297996768450533867548) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260044443) (lf 103360469073980) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 9002893894868871446548) (lf 1990885) (lf 1990885)) (lf 3490121)) (node (node (lf 1826971) (lf 7527091336166825705524) (lf 1826971) (lf 1826971)) (node (lf 127007486173319) (lf 5460866824533992112136) (lf 127007486173319) (lf 127007486173319)) (node (lf 16443662515) (lf 6174670884) (lf 16443662515) (lf 16443662515)) (lf 102265520603152))) (node (node (node (lf 1122313) (lf 98959536488464) (lf 1122313) (lf 1122313)) (node (lf 102816619602099) (lf 9150566957436944203852) (lf 102816619602099) (lf 102816619602099)) (node (lf 999912930287337614) (lf 9002893888271801679880) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298289549712696230074) (lf 1098976173398556722) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 7896017195049270280216) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685277846) (lf 107758515421220) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1126021967331868874) (lf 7453367388276404027404) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522841) (lf 891820485607211076) (lf 3522841) (lf 3522841))) (node (node (lf 3959644171) (lf 9298122869240100470812) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860061) (lf 122608700719172) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 846767993437601828) (lf 7852630117) (lf 7852630117)) (lf 3178845)) (node (node (lf 15100813465) (lf 8265060178308352278580) (lf 15100813465) (lf 15100813465)) (node (lf 5973352517) (lf 6936642379230459625480) (lf 5973352517) (lf 5973352517)) (node (lf 16980549875) (lf 828753596270444582) (lf 16980549875) (lf 16980549875)) (lf 981891931351760920)))) (node (node (node (node (lf 1335429) (lf 963877534855512118) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 9150503894947532996662) (lf 15503646887) (lf 15503646887)) (node (lf 113813212455051) (lf 1098953083654012936) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880279) (lf 9003056034351061729318) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624270987) (lf 102258876825616) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 9298276029010826690656) (lf 64324987412501) (lf 64324987412501)) (node (lf 14698569875) (lf 666609716033650700) (lf 14698569875) (lf 14698569875)) (node (lf 1007735) (lf 891813886658396216) (lf 1007735) (lf 1007735))) (node (node (lf 99516339626117) (lf 9150548914451132366872) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953443865) (lf 882798991828877354) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 1044912086612508684) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 1044943972181147718) (lf 3457325) (lf 3457325))) (node (node (lf 86322065875085) (lf 102258876825640) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150149788) (lf 1099000918181838922) (lf 138551150149788) (lf 138551150149788)) (node (lf 1908841) (lf 1098976173398310948) (lf 1908841) (lf 1908841)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 1008918473160097859) (lf 4630585349) (lf 4630585349)) (node (lf 3959775243) (lf 9298140900131284402234) (lf 3959775243) (lf 3959775243)) (node (lf 59928551710789) (lf 765686710691774472) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905775554793) (lf 909820588586516522) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 112159649513604) (lf 981897974504865808) (lf 112159649513604) (lf 112159649513604)) (node (lf 103915996995733) (lf 122604942032908) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215052822) (lf 747674509326467084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658034753) (lf 882808886426894396) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 6862999529118679597084) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1099000916571226162) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 828743700665794580) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408193) (lf 7248478288) (lf 3408193) (lf 3408193))) (node (node (lf 778273) (lf 1008919572671741992) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 1099000918718709842) (lf 1728707) (lf 1728707)) (node (lf 8389501005) (lf 891820483057057828) (lf 8389501005) (lf 8389501005)) (lf 3375485))) (node (node (node (lf 4764803079) (lf 1135030264486920288) (lf 4764803079) (lf 4764803079)) (node (lf 1351112876378849292) (lf 1117012562409111616) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 13758972100) (lf 846751502105542664) (lf 13758972100) (lf 13758972100)) (node (lf 8255332411) (lf 846774593728774194) (lf 8255332411) (lf 8255332411))) (node (node (lf 10035389081661512728588) (lf 810731499300388888) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407757334) (lf 81370236452884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 7453313345080875483148) (lf 6510288921) (lf 6510288921)) (node (lf 3375377) (lf 103360267747388) (lf 3375377) (lf 3375377))) (node (node (lf 101715631349909) (lf 1116978477548437532) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126003273486385306) (lf 1099000917242314812) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1990887) (lf 81370035126292) (lf 1990887) (lf 1990887)) (lf 3457359)) (node (node (lf 999887088542466190) (lf 9150422829054728552500) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1035945575395639430) (lf 6789032397843495747592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846315699) (lf 6174736420) (lf 16846315699) (lf 16846315699)) (lf 113260637044752))) (node (node (node (lf 22541666230281) (lf 113254932480016) (lf 22541666230281) (lf 22541666230281)) (node (lf 133603213631667) (lf 9298276018015710412876) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223439) (lf 8560181037701221892104) (lf 6510223439) (lf 6510223439)) (node (lf 68727329235005) (lf 9003056040948131495986) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7748434236364146507923) (lf 9297969744653746339864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 6375997476) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 8560172032700990390284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490079) (lf 107758045757508) (lf 3490079) (lf 3490079))) (node (node (lf 12550643867) (lf 9150593952646429409308) (lf 12550643867) (lf 12550643867)) (node (lf 4362575901) (lf 108858027147334) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 91265639432228) (lf 7852564517) (lf 7852564517)) (lf 3342685)) (node (node (lf 417827) (lf 9150512901047276126260) (lf 417827) (lf 417827)) (node (lf 5973254153) (lf 8559955857719852957704) (lf 5973254153) (lf 5973254153)) (node (lf 139104933028021) (lf 846767994779959334) (lf 139104933028021) (lf 139104933028021)) (lf 107212853215260)))) (node (node (node (node (lf 1335431) (lf 1008908582051905594) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 9150593966940080570422) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 747672310840082440) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577650871) (lf 828755795830571050) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 113254932676624) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 882780300131205128) (lf 31339638464533) (lf 31339638464533)) (node (lf 14161584277) (lf 765688905285795852) (lf 14161584277) (lf 14161584277)) (node (lf 2105595) (lf 101160975990840) (lf 2105595) (lf 2105595))) (node (node (lf 6641530511650192507012) (lf 9298140881439586730008) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94300641405253634983526424) (lf 93464864358442) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 778319) (lf 882786895388770324) (lf 778319) (lf 778319)) (node (lf 3359031) (lf 1044943972449714246) (lf 3359031) (lf 3359031))) (node (node (lf 103914654638229) (lf 112155286831144) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806208975238779568160) (lf 14965997648) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712016103) (lf 101160975794212) (lf 16712016103) (lf 16712016103)) (lf 3277173))) (node (node (node (lf 2483200005) (lf 981902379597906006) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022219) (lf 927853678659469376) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710733) (lf 801715506368626696) (lf 59928551710733) (lf 59928551710733)) (node (lf 141303956283577) (lf 1044928579018293290) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1171471) (lf 1008923970718318608) (lf 1171471) (lf 1171471)) (node (lf 134702859493557) (lf 1004411577950584844) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108007568553951430) (lf 6936741460621285212172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050849) (lf 891816085681651772) (lf 17249050849) (lf 17249050849))) (node (node (lf 31337759285257) (lf 9150395794262824747036) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 1004418177973239864) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589668512) (lf 7231970434992514236436) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522881) (lf 134148203970640) (lf 3522881) (lf 3522881))) (node (node (lf 778263) (lf 1135024762163740712) (lf 778263) (lf 778263)) (node (lf 13758931077) (lf 14966161496) (lf 13758931077) (lf 13758931077)) (node (lf 2097384) (lf 107759387836452) (lf 2097384) (lf 2097384)) (lf 3539325))) (node (node (node (lf 11208302727) (lf 85764591550480) (lf 11208302727) (lf 11208302727)) (node (lf 1368207) (lf 1135043453861691456) (lf 1368207) (lf 1368207)) (node (lf 13758922892) (lf 846751503984590856) (lf 13758922892) (lf 13758922892)) (node (lf 16980599019) (lf 9002893911361545863218) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 918817891967893528) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 122605479329812) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 828739304498331660) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490065) (lf 1044938474623041596) (lf 3490065) (lf 3490065))) (node (node (lf 720660063086346376) (lf 8043699236229295472668) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362575931) (lf 107758515519556) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 81370035191828) (lf 1925315) (lf 1925315)) (lf 3293523)) (node (node (lf 2214797329) (lf 963869282075672628) (lf 2214797329) (lf 2214797329)) (node (lf 7047012421) (lf 630578719991365640) (lf 7047012421) (lf 7047012421)) (node (lf 68727597867061) (lf 127550328897572) (lf 68727597867061) (lf 68727597867061)) (lf 138549404860432))) (node (node (node (lf 83572078723204) (lf 819754091852234768) (lf 83572078723204) (lf 83572078723204)) (node (lf 8929061900174174208146) (lf 9298140911126400680014) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448785) (lf 74772965359624) (lf 5436448785) (lf 5436448785)) (node (lf 114852675792889672121417788) (lf 846777890384609336) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182836929063844724740) (lf 7527109335172172431384) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953558569) (lf 14965997604) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605901) (lf 909804095912099852) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260709) (lf 1098986069003206724) (lf 3260709) (lf 3260709))) (node (node (lf 12550627467) (lf 837768490630152232) (lf 12550627467) (lf 12550627467)) (node (lf 8389107765) (lf 122608834773062) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 828755793682972708) (lf 16443547845) (lf 16443547845)) (lf 3440993)) (node (node (lf 3557105701) (lf 8265123228703135580212) (lf 3557105701) (lf 3557105701)) (node (lf 7047094281) (lf 765686706262540296) (lf 7047094281) (lf 7047094281)) (node (lf 16980549861) (lf 846767996659007526) (lf 16980549861) (lf 16980549861)) (lf 1008913529384468508)))) (node (node (node (node (lf 1597579) (lf 119859854393408) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 1135009369000771642) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 9002758780282980319240) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528306077753) (lf 846770194340085802) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946296333) (lf 136347495432208) (lf 1946296333) (lf 1946296333)) (node (lf 64325524299813) (lf 74773166686216) (lf 64325524299813) (lf 64325524299813)) (node (lf 14094467220) (lf 891789696731217932) (lf 14094467220) (lf 14094467220)) (node (lf 2056415) (lf 945857082723811384) (lf 2056415) (lf 2056415))) (node (node (lf 3691175955) (lf 819740897712603164) (lf 3691175955) (lf 3691175955)) (node (lf 136901614280857) (lf 1004410480989077554) (lf 136901614280857) (lf 136901614280857)) (node (lf 1827023) (lf 1098959680723779604) (lf 1827023) (lf 1827023)) (node (lf 3178809) (lf 1098989367538090058) (lf 3178809) (lf 3178809))) (node (node (lf 720662262378037388) (lf 136347495432232) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705568800) (lf 7248535632) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742795) (lf 1098979471933243428) (lf 7315742795) (lf 7315742795)) (lf 3408249))) (node (node (node (lf 10000343173) (lf 1135024762163740739) (lf 10000343173) (lf 10000343173)) (node (lf 7315218469) (lf 1117004865827602496) (lf 7315218469) (lf 7315218469)) (node (lf 59929625501773) (lf 7231952413996934955016) (lf 59929625501773) (lf 59929625501773)) (node (lf 9445854497302812360888) (lf 93465736839210) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1171595) (lf 1135026961187029008) (lf 1171595) (lf 1171595)) (node (lf 1098981675520925874) (lf 1004418175020449804) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798001593970114710) (lf 765688908372852748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 891816087560699964) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107210772) (lf 9150404801462079504412) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393243) (lf 882808887433527356) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 9002857866071852417044) (lf 942187) (lf 942187)) (node (lf 3293509) (lf 7248511064) (lf 3293509) (lf 3293509))) (node (node (lf 1319055) (lf 1117015860944044072) (lf 1319055) (lf 1319055)) (node (lf 5839118407) (lf 7248535644) (lf 5839118407) (lf 5839118407)) (node (lf 7718199347) (lf 1044943972181000228) (lf 7718199347) (lf 7718199347)) (lf 3441023))) (node (node (node (lf 11208417415) (lf 918820090991050768) (lf 11208417415) (lf 11208417415)) (node (lf 32439284424723) (lf 8265105227498765598796) (lf 32439284424723) (lf 32439284424723)) (node (lf 113813078204559) (lf 882780299661443080) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315707) (lf 97862441107506) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 1116976278524985368) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 122606955348004) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 846753701934104588) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326229) (lf 891820483728162884) (lf 3326229) (lf 3326229))) (node (node (lf 828750302635262088) (lf 9298086840443081441308) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33539064504349) (lf 122608700555332) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 1044916484659019796) (lf 7315726437) (lf 7315726437)) (lf 3473751)) (node (node (lf 6509830161) (lf 1135006070465888308) (lf 6509830161) (lf 6509830161)) (node (lf 5436399625) (lf 8559919828922833928200) (lf 5436399625) (lf 5436399625)) (node (lf 13724936101522781798452) (lf 765703201487142950) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 89620398735384))) (node (node (node (lf 10201669766) (lf 1008905279020367888) (lf 10201669766) (lf 10201669766)) (node (lf 31339638579237) (lf 9150566962934502342742) (lf 31339638579237) (lf 31339638579237)) (node (lf 12470512453668972421186) (lf 1044909887320686600) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153060609606975676) (lf 8560136028093227171896) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 99516339626131) (lf 7600977376260437671960) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136297) (lf 1004406082137194534) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555702301) (lf 76971988615180) (lf 53332555702301) (lf 53332555702301)) (node (lf 3211559) (lf 107759388033092) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 981883680853491752) (lf 1286173) (lf 1286173)) (node (lf 139100906021045) (lf 1098987168514957382) (lf 139100906021045) (lf 139100906021045)) (node (lf 6912794663) (lf 93463857414180) (lf 6912794663) (lf 6912794663)) (lf 3539297)) (node (node (lf 1368103) (lf 9298276004821570879540) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 891787497707962376) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 91265639776294) (lf 2023543) (lf 2023543)) (lf 113260637044776))))) (node (node (node (node (node (lf 1106053) (lf 837768497676632116) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1008906378532094006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233316286277107722) (lf 74772964999176) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712130791) (lf 1098969576328855590) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476770955) (lf 927841584031383568) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299827) (lf 9150593986731289870426) (lf 64325524299827) (lf 64325524299827)) (node (lf 16309215443) (lf 1098953083654602760) (lf 16309215443) (lf 16309215443)) (node (lf 1056887) (lf 882806687940509752) (lf 1056887) (lf 1056887))) (node (node (lf 10537345173) (lf 9298077831044803428376) (lf 10537345173) (lf 10537345173)) (node (lf 31339638497305) (lf 122606687453222) (lf 31339638497305) (lf 31339638497305)) (node (lf 12839492374438441861148) (lf 1044912086343942156) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3506473) (lf 1044943972181082182) (lf 3506473) (lf 3506473))) (node (node (lf 51131384569869) (lf 918834384642424872) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135011022429913244) (lf 111057050468426) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781927) (lf 846774590507466788) (lf 16577781927) (lf 16577781927)) (lf 3342691))) (node (node (node (lf 872488965) (lf 138551552344128) (lf 872488965) (lf 872488965)) (node (lf 10920940896786378440712) (lf 9150548933142830039098) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59928820162635) (lf 765686708812726280) (lf 59928820162635) (lf 59928820162635)) (node (lf 113643491687329514818043960) (lf 882798992701292586) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 112710479093893) (lf 1008918473160097808) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916265447603) (lf 1044909887320743944) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587207) (lf 6789149493632830849036) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658067553) (lf 1044936275599786040) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429659287) (lf 1008892084880736284) (lf 14429659287) (lf 14429659287)) (node (lf 136351858458776) (lf 1004418177570586674) (lf 136351858458776) (lf 136351858458776)) (node (lf 53332555735073) (lf 801722102901522452) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506491) (lf 1098993765584617552) (lf 3506491) (lf 3506491))) (node (node (lf 270363) (lf 1008918473160097832) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 122609640079442) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 1044938474622779428) (lf 15772246187) (lf 15772246187)) (lf 3539321))) (node (node (node (lf 882786900221427845) (lf 1117015865977405536) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7315365925) (lf 1008923970718318656) (lf 7315365925) (lf 7315365925)) (node (lf 59928551661581) (lf 828737105475076104) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056315) (lf 9002839868166017318962) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 8043483061248158040088) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 1004400583371014164) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401625) (lf 9002812825677532119052) (lf 5973401625) (lf 5973401625)) (node (lf 3318163) (lf 103361341423676) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462613) (lf 918820090991345692) (lf 101715094462613) (lf 101715094462613)) (node (lf 846779546229620890) (lf 122608163684412) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876163) (lf 891794095985967124) (lf 1876163) (lf 1876163)) (lf 3162443)) (node (node (lf 1237135) (lf 7896026217641687826484) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 630578717038575624) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577880275) (lf 127550328799268) (lf 16577880275) (lf 16577880275)) (lf 10939269136))) (node (node (node (lf 1140924423) (lf 100059182333968) (lf 1140924423) (lf 1140924423)) (node (lf 100617462112403) (lf 9298140910026889052236) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465229) (lf 891787498379329544) (lf 5436465229) (lf 5436465229)) (node (lf 2072701) (lf 1044932977064869938) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 8043591147639215128600) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685179542) (lf 122608700391460) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 999919527894007962) (lf 882782498147827724) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 909834883042984004) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 8265123215508996046876) (lf 6107389979) (lf 6107389979)) (node (lf 4362575925) (lf 1098986069003329604) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 882796790993436708) (lf 7315693637) (lf 7315693637)) (lf 3244381)) (node (node (lf 123156108116120) (lf 9150503893848021368884) (lf 123156108116120) (lf 123156108116120)) (node (lf 7047094341) (lf 7231790284410349322248) (lf 7047094341) (lf 7047094341)) (node (lf 139104664576181) (lf 828753596807315494) (lf 139104664576181) (lf 139104664576181)) (lf 1008913529116033048)))) (node (node (node (node (lf 1597573) (lf 1008906383028650038) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 8265069186607118663734) (lf 15503515783) (lf 15503515783)) (node (lf 129207314784459) (lf 6789149491433807593480) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880247) (lf 801734197529428010) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476885643) (lf 1008908577555300368) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 122604673597448) (lf 33538930286629) (lf 33538930286629)) (node (lf 133605361377491) (lf 666609716570521612) (lf 133605361377491) (lf 133605361377491)) (node (lf 974959) (lf 891813887195267128) (lf 974959) (lf 974959))) (node (node (lf 10537312389) (lf 9298122867041077215256) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 1004410480452206634) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 801722100888141844) (lf 794719) (lf 794719)) (node (lf 3162419) (lf 108858899628102) (lf 3162419) (lf 3162419))) (node (node (lf 103914386186389) (lf 1008908577555300392) (lf 103914386186389) (lf 103914386186389)) (node (lf 532543) (lf 115455096930384) (lf 532543) (lf 532543)) (node (lf 8121032807) (lf 846777889042399268) (lf 8121032807) (lf 8121032807)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 1008918479804039244) (lf 1409392645) (lf 1409392645)) (node (lf 7181131819) (lf 9150593969139103825978) (lf 7181131819) (lf 7181131819)) (node (lf 42336231399437) (lf 9002776794681489833992) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905775554745) (lf 945849385739747370) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 112160656171146) (lf 1008919572671741968) (lf 112160656171146) (lf 112160656171146)) (node (lf 134702859460787) (lf 1004396184787566604) (lf 134702859460787) (lf 134702859460787)) (node (lf 103367511432038389123694614) (lf 8560036924712169029644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8657838145) (lf 882808886963765308) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429642887) (lf 810733699129049116) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 1004411580903374904) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471083827036192) (lf 828743701202665492) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3440961) (lf 134148203937872) (lf 3440961) (lf 3440961))) (node (node (lf 221207) (lf 1117005965339246632) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 14966030424) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590604) (lf 107757508788260) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 83565568262160) (lf 4765048839) (lf 4765048839)) (node (lf 1351139265865875468) (lf 1135026961187029056) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 112713499443340) (lf 846751502642413576) (lf 112713499443340) (lf 112713499443340)) (node (lf 8255266875) (lf 9002857882564526833714) (lf 8255266875) (lf 8255266875))) (node (node (lf 10035389081661512728584) (lf 819738698689347608) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107957927) (lf 122605479264276) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769369) (lf 828739302619283468) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408145) (lf 1044938474623008828) (lf 3408145) (lf 3408145))) (node (node (lf 101715094446217) (lf 1134992876326354972) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126002723126591642) (lf 891820484734795844) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892547) (lf 1044916484390387732) (lf 1892547) (lf 1892547)) (lf 3162451)) (node (node (lf 2214830097) (lf 9297996781644673400884) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 6936606350433440595976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16309182643) (lf 127550328864804) (lf 16309182643) (lf 16309182643)) (lf 117658683621392))) (node (node (node (lf 1677860873) (lf 123151745089552) (lf 1677860873) (lf 1677860873)) (node (lf 6863008549520194945170) (lf 8265105228598277226574) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465169) (lf 891787500258377736) (lf 5436465169) (lf 5436465169)) (node (lf 68726792364093) (lf 1098976173398786098) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220629) (lf 819738699360550936) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 14965932068) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817037) (lf 882782500026875916) (lf 53332555817037) (lf 53332555817037)) (node (lf 3178789) (lf 107758314192964) (lf 3178789) (lf 3178789))) (node (node (lf 14698127515) (lf 9298167905236374257692) (lf 14698127515) (lf 14698127515)) (node (lf 8389140541) (lf 122608834707526) (lf 8389140541) (lf 8389140541)) (node (lf 6778560549) (lf 1044926379994693668) (lf 6778560549) (lf 6778560549)) (lf 3318163)) (node (node (lf 1368227) (lf 9298086853637220974644) (lf 1368227) (lf 1368227)) (node (lf 7046995977) (lf 666607518889443336) (lf 7046995977) (lf 7046995977)) (node (lf 16712114405) (lf 846767995316830246) (lf 16712114405) (lf 16712114405)) (lf 918823944650850332)))) (node (node (node (node (lf 1597575) (lf 1008913531397734458) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 918836583665762362) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 747672311108517896) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150697582724241866934) (lf 828755797172748330) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140957195) (lf 117653516058640) (lf 1140957195) (lf 1140957195)) (node (lf 64325255864357) (lf 891787499385962504) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443400341) (lf 828739301008506892) (lf 16443400341) (lf 16443400341)) (node (lf 2105591) (lf 1044936275599687736) (lf 2105591) (lf 2105591))) (node (node (lf 1237015) (lf 9150593950447406153752) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 1004418177033715754) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843423) (lf 81369229459476) (lf 1843423) (lf 1843423)) (node (lf 3408183) (lf 111056580640842) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638221) (lf 113254932676648) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705601592) (lf 6376095824) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016101) (lf 101161244229668) (lf 16712016101) (lf 16712016101)) (lf 3309941))) (node (node (node (lf 4630683653) (lf 1008923975214694486) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578863022218) (lf 963882476215304256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132727140421) (lf 8560090965708674318344) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905641238713) (lf 93465736773674) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1140973579) (lf 1117010363385823248) (lf 1140973579) (lf 1140973579)) (node (lf 134702591025301) (lf 1004413776973873164) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 7231889365801174908940) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105593) (lf 891816086218522684) (lf 2105593) (lf 2105593))) (node (node (lf 48929945329673) (lf 9297969746852769595420) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393267) (lf 101161445818424) (lf 138001394393267) (lf 138001394393267)) (node (lf 140752589668512) (lf 846758099175309332) (lf 140752589668512) (lf 140752589668512)) (node (lf 3547567) (lf 127550597431376) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614215221262) (lf 1008926169741606952) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369543813) (lf 134148203995224) (lf 15369543813) (lf 15369543813)) (node (lf 1990771) (lf 1098986069003108388) (lf 1990771) (lf 1990771)) (lf 3359103))) (node (node (node (lf 13355786375) (lf 810733698323546128) (lf 13355786375) (lf 13355786375)) (node (lf 11409866894) (lf 8043708269816829296716) (lf 11409866894) (lf 11409866894)) (node (lf 61028197556295) (lf 9002857859474782650376) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980599003) (lf 891810588123512882) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 963853888912687128) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 122605479493652) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 7231970430594467725324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 103361341521980) (lf 3178773) (lf 3178773))) (node (node (lf 828750302635278484) (lf 8265060165114212745244) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738222026781) (lf 122608700489796) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 1044916484390453268) (lf 1990851) (lf 1990851)) (lf 3342675)) (node (node (lf 4362346521) (lf 981883680853590068) (lf 4362346521) (lf 4362346521)) (node (lf 4765294601) (lf 7748263089678137262088) (lf 4765294601) (lf 4765294601)) (node (lf 13724936103172250681444) (lf 127550597431332) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107212584583192))) (node (node (node (lf 83572078723204) (lf 98960341893136) (lf 83572078723204) (lf 83572078723204)) (node (lf 8929061901273685835922) (lf 9150593980134220103758) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395921) (lf 1044909887320621064) (lf 53331750395921) (lf 53331750395921)) (node (lf 139105067245757) (lf 7748479288848530505784) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182836931262867980292) (lf 918817891968090136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558553) (lf 14966161444) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398229021) (lf 909804096717406220) (lf 51133398229021) (lf 51133398229021)) (node (lf 3309861) (lf 1044942872669519940) (lf 3309861) (lf 3309861))) (node (node (lf 14698111115) (lf 98960341893160) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 122608834805830) (lf 68723570810909) (lf 68723570810909)) (node (lf 134155989721284) (lf 846770192460890148) (lf 134155989721284) (lf 134155989721284)) (lf 3473761)) (node (node (lf 2751766533) (lf 9150566944242804670516) (lf 2751766533) (lf 2751766533)) (node (lf 7047159817) (lf 828737101985251336) (lf 7047159817) (lf 7047159817)) (node (lf 16980549813) (lf 882796791798988838) (lf 16980549813) (lf 16980549813)) (lf 1135014318951071772)))) (node (node (node (node (lf 1335443) (lf 123151745286179) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 8265060181606887161914) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058123378647646346) (lf 6789167505832317108232) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528305946681) (lf 846770195682263082) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 42333143965709) (lf 138546787123216) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299797) (lf 122604673957896) (lf 64325524299797) (lf 64325524299797)) (node (lf 16376283284) (lf 76971182948364) (lf 16376283284) (lf 16376283284)) (node (lf 2023647) (lf 101161244491832) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 837755296490520604) (lf 5838921751) (lf 5838921751)) (node (lf 101717040857240) (lf 1004411580500721714) (lf 101717040857240) (lf 101717040857240)) (node (lf 1843297) (lf 747678907372978196) (lf 1843297) (lf 1843297)) (node (lf 3277113) (lf 1044946171204436042) (lf 3277113) (lf 3277113))) (node (node (lf 846764701413228692) (lf 138546787123240) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 565315) (lf 14966161488) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 882808885621522468) (lf 7315742763) (lf 7315742763)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 1135024766928781398) (lf 13221568645) (lf 13221568645)) (node (lf 4093992973) (lf 1135019264605519936) (lf 4093992973) (lf 4093992973)) (node (lf 51132727140365) (lf 828737103596027912) (lf 51132727140365) (lf 51132727140365)) (node (lf 1153058410315284664) (lf 1044928579286925354) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892706443) (lf 1117015860944044048) (lf 13892706443) (lf 13892706443)) (node (lf 1098979476296319124) (lf 76972190007308) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288983) (lf 8560054939110678544396) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 9002902924058358759484) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252196339615170568) (lf 837755296893321244) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 1004413780195098684) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 882786896194338836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342661) (lf 127550597431384) (lf 3342661) (lf 3342661))) (node (node (lf 1826977) (lf 1135030259721961512) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 134155384815708) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577896691) (lf 108858899480612) (lf 16577896691) (lf 16577896691)) (lf 89620398407696))) (node (node (node (lf 13355901063) (lf 981870486713761808) (lf 13355901063) (lf 13355901063)) (node (lf 63225878470707) (lf 9150548943038434689100) (lf 63225878470707) (lf 63225878470707)) (node (lf 122059683872966) (lf 882780299929878536) (lf 122059683872966) (lf 122059683872966)) (node (lf 16846250203) (lf 97862709542962) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 1134990677302902808) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 122607492284452) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410684874907) (lf 8560136003903971360780) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375385) (lf 891820484265033796) (lf 3375385) (lf 3375385))) (node (node (lf 1269787) (lf 8043744272225569259548) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 107758515617860) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 9003056024455457079316) (lf 7852597349) (lf 7852597349)) (lf 3539287)) (node (node (lf 6510092321) (lf 7600977391653600460852) (lf 6510092321) (lf 6510092321)) (node (lf 7047159879) (lf 630578721870413832) (lf 7047159879) (lf 7047159879)) (node (lf 13724936103172250566708) (lf 801731998506172454) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 918823944382414872))) (node (node (node (lf 10201669764) (lf 1116991671687872528) (lf 10201669764) (lf 10201669764)) (node (lf 31339638579221) (lf 9298140915524447191126) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470404365078690807826) (lf 74774039166984) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153060609606975676) (lf 846777892263657528) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537312403) (lf 7896125281440327368728) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136281) (lf 1004410480183771174) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 1044912086343876620) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326247) (lf 9003056050843736145988) (lf 3326247) (lf 3326247))) (node (node (lf 51129505521685) (lf 1008905279020367912) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100906021021) (lf 1099000917913403462) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577798375) (lf 93464394285092) (lf 16577798375) (lf 16577798375)) (lf 3162467)) (node (node (lf 30239321546759) (lf 837769590544482358) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033081294923) (lf 909801896485879816) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147479) (lf 1044926379995037734) (lf 8121147479) (lf 8121147479)) (lf 123156241842216))))))
set_option maxRecDepth 524288 in
private def p24822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13a628c84e889cf146427344eb8a3213aa723c3ab1c8d14ce28b85328a63145c29843cf87520f3a7f6c31b1fd933de0f88cf69ef7146c7bd41a583e606927b4c1ef1ed13ff62b885fa9ff71dd4370c7a10dc13fe608381549fef058c4fb4ff58a9a17ea381c7a10e053f760938fdd02a91c663d087189fe7176c39e87969fe31b6c3cb4f6b82ee3daa1e7c0610b120f3a7f7c0c1017a008a7f6c60b1fd7049417246eb8e6e1baa295c1df0a5514be287852e9fd3160c2cc4fe7824a0b827f2c7750f3f1e843cf4fe39fc63f9446982f9119d3f9618882ff13093f8e18982fd061e23ba7f0c03d00e9262e34b869b0cf523ce4c588f29fbf0eb41d384a09fbb146c7a98fd30c2212ea7edc1e502ad14ae28786af0a563e2c7a74fd98756169c2ac4fd7808201fa0a9c1b90382054a29ac1e50a69262e7eb830d05ee262a7ebc99d05f62822479c8f311ba0bd447d4fd5802601d20bac277004608c40ba834c9fa701541084fd18b0e1a82130c1ed04c13f3e0f081529f9b19641a54fcb8d661a8267cc2e7024a04b403d4cf78b4e024c11b4ce599ca3bdc1f18ede99cb0fbc1eb8f0c885b339467b8ceb085a342a67bcce519ee10ac6774cf78862339667c8cf708863392690cc1f1a4204dc70a4fc98d361a543214433824e12e2217c433085e3bf27e3c03307613f160dc81c102a90ec62b383b08e7b1dbc39e4fc3837207040ad46db8ede1b6a7e0c5b30d413efe18985da8dbb1ca436e4f538b123d4a7dec69b041a0ba40e38256841f083c12b439b8d4e0e3c0ef836f07353eee35483989f7316ec06a80f504c23c0638786d69bc702cc35886a09b6f18c431c86a09b2304dc07a470f8f521c3a6b3cd91043e08646b34d919bc608546c8415d82ba15b42b48f0082bb36d42b28db682b305640dd815c9f6f03ac24842cb87260b2a7c4c38f1f113ed61d4805b018a0f3a7d9ceed088e33ea7d7c08908351b9e3d886e69f5b049c0ad40b38caa194c2ac40af815e00240594f5383de3d4a7d4c2151b913e860d880cc9f37195c34044618a3a03142304f978112107a7cacf951de611146804f95888611246734eef99fa3ccc2238eee9f23143c0ef8f890a5a3e2e39987798ef61de27c4c1df07393e1e02080db00453e1633086a09d3f146433186a09d3b01141dc4e458bd619fa0d2c5cf01d609ca0d1c1a303720692363c30d05f6280a35fc56303f501266ca8ea30092091c73c86bf1f2233442a48547167208f47c28fad1f4238546f38339042a094c620803b1f323e6c0e68f5700e901260248ea10ae63a1c7518f9500923a8437b86c70e7a15cc743839f1b2a00e47c546bf80923a842b98e871b2a00e40f485711d4a3a8c2ad85490a8607ec11e8f850d7d191632c86a08c83191434b86408df71acc33d40499d2a01241fa8c408dbf195c33d46c38eb21ee436f40499d4636547c28f891d4a156c2a48547009236547d48f871d0e00fc75180231f2e34bc01a8e451f5e379c37d86f50d861e547d88e9e9c8b16e42dd8e9d01d639127d8c6690bb93ebe6ca8ea31f5b09442bc4f979b2a3e1c743803f1f2e3a8a7d0c5490a8608f47d04f97849233441238f971cf13eae1248cd09f5315242a382a1051634bc722803d01be008a7d3c03b01593e961cf83b09f4707840ab4fa1846e38527cbc199015101260248d95006233447d08f971cf13e866ca8f9f848e3a8a7cec0a9031a064c0e64f9b80a601440038f9906720732024c04900aa1bec6f347898f321e227cbc05300a2001c59c8f969f33065c0544f978152065c0c881cc8df707ac7c48ea50ab615242a18d951d46085c0fd823d0d7f091c1458f971c2901260248d948af308f470a404980ae3a3c2bc80551bce1bbc35f86fb009207ac10b82049f1315d47c44f97846e39e41998e449f2b10e474a4f938d861e542ee4f91849236527c7c61502620b927c6c3e71d413e2e2ad83b09f133a1c7c3c3e71d293e1611e82491c2a021c6684f83829605140e64f818ad600dc1d84f7f8b9a198c13a4f7d81ae03da7bdc615026212e27bcc3a50b72035c2414f7781ee1b6637a878d0db13dd631686330d413dce02183b89ee3046c2ff81411edf18a47b6c6e30ef61e927b5c65709d101fe04380a880fb01fc003807c8a6f145c29b4f6787563d9a7b4c58305aa01741084f678b4e024c20e46858cc20d2206dc0dd01b60732232c51d08c91a0e34186950d093d360f982b11e991bfe28e84608d971b2c37f47478f521d1a7b2c12703993d8e38e83148ea71b0c3a947ab8e921e643a846fd8f561bf27b0c02b004e327a7afc7a90df53d763bb86d38f1e1b4a7adc12b025e008a7acc12d0252008a7abc1230242008a7aac65702de13a27a9c06104213d4628c840908c13d3e1c7839a85e70aa406f827285db0bcc18282ed0602262a179c2f314120bbc4ce42f385e60c244c24f4d81be17141394f4b837607040d04f49920a29a42618a5e9e8f0784092815a9c8f05ac0b7841e9b0b0f541f783eb18d122be1f88eb084f709ec4578e471b5609f4727427b9b0a0a4c13d828f1b193d1634a816d0695391e14082971b0d22be4578d859c8e0a1c14e8d849c8f36741418e46915f363c720828b1d01119e239847508ce22ba5e2cf45178a009c0158c88978b3d145f1803117893d16014802f006a2f1a7a1c1df0731) (q (ReplayFast.packedGroup 6 0x3e8605d80cc93ef21fc0e790330e661ba436a8371019a3e8405d850109f227b44f3901d13ed41ce0b4816b0045046608c814085b7073416d8256a0c3260427d84ef20c227f2838c6970d361a02837c6a906de4172836c355139a1964340506b8d66260434041a18d5e0682834c60d0d4127ce32e834b0b93172435041a186de0e6c80981a111d71ccc3bc852e834326047a581a109e206e40f089f711d6130c4f98fb1890a13a434d84b8834326042788fb10341419e35a8536a0670dc4819506589fe1a9c2965063930213cc830c6810cae27da82fc64b065d3d9628d8f648f1b1e34396505d83b6028481f47438e861dda82dc10301f2008a82ccf510812030c05f84e720af123401150558d6a3ffa829c10702b1409632b816f204941460ef90129ff7077403784cd0a5e3fec0a0504f814e043c0ce46f98df21cfa826c06f099a0344825cf5d0a5d41261cc86e30281411e7ac82e6a08b198c2765043897e0ef4820c603023e12b281fcf4f20060332806c6eb0f69260680686b3130132ee1248cba8ca3059c328832e997b32f41248e3ca01b40c44fc835113fa1a9c4ed81df201a0e3480c90130e6613c43bc89f70a5e05bc1c2866309d2121425f89f2a01b40c480689f8a07b10244fb503b837a071c0aa5039824a0b9a81bc6a709f616b47dccfb90a593e867d0818aa06b046c0a050338d523d3a818c6bb0a6140be0b784eaa05b01c4067502b8b120f32814c16d070913660b184f90c921362813c22318f1078e0f18532a04b1024275502383c2041c0ce50218362407e11d832ea03b10242304ff788123e660bc866309d526064c083511f32276c7fb89e71ffe27e435781df1e9e1ccc36a887f08f201c406880cf012a02d405d89ed08c616d480dcfdd08a9400e36a87329fef400c7cc89db06a23ffc4fc81df0d5e3d3c399877908e614bc80984bf09de27cc4fb8f558a3612147aa470d9e9e093c38687309f33260449a853113f2074c7fb84fd09e6279c4fb887f08f201c480d80cf016a02ec7cc501b83a60d44369873113b640663578f4ea02f17d433d4ff7926a14c44fc81d306a2405c49a853113f221fc80c89e703a60d4423889ed13b61abc7a787330dd20274062818b1ea23fda80cc1d306a211dc80bc9db20271abc8098f4ea02b05640928320a0273e2c29650118ae21662802c6af2009403e04480b0a00f195c275500393020d444fe838d201e400c4fc86a709e227dc0b7900711d60784083819d012a21fc03881dd08f2034436987311e9e276a803c6a706a20764266887f08f2401c29746e38dc61cca807c9fd13b61aa480189f903be0e6c39987790a5a403623c887ea0170ef41fc50099f3a01e2803c77d0e6a276c802c30d0e6d400e7ff838ca0030fc41f982289fc7160c7e94fdd8ae616042cc4fc78ea61cea7ddc1c702b53ee633a878d0ee53ec60b789f69f3b014402981cc8d8b1b143644f999ea227b27cac01100e93e460f08ff89ee302940114f438176033a777c1310c2a3dec24382e901d609d2722c22b065d364607585cf04e905d60f9817491e701047ce47bd83de3f723ddc1ed1f711ee62648f708f6f07bc7f747b1805236423d7c5651f611ea61c78f908f433e54777442f886a10ba3ccc4471f8d1e5632a8fca8f1f3f8c479477b871e3eea1d8c39f07611afe0f486be8edf00ec7cc47618d6239121cec38f073914b6287852c859b0e4c166420783d6081a102c1eb0409080e0f58202841307ac10442c987260b220fdc1e903f5098e0f682628e6f0e3c7a14399871e0e621cbc38f072d0e561c7839489030e94240447d874a11f223fc3a508fd136628884d88e6b1cdc39a47098e6e1c22372c7370dc906de3bd81b68dd31dec37447458ef61d8236ac77b0da91ca63bd87448dc71dec37140058e52001237cc7290df11b163b786c48ed71dbc3b547558ede1d523a6c78f0e991d0e3c787428e1b1e3c38647058f1e1c12389c7a10e251d6e3d0875a8f1b1ec43d747238f621c8a385c7b10e151e0e3dc87828eb31ee43ac474b8f721d2a390c7b90e411c563dc87148f0f1e343ca47698f1a1da238fc78d0e3d1d9e3cc87668e931e643a4477f8f521dfa35ec7a90d791d3e3d4874e8d271eec34947858f7a1a4a3c1c7b70d2514fe3c1853e8f031e0429f477f8efe14fa376c7870a7d1b263c2853e836f1bb40db40058d920012362c6c500091b0636080048d7b1af4002433187220cc2196c39106590cbe1c8832e89b7144426d44d78a22135a255c513095512be28984ae8953144c25444ad8a2612b222dc51508b510161d18404880f0e8c20344038746100a241c3a5090514a628785289ed714647b545358a2e14d27e9c1ef1fa510ce28d84329fb307c47ec4f898d5e3e22107c0c1041d3ebe1d58fae9f6f173c7db4f9787563e5a7c0c39f1f013ffe0f185369eff07cc7bf4e9d874e3a727b9c3a71ee50ee61d383b889cb146427244218756108220dc3ab083510661d5841885e707cc179445f8a3a117a231c51d08c508460f78210846f07c411b426f83e609ba139c1f304e512461d68490879b0ea41e644bd8a3612f225dc51b097512e628d84b884ef07cc13b427183e609c213ac1f304e90f2e1d483ca878f0ea41e343c987520f2220ec3ab0839107e1d5841e896b146c25a44b78a3612da276c51909d9) (ReplayFast.packedGroup 6 0x6408a4b19849208ec58c516581be04528b1c14f00e94586159838ca2bf2b6c1e78ae8a2bb145c28d8519150e456e25f8a7ca2b311b45ca51578996131453d4a9b953640ac5b5504b88e202ec0ee904b019d455628d851d160a0f3c5ba5153807a053c8a7c05500f5446e28d851922352dde06f8274954b2a948158b7695af453c56b515189aa43ca8a7c249158944b62e280df056209d27eac00b1fa91e163cf87849efb16e48968f7c9fcb3f9431447b986261ee28a6c59d08621354201502b8a3614748154f939f261cea8a5c9e5126213cc4f151498a36146428e841b083200642a98490a1f743ec39f51478a3214748a2c0930b4e10828a1c5c504e9450600880a8a27f1e34338513d86660e12473c5170a32239a89dc51b0a323eda89cc51b0a3214741e383c90a96004421051378d3a1a6433d513586660e0a899c4f3120144c62fb867ea25f03d4896cff10bb944ae1c09128918f231c895891109fe2452895c4f309f22462894c111033d298628d851914b613c453051278d3a1a64892c5f70cf5448e34c85b4a243077c357864909e20dac860911f8f1a19ca88ec4c5099626c284fc6190a2e146c267909ea23703842485119859e0c7a88bc2891561445628d851901a6035c06a8abd1562173c2484fb7875a3eda889c2a103f540ae02b83c89197198c0bc834c9193018481548c7918e232c46451118d6e190a322c6b30c893c0606a85bb051a03d47808262a21f0ca411b510d8db61d5407a84c90901442e391832ca21308ec61651078b020f2a882c553046d440e1998cf68e231d5438851018d6e16d287fc5a7083d43f619982748dfb0b3c10846cb8d961bb2360c6fd0d8143ee36e80f4a133185484c4bd1806200ac5e850f99f8e3e92378c6fd0de143de8778624845f15b42dd81fb04c21c3c377422d845e08b487ac1eb03fe080436250f381b216f424150f1858e0c52877c7350f4d28b65168a3109e62512876c6ad073943ae26a84828a7714ec13040b182fa02c2874c5db1fe203da873c00b003202b2872c0110159435e01d90d6a1c7002c00c80b0a1c31c643684f6d9eda04f2862d0c512e5437e2a985faa1bb43243d740e99e92297407488fea1b7001c1dc4f49894a3d2426084c9120543662b6828b03f51afe06a82890d7d435e03b80110155435602b83cc9f7f05f47df50d381d6173c13b50d1807e0ee27dfc66707110bee2dd80d505f60984388870f0db61e447df80f485f70bec17e90cf81ea43367f885da925b171413846d9925e24b41ac89368d7f03d436c86bea19700d407a86d903f5239e47488e709e223b2864c7870de9431e2dd85daa18b431417a82fb11c1431646682f712ed430e18e810b02ad429e26490a6a1830dac3bd50bf8722192c3c1503f83b640fa2e4c5cd0b9119d63258674a17b15d47b9475d824e05523a6c1b1019d1a2605d875d0eb21d343b8845b0d1242aa85dc1790cc613a285cc6b10bd618fa85bc6b90c7d3ffe35c8ffea007400c1ce50b582c2192c19650b38c260ba2858c6a709e214b278cc4ef07fe11a478c50af8d7214da856c6af21553e860ee84711f4142ae0ee84790a5d42a6301811f0599429e08d85ff095542962788a64a147039401150a19eb2008c13382e49f0f021c0f88f869a63311c09b8d309217427c48b84c51215427e26384d1150142760c28187191d426e26584bf14fa13c4542490d899a243284cc1310979232e27888ca9f7319247dc490d899612fc48650978bfe1892790c16903353b9e216842f1dce111c79040e9899e3d22072c0e901ca07324b5c4fb09fa13bc4b55095890a12d2849d09309f613fc4625093920e13f4465509182da0dec0cd508f83ae0dac3548303073142360b681cca117192c5455089814e0ed422a411980de04627fcc1e102423fe2843c0c508c5418608f9060a0eb09e483a827aa033077c80c5085916222fc2378a76916311e423688b09f9b05b47e65083a0ca3d7406640fb81f604240115081807602a283fc485097141f60258206a0f701bc0a050798b4a08da4fcc9f9031141de0b480ff033941d606f826ea0db04c425d506b824e12ea7dcc6a71f7140ce8199063890a1a6c2744f71875a0eac273412382da067a090c1c102460484811904f1ee1418630182caa067121427384b908223d6a809c013022937c620486951b4b13ac4fec1c30dfd27e6374872693db010405449e79f3a01d24edcc511be208546d249cd86da40ca43fc6b50a61068643f81a1206227e24c0c4090a6614c40dc869509d5068623c81a0926b04940ab41a193b606844c086b3126a41b4763493583421acc4e689e713b621fc49a905513f207748309063202527364ed81a113da0d544e6865920d527b649a81a120aa27e44ed86af13fa025443f81dd1302406481f873301761de436a89ed0a5e0344230844b07da3ab270dc23d1c35418e1238dc493fb06844c089db13fa33641aa89cd0cb240f6359868093fb21fc05089e7130224d40d19075034324d443f89fd13b6076c354836f0342025481f80bb13da1184831901309f613c481e89e6834327f44ed887f03b624d40d0906383c627e24fbcc771802085c609493590fe24d40e789f713fa1acc4ed836d20c614c44fc5063a0c6404a4fbc87f126a02744fb89daa0eb1a0c24c8454a0673d3c0c586e90e65))) (q (ReplayFast.packedGroup 6 0x65c0f34fcf820a3f3a7f2c1dd0d5611e47f25261a4c20dac1b88856a4c3218c1b488809ff706e429b40c98d5601bc23c8ffb03660322459c46d116546968d2889a9b7730141ee8dbaa4bf038424d4d199b2244b424e4c8f9a3200c4647525d8d4a294a3a1c74307f10e663568398a4b7252c50c836514a549662798a38a4af39941418dca9c933684724828b1d91479e35691e69e07122425c4c699e06495c1fa83db18d1495e63e83dd1e193c0e6398f0307c63caa92acfb7093d494e1bb8a54a4a346ac6398eed07ae3c0a927cc731dda0fbc795524da0da242a486c94f09e6293a485c90d1215486e90f921aa4970d4c1b4836b12894926830825b1431491e9239249108d491e265924692c712fc4b15249897e20ea923c4c5107146f628084f914c53c4e1b4836b12e13bee78983d71df521b60428083039911a68de846910d9491602180a8a4871484603446988d221aa920c86f08da21b219ac0e7066a09ba91fc05b079548f61c482baa477096c8305239937a12fc4d95237875a0e9c24d4d858bee361291ac1310b9e0ba24f1c4fb09e2278a7b6cf6d0c5148ce27c8a38a463131446b522f802a0f2a916c303034143de188908f0baa43da915c487097148a60208114a44f05b41bd8265069527e60f781f305c50586832836502c227e2912d21f0ab1122e24591aea447178431f5221897212d409783caa43f0eb41d484b48b9f07cc1d685cf0ab1487617c91ca8e83180c3a0521b9eb612ea315c4870865189e31586870c4d48660f28532a42f05bc0ce521583a6216a909c12720fd48467958eed07aa3c0a806c64902c619cc8068188a41f046c824520d9d2e3a341ea8e84a417035c7bb43fb8b260fea904ce3507de388a903c13105d146f628f84772379481627e809f19f9480e08f84aaa35346a46e58d17051a3622900c4c31365355e02b84649a8f06e42744d419a82351c1ea8d56a3ff0d9c39b4d85870219fa672cce51b0947f66008daf07de371a8fdc46d0e6d47e601c8fa49e133c2463c51f782620b9a8fac03903f547ce015803117bd47c60438c269ebb0dfc3404f099de60f5c7844741823e1d02064c1dd099614bc7ae80c89c53388c71483d7184d478607391e082870ccc15f413f828606a409f51ef86660e228f6c05d042143f615790fca093075c82451db810a476a8f5c6ab1fc947a624480229b6336c48f483f307ca2fea8f4cdaf07da30026d8cc051b860fa46d851d982f20d3a7b7c05d23b104663008f6f0231479e8f28398a01730048058daea3cb43bc3144d8598fa361462e51e382f205bc1c551e1866a09d28efc6a50baa18920ecc6ab03b2133c2975141800e45028eec3332335476e0c880a8a39b01048e651d985aa08426d6d1d91b5a2fec1e98bfc9b5b0f841f68dac8e6f077c39b4f9580123e528eccc051b620f5c6dd500b87ae36e23a0c3bd201612b43ac87408e871d0c29751d780522fea8eac339046d474e1de84aca3a3037c13951cf81b6045239bc6af11d61cda8e6c199022a006405440e581ca12427f2c4cb1fca14ba8e5c6010c51472602b91068f0b1e1431451c7810e02b28e2c99f06c626328e1c057079547062dd80d504c5468e4cf83791241465606a919485f70a6417d504d83aa41328b5c56522d508be145822e9f7313c47dc468988de1a2235fc0350d7d04660ea8118824306ec0904ffb88f23fea3ddc28d0f7542d607391a297a300e45e8506586ca42d23ccc1d320c90e7e1cf87988e6f1abc39b51bf870a0e340b6834ea01f010c225900ea37b268423889a6a377103405f8464a0db185483651b98afe1a82878c21304fa43c28dbc57321a146d62b98f72a367180416551b1890a46be0b784e8915b22b423c846f14e522b645c846d115946b602f83c8a35746ac1f483dd1dbd46ae63483d118b9469e0e081bb0339228602d81cc88cf119c45088a708de2962450c47908da22828d2c46f1481283e2378a0e98db46ac63691a707c64692636d1ab18da316c1ed8c60a35746b48d391ab234946b66368c58a357469c1fa8edca34b469477851a787d2469a8d4d1a905120a8473251a99aa60a2c69351a787de0f5c78351a587ea0f747714c6d98da31dc1ea8c6698db0f9c1e88c6ca34707148d0c5c904e904f60eb813c8fc707bc1d4858901651f863f087e30ab13d2630c8f4914ba133c47f50978982425a8cfc7670ea146761a9835712650a9612d82a4939b074c35789cc8f531abc3d4519b810e08da8ccc6b10c75465e2f98640a12f1aac84b4b8d8efa1cd47c44b1b971a451c58d51958b7609828c9c2a1051a2b7a52dc51b0a3213f42798a5a92bf145c28d851912a6257c2778960a32313c448350eb81ae43aa8c7c51b0a3246362e18490a31717142fd4f77806a3ddc0fd518983323f5a8c3c03b229d461615a8326a307006400580a8a30313e44b0515f8a3614748af517f859e0c828bec05522ed45ee0cc89eca2f32c4411e8b7aa21f1c3c0f6877f04c6166c8875177807601e2864d0c903f545d601a80f4a2e71e242d7407b807601ea548c51b0a3a2a641e78a90a2c306648b05171894e29f25dfc2cf04e12ade28c851d08963eba557caaf228e2ada5a6cbc3177e19bc5a64b3189aa2cc2371c303027a1b8c1cc516f971613545d5516d84862b728b5c6690bad45a62dc85daa2cf) (q (ReplayFast.packedGroup 6 0x144428985b91f8e0ec2281c6690a053f1e7e3847c976f10e45d94b7d8106022437f44038a2a14442ce840296cf00fc03c45bd8b7a4be45b345bd96fa16f23d5c7ab25fd2df65db803f07b247945be52ff8a22144c06b847ea5fb1d1c3b240e181c2008a97dc60908652aa635d85b48b7b16f455452f987ca2eda2dec3f3176d09862de8260880f167420352f78c161a8208cc4d102311ee60ea806d0f7143fe04990fea5df018497752f587021a0a979c5970b2a1562978c86500de2332977c58907954bb6039807110a14bae30884baa5d30eb42448feea0f30cec83c52e78a96150c2cc52e58b9209c253ac3bd14e925761de895ca5c7172c2e386a0a5c3183435085cb09794b7e2c182108b7f17042df86a08317073c1bc809d03154b7632c834ea5b7076c96cc36f1e9d40b60ed846f20594b5e07f810f1fdd2ce659c81cc8c0f181c3028558a5ab0e740d9872f0dc241ea801c1db20054b4e18d9038a5a3182431d52cf83b601b4801d003019d41ee0ea907aa59b1a6c8cc52cb882e1192964c6b10cf54b1e1888f88a58b182425d52c38d7214c2960cfc503394afe0f78256a57b33dc12b518d8946463424e52bb83b63d3a95cc3ab074e113295bd2b108bd48be2a8922ea56b041c0cf52b380f2014402b8462a5630f3402d86fea3cb015c03c511fa3ca0e72847c36b0d52447c8474ee78e5e1cac38c87211dce0b2a957c5eb0d054ab634a85b4a55717dc34151998bd64662475c6ad03be3e2426588eaa553165c2ca80b2a4ff0494193525d83ca42ba92dc359123d0d96490899f06ca2632518ca3124b548ae4df84f9124d483674283eb1d2d47de355925c9d071964741510d8c1a48aa245c65b0915416632b902e8c57183431550338c2a47da7e6c37f1f993a2e06b910c9bcb3dc48194da99ee241626b8c5f7058528365068da92419283674a8ea107ce3a1a501cd71141a280c51e4a0d85ea0c3c5064a0385fa280a6d4cda907ca3a226bbc10b0945333622084271999358e6b18de51aee28f26f2c30f062623da665ce971bca085c6c944479d16111c21c84411995111e66784471d093a2e74c8e8b08763352704c2491ae935de186890499c332546704cb799763824680823b1b91326664c8249048635e264cccb7047a326a64acc95193132d66eb927f1a1932561258241048e325264ccd77193208f465a4d77849235da953c21719fd48d691a8f7a9e0f3c1c76e83df1de13c1e1f583d31e0d4a9676783e71d5d4a8e0a481cca5430f4c1f583e51e0d4a7e4de89b10992236a94ecdc319f608ec7184def9d9e37bc10b8da2a51f0f441f38eba99db07042744209809e082265ecdaf1bee085c7784cab9956326c10b8cec990732f46414917861e245a704ccbb1c6d35b694782f5061e285260bcc171ada088c10a8e08a53737bc62782151b45480690088dd0982235a900c4cf240132ee94c823d19754a6664f82431af94a5e15582e8a52b23544ca82f7130d37ae08581589ae326a44ca82f9130d306e60d8d9b1ae2302a60dcdeb1ae2084c60d4deb988e08546f54d71843e08646b852939b36335411d8e16a50331f460a8217180935de121824b1aed382e7059280997b32f46bf824319413ea67008fa918f1382e121824917e9320e71e8d090476374260ccc191c16375c10a8c82983330646058217183530661118c18a5233a5462083f51d414a3e52882fd140d4a364cd898905f226f26f4c0730281305e60b8c07042e3202657cca3042a32ba362c04f0d8937565e4821717b935be651821d192535b66ea821d1ad9303e60783249ac723544d48311132930666b8821d1bad303e16782c097e7358c6078c0917e6086c5fb4c0f981e08841098c18981f303c6224d639ac6089410c821f1add358e6f48d63043a36626f4c223042a37a2607c217181d4a2e2dd85dca51316e42ee5287a50e314c5fc821718214a1e9438da7043a3592943c215044637ca6f3cc411b2a08546f3523998e6370c10a8dfaa23b447491c5283a50e4a249418c00a513086410f8d68a50f37946c98215187d4a1619282a7240d27de61589f6a507084c6095209a41249de26584cd11b9482646d84d11379350e6a183e917d930ae615821d044635a2615cdc7042a37fa611d209184630ac1f38c26a41348241fa9276a5032f2c11e8bc6a4ff08ec71f510997be44246054cbd847a32f293ec5690aba373a759cdb51c4e08e4759500b9eae056a784c2391da13aa601a8be69d2715a40fd45678ace057260fcc1f047a2fda714ce291e1208f4805442999aa10a47494e8386fa0d3270fcea9049236626d4d20d07ce0f6c7414cdf99be09246d34ce199c2387c11d8da8942f0d8450b527b8c020b2293cc8eb1f1149de1f48e24a4eb077c7c5c6af0a5e3e2c80c52738bda18f2518ca3106b20dc44a14a3194620d5c4b744d78c92058c27c84d6a44b18ac9124ee9a216227a773c1af065910be28088a6885b10b4773842f08921114774487b88da21ea672c4d119c9477e87791de87ff0ffc67a5271913e0ddc43b4207809e081a937c1110345442e937885b06ca223238bd10b0e2d179e2f382c086bf0d741af894e90b30da41a98858a4bb1ab492e5233a46628fa937c35906e22162936c29b1aa549ae74b861b1d3549a674a8f2f0c3a3caa933c4f1129149960ef852ea4c7) (ReplayFast.packedGroup 6 0x118c0e388b908ea298c20589088ab70bfc2ba85710ab514ce22f8531097a144428785bd05fe1a4434585330bd217942f0862b13ea2a24543891109a243dc52545338a1e12f429885110b7a0f04299884110860bfc28686a10c122a5c2ac92e70b6914ce298850f0a2212f42de82ff0d361bfc0e388b908ea298c2268493097112f62de84bd090a27f225ec5bd0a62102429981c320c612f241bc575106d14ce28682ff0b7a16fc522841507562c342ac85750a652c36204800d0a920ee4299c2ff0a6620de2b88b608a6716f454a85328b7b143c2898531106e2a0c2888a7b0cae16f46d248378a62143c28988370a2229ec17f8b0d12c205bc5a48111169e06745a282ff152e14c4289850f14ba3dcc54a4b4f8a22143c2898a7b037a3d445dd4b49907220dc54b848b02de2d2433385fb0b2a16d25a4c65b0ab210542754b45a09e36a2586c53106f22c3459ecfbf0a26143c2888a7b05fe2d242808a5d081227f42498b4507ca2cf2586c50f0a260bfc298851114f642ec7fb8493152a2972553c1790cc60d2a3dac7b50e6a3d3a550c58121a920ae8778622897b071c28686a1097a0ea41e082ff0a1e20ac32d8a978ae216d225ec4bd09ba117a415c82b08ea1f4254acb5f086e2c32522c3c108c5156e5bc83e707b62d3a299c46307860f0437f8409075614342ad850f001a20ac29981e500ee13b22adc65b0d421bfc30684150ab1121e242849e85ff40c417f43c582e6008a1dbc31d02b10bfe17f83b70a2a144c28783c514de20c441984870966156c52290d1090a1844247c65b091e103c2ac4a45948a0f641f98a96948b2dcc1ee8aa08ab7143c28a83c5090e144c537909505fd123e2478a94890f143c28a83c51062144c537855b090e291454ac60d2441156e17f855b076e18442c08bb116c20fcc55390d1007e41fc0e08de4948b143c28a83c5106620c42898a6f05fe0edc1e5865b0ab2470c003848709da0ee4207c40f09c9121e24282fe878b0bfc2438485078924269758558896712cc5ad83d116e512ce1ec83e5169d0f1617f8bc10812117c1e28b610b02435427643c585fe2f04204845f0ab60f145d8858125610f1617f8bc108120fcc22f82ff17821024289850f106e121c2ad92b1075a16041e286ff154e02fc01f9056890f0bfc24384b30b7b10245e044ed89da2d6c1f48aa089db0fcc1f28a94896727f417f4487880a0f041d482ff076e121c0e386ff081212cc32d800d0772126a259c2ff090e071c37f84090ab60edc2598bb116c243441f98aa68967101424384b30a1a3f02243c40507820ea417f83b709721a6c30684870dfe10542048559001a0ee45b0840507820edc25c86090b31121e0e1845d09d90bfe28789090a22121c2898a7b0a2a29cc20283c105fe0edc2de84b90d2e182497c45bd8a22143c42188410a2629ec28a8a73078202cc28684b31f95101625b81c708c50bfe2de8487121214442878a890a2629ec7bd8a130ab6101454385d513ea127c288850f01de042c48882ff1ed9046617f8118880b121c20280ef093d101624385110a1e144c4848a7b0c1212e4420851514e6210c1db8405148a2e1c24f8e9d008a10347ad4b878a22143c289890914f6145453984870c122b4e25c81c70dfd291628789090a220f941f984870a2629ec3048433097204bc2508fe11529101648485110a1e121c2898a7b0c1210cc25c812f108214545398843076e16f45d28ad308fa1d443a4840516b60fa47f08aa0880b14542888e9d076a108c7ad8081081a10145c349098a22144c97e8909258629f2484c5130a224bf452284870ab6486424f890901de47a297ec48725fa12e40dd8532a5fb1a5c29852f98b3216d28f4c3111edb13447b64487a062121a5b0c55b17620f945b050a3837a14ca243c5150a22144c2878a7b14e6428c1e18487017e117445c847514c6113428785111082144c53d83ad076a47a2243c5110a1e121c8cfca6308ea22e2243c5150a22143c53986ff0a2629ec85183c110820eb41db840b090e1562851c50f0a22145453983ad08c6143c28888410a2a29cc2898a7b076e071c97584bb1172183423a845f0ab2102c5315045838e12f2803c1c309d927f64fe84e69ff705e48224bbd8d6a3fec803465b8cb6197c2ac4b5f96be10e45de4f6d8d2206b40da868b1ed92de65bc83d116c12f06289850f1777297423a88b4976715fc30685588ab7156c1ed83f116e5156e1f8855a9753112c1dc455b87ce2d6c1fa8bb715410ede2de855b0ae60edc5e083f117650ede2b98541076e2ec41f983d9154e2de486a83b30a22143c8518ba9090a2eec21e866914c621fc53350a3a1462eea201c40325fa140a1dbc3f107ea0f6c1db8aa123ca2dca851c43d15e53f1e0448fa6976f00fc8f24b6388ba48fa2adc55b0b792c3621e8b6295670224056455b8ab62acc1f383e517612ace2ad8b6107e22d6a23ec5b90a22144c23e455b8ab62acc5a783d916b52bce28885130b72140c8cf847c8a071444287850295cb02240114abf810a3e0c03d4ab38ab62b945b18b5b07e62a5402b8ab300164792559c5490a8e0924559823d00762c3404380228ab7156c1f483e507a22edc5d98aa116e62bcc8e480391f8e2e947d280570e721d1c2018247170e2d1422e85490a8e14341248abf007602243b790a29f8f)))) (q (q (ReplayFast.packedGroup 6 0x1ba43d98673003906260c4801c80430584007846b24ba33bc42682b10fea12844058377075a0e9c24e80ef093617442ab802107563fec40b82751fda204412d90650e4a1c4c15282ef1005058625f82b1001e0e9c1d583ad0fe2126c24e85d101de042c404842b1072074c23585eb107e13fc3538377201a20d47fd8813225a05847f6825b101911ae007924708570eb41d3849d0216126c2ab854703ca42bc83385fa8563003c1d383ad020e1272007c4cf0fae20e400790551ffe1f2a007c4cf0fae00742aa854f0a8e155c3f08021074e003c1d583ad0fe2126c24e846b022a20ec2fb82b705720ac4188883f06e239c47398e411cf6363c2158e768faf1f5c23584c7098a1fa23ebc7d7108e41543e547d7803a33041d383ab075a126c7ff8caf0ba217ac3f3884310162134324908f103a113441744cf874e0eb428f849b0ba2133c2618d7b08d617ac2f98cc10fd61f643f2801d22420c043eb44cf875a0e9c24d85d10aae151c2aa854f0fc2133c41d846b0bd617cc660883f101220d42788bbc908f1f9c26488469af7130426187e89adf07840cd8d298382055a692c6a9200512861d383ad0941342e1f88ee299db342c67684cd09a2211a676cd251a161f9c26587e8977b2ef400e4caf822217cc7ef44a18be6128264ec6a9072d06260e88163031119ce32486a90ce51f963f284c310852ef62ab85470aaa153c3f08835107e19248474a739af632741218dbe9453071435048198492368a215c0390ade10ac87c9150802f005c40c800f00f1211684088f31f45209e2b791f48943042c2504825a4220f441f38f0c903b213427a884290373dfc2724819874e0ea492847f784ca0b8c170869b14510ffe34d86950c7d081e2be8206813f027c1ff87f6850729cc14147f38baa36aa3f6cd6f044632ba3e5c5570a8e0e9c1d6849d177a126a1ffc3ff109911ae01083a7001e0eb424e849b0be604521ffc4f31089027e04f84f909fe210a04fc7f509e21fca00ec81d104a1f2c676881b25722064235801d07fe209a00ec81d104a1f2c676881b25722064235801d001e078c3f680ab013e140467e481d99da206c95c87cb103211ac00e800f07563c6440e8cc10fda02ac9024bbd822217ea1ffc8190f96007400783ab20aa2ef43f680ab103a027c1ff4d2587520eb4687c127096d342e304921e8d6b1ad429a4cef8bd648da344c3bd208612fc3444ced87520eac22f4ce9838206ec0cf4cc182de3dc2652c3e31dc10d661ac905099330784082819e8f1b09943c64bc1863624d20a1c14305852eee0f0908c9763078490b4285850a0a741414285850a34741438d0e850b0a1414f8d8c975f25fc26688cc974b134426588e89733132c1828736970f2dcc1734b7984ca0c9a5b9c5850c2a43523a1c4cb0b261d0a5b0c5850c1243525afc30305e226125adc30b12ed2d3e30a923496930db44314b458a86437a59ec0eb1ef51b0e3048f028283046c26181410d8612a259dd201253d0c8e304861506452cde0cc922890cf21a417c886693870bf44e14b0d824a47b2572c615240d2a962cb8606952b0ca41c44a7385160a741508d2485070a0c144829b1c9d0a0e69e82831a5129be30592d287870f0c23146d98bd619ea1afc6d924960d7c49f4a458a9a15142cc448d8a3641a20d5c5c904ed05ce2dc80d7219d03860b9848d09cd034601e80e08197032c0d580d0945307041a54a218d1a0cb2509c7030451190e305864293fb1334297496192c248b44824961860a0c444714913887e10f4677426181b20982484c0d9045d21067588ead07b63aaa21ccca50472330221bc439086d20de1b78355144120ce7d98441087233a23dac1f1257d1e3630582e48d8b099c17046c19932389c6da823b19dd08163608204886f0ebc3d0843b086e342a348c4cf0e661de4856468b824a185481986a105d20c5c1a190b48ce307ac36246258a36147420245e9a236126a2decb99175e0fcc1ec8aa48ab715b48649288890716e424144ed8c1212d2259c5ef0bc21562247c2af1f1d10162c083c6835b40c40d643c582ee0f121ccc03b15c906b61cc850f035a14542ad88331062144c537851114e6119c24283b5091e379430881c120fd0e660d684ed16c2472425941b58f6a19c20d6c4050d2e06d40d682ff8d2a1214676907e836b06b42028df1080a1acc20285bd0a26143c52e81ad0d2a0bfc1cc81b5235d0e6617f85bd0a26143c52e81ad073206d485d43998a1e16f4518851312c22cf454141b589262a520d6c4050d76143c28884050bd206b42ad88410a2629ec30c869705fe06d4488906b08660f04249922525ce2d820dac50f0a220c4c4db41ad8b7a1014288850f035a1acc54441ad8bd218943d387350f361c542de84050d2a14440d681b50a1e292c3c683988c4b0bfc2e886910d1618941f886228f1b43041a8837106b227d44b38a291e8a489c12c91b3142517a620288370f1a17a241bc4050a22143c35b8a868f1b144435c8a4d2432244c18689b88bd316f4202869505fe1444286850f150e3dd431a8b3b07e22cda2dec6bb080914ce339878d073112f68228462880b16f429882ff0a22143428784bd108621042998405078216fc2ad85590816467a2adc83705fd10162de82ff0ab6170c202455b8a6216f425e85110a1e156c29988411086) (q (ReplayFast.packedGroup 6 0x42e41a882eb1af6251a52dc4250d3e14640be8a6709e6296c4a88a3906da35ac53290b905d635ee25f91fa9ad714641b684c123f60c3c4d24d618b1a16d267ac4990cf533be1458b28920346444804ced83ea2bd2660c1f5134d32be21285170a3225545358a6309f2255a4aaca6712b613c44aa4a57a276295a533c4f309fe299a4f1c4250a2e14644f189e894bf12fc2658a5e975b109428b851922952cb65d682a115e12b6652b8ad9158a0a2c5634a57a3262cb41448af892a3109428b85190a3a295c52c84f312a117a62f484a2994f146c28c84d522e12e2e4df85d513792aee00390e4884b2aec212843d08622e0a212cb8b084a2e7a55dc5190a3a3ebc55d8ac3087e2e7a55dc43d08922aea64eca5b12bd32662f5898a990313ec3d445e38bc618fa247c2b5091d180e3019202881305bc6d483b5081101d60048011011e01d40a892a293cf00ec4f345f1937213bc4d443b782160eda2f1c5f10bc61562635c19700fd317e05f80c301f531662b584430cd23e4c1d8460d8c1a04ac25b49e393c6279427a89f4985302748414c1fa4fe0ba25dec47709f641425d9c6090c7d1b8e08d86e2975313249074ba183c2408c0838d28973b1b9c0c548a19042055202fc05f11412e6e2f586b10dbd2e5e4e6819c97271a5421585b4875305b41d4477da02a3e4239ac77d0e6a4b1a5c7cfd10b06448a5c6cdab051a361a5c0c0c3004524d618b893496db0e040b78c9896ab0db48284b4182de148a591c46125dd2c562b98aed80862ea2306c4b520da18341394acd98fe3be41f48f2c9573165c215865b02f51a2e0e2868a954b0cf41c3444f8a6e06ec83f440982de36a420480a7089d2a7618291df2181003e0078aa481a3003c06844b3801e12ca1ccc00f0731196e007865a9443003c5d943c5801e0f124fec00f25ad27360079072909b003c9544607801e181a424c00f208d211e00792f29087003c805483f801e428241dc00f1ff120e6007905a81f7003c07d4835801e3e1a090c00f02411ede00787b682eb003c0ba4831801e378a059c00f016520be0078f589043003c7ab481d801e3d6a011c00f0045156600785588ce31cbc39587190e4219c240bc00f1eea16942594815842e3cda409d0d10945204664982431ac1203e27989cc901b0fcc64145518aa232da405cae5064920266518d810486375a2a8c6c107ca320a2a4c5490aa216623f0c43d0fc1201e1b78c9c827b180409e428586a20a122a7c0bb205905c60b8854e8f1b0c643c643c381860f0a362c1290d89200e0439078835b06b456647ff835a2d523fec1ad15391fee0d68b9a8ff306b45cb47f5835a2c523f5c1ad15d91f9e0d68ab88fbb06b45ce47db835a2e023eac1ad171d1f460d68ba08f9f06b45b647cd835a2e4a3e3c00f001a3fba3e2c6ad24391f0e11e8c288f6b08f43d9cddd042a309a3acc1ad16451d2e0d68b408dd305bc811452383c24ad21cdc2191ad5033609392c4803717dc97a400d801a033400d839b08e21f0a00dc00d0f86006c00687fa8037148c00680cd073602ec35781f106aa006c81f4523801a148c1a887b50ff1148e00680cd073602ec357903f012a1ba21cdc74b0ff90b8612082471af9033600687b30ffd00363d981f303de07c412b80b50386071c3e6839b001a20840ed80cd0da61cc43f3884925ba20541aa839505d60bd4170880e819b07c4066801b812a32da006c39b0f9a148c0f8801b001a1d640548cb68eb307bc0f88257016a1abc3ac81c3037a32dc3e280950f6a0d4481f47c583e232dc04a903f06a20d541b3819f0fb60414403452383de07c412b87cd0736071c00d800d196e025429180a88f833ccc6e2823d1c65148e0f787c10a4631d46e282151bf9148e0f792391f22148c82687dc8f83005400680788f7f32b49538c9e87371f340f781f104ae071c0e187b30e9607cc3e887c703be0e6c3ea92dd0f8a0d547c586b30b6a15242a8922f0b3212fc96287ce873707bc0f887c70d5e077c12b81c7002a00341b7839b20a21ccc27f87790f8201e47c889fd0f7d1f363d9874b0fd61f4423687cc8fe30e0464c47eb8f661d2c23c846f10611fa696e83828fcf1aa496d47e58d6616d23f0c431089233d23ecc0bb200509fe6c48d9304fe345a3dac1f303e20d1c0e187b48f6707bc0f887b28faf1fb46ea8bc68f97329c64b821517991ece85182568eb30c34967474b818a1ed2374c1f1196d19ce23c88ea827f11e482840f181e201b409f467194420b2a2bcc6ad2005155e01e91e48aab003c9548fc088b70ef43a5875908b61a3c8e9454f84d60d3a17dc0370ad60bea2a3c21d044635aa04fc4c3013d133e46484a196e640e21d4c37f033d0e9e92883a9074e0f941e98c6688d71abc801442b801e197433092f2875b15f433843ab87560f841f98f04875731d41ec8c6a87530e9c62c83d918b50e9e1f083f307da3b720e9ccd91d86060c69b41cf83a607440e7889a856336542bc8ea2802f1abc00b42a5983e311a0c4c6b124e5058662f8c6b07aa320209ec59305fa3f9200bcb8d24c9003e00780168247382c884409f823604f2010c3070626068200ec37b0245003e1d483ad001e487c25b8697037614dc676400f874e0eb400782b102c211ac92e87f5093612742508cef0ba203bc405884d06ee008404f88430312) (ReplayFast.packedGroup 6 0x189457485f115ce1254578847115ea129c53f45f187a62bd2257caf70d321a7433d914715ba0904571824322c22ab20a0d12300d2108c0a08af915b62bdc2b281eb0be212bc36c8aeb228e2b7489c8ae9074215f4364873d04863e04556844b15cd1b6657c84af03d62bdc37186d8895f16e42dd84af15e11b8e2be862515d11b661d185f115f21594364877f0eaa1e4487587af14ae2bc22f8c59d0b3e2bac8a38adc828305042b4856d1785050689181410c4a2dfc131cbb907b22e8a0a0c0ef028211ec24f4141854200d434c869d0cf605045818b0722762bec06a85bb0f5e1e443cb870f0db6098c07b8247065205f41c48afc828303bc25182a10d321a7433d91230be2085436c866902821ebc2ef85b70b76186412492e7048e08f43718abd22762ac2371c6e316862c9c8ee8b168dc7146c28c913b09222a4c0098b66828319a410a82a105d601a421187910f2e1e4c36d878904921b8c0a0853d0b5d050631280690846050488a844b02fe16742d7417f8a3614644134141806a07a428d85190a3a03dc8ba817d02fe04cc0a086f90ec215f43bf859b0b3a1084413cb211f6e2e123b0cab521022a6237cc0811f2a1af40278a988dc70a8401a823d0f2e1b6c3c8870f0cd208540f480d50b76465407b9175040207fc0bf81410d7a020437141418a2e146c1d0883d0282212a371c5190a3a1dfc887859b0b3a108458946d98db22ed22f8c2a1006a07ec37a86f30f0e1e242f886690a1a03542dd8bb52196427c2ed46d98c4a2dec348c3d9173d17c603484230bba14f42dd85af0a1b146c28c8b2b1f6e2eaa261d1f90df2209a257d13b15bd12a6431885f09e22182234cf81006e43ea22ccb39154604d456a4457904e15bc37c91f8884b15ac7f991f888032ee457a8b290ada00d406a85bb21d10efe0eb86e28763077c26085ff15390c2e334866d169501a6212869d0d32145c03483b113ca44940348517084a0ec44f2840106a20efc89d847b0a32298c28e8a590a3629740e481bf0a1a32bc535811106f6192451d8a1f0d52059c1858903218629a42ff845908d20c5c5058807023e1cbc399872b0eb61d1485f84af08ae136a234c1c9037e055a22cc1c90a2e1a7c17582f908d10c2e1c785170a32298c324851d14b2146c52e81c90a1a1a7c08d830b03ae11643bd82eb05ee11a61728a0a88b31cbc399875b0e8a06dc254845909b510060df81c5079244a465743c98d3a1a6489843bf877e01a428b84250762449c4f243bf80d2145c21283b113ca146453181c9037e071434f851d195e04440cf819d14763ebc24f82af0be60ad453482e514160be45988b348763146428d83b11f6e145c212806914c6147433f8faf09850ec634c869d076219ec2348cae8763145c21280690a32298c41688290a3a296428d8a5d0be2125c8a4918f0926034c0098cc10a36147457b8ae7158a2bac01b83b108021ce435e83bf07922ba22f8c5170a3210940348a630be219fe33f8691228e2c648b68af68d2345bc12484708be317c428b8519084a01a4531851d1f5e45bc23882470d2213545a18b2703320a245684691967e2c840cc8289159519fe5618aad157a08f426a8aae8be332bc34e86990d0209e40e2867f0be2451c1a783828cff01a4212851712ae125c8c790e30d2219fc556469183062b5a33fd117155517c628b8519084a01a453184c3998211c657584d515e111a628b842500d211a456c830b020e240a234caf519de2ee2185c51b0a2e03a62638a5c80d31464212806912a232744af830b01d22eb423484c3060611b48ff40e980d2327428c842512be0c2c2618caf12a21a7434c85f70cfe0d4423480e90e6e11c4452806912a21a7465786990bee19fc1a88519084a11a464e895f0616130c074873708e213cc42e4469a4b2251a185d133118903a62128519061a2694279892280d3257c212851900d203a44808d7b061a3582074c06912be10946c280e912c228f447b830b13a103a634e86990db101a60df81c500d203a48958425037e071428c8a6d022217cc0ce86990d3e128c8da863a81d3257c21285170a361464234852101d217c453084c3120117c628d869f0a3214748cc85eb0b2e16541e38b6f15de2e8c52d828b05422c945678fb71d3a126a234c069084a1a7428e846913c6277c0d0876106a247ec4e8446988d2109428c8ced1ac116465c484d5174d11a634e86990db201a44af8519064e361c2f8406980d2146c212895f0a2e3d2428c851d1ac236144bc899508d247fa04fc8ab09e22292034c42512be18646da869104f2077c28d85171e921aac0be81bf038a1464088801d1b0a067441b8a61120202545d490050bfe01a4397872d23ce1b843ad879f0e161644111809f214e425c12786691ef91a4630c832715c207d47c488e30d2221e26dac95f084a14646bd8d8513a20c9c6c3c1f515c1361634e86991b09257e6c3895e9b5300ec87280789b0f0714083902303921a6428d81bf0a320554873918d236e16d2536d0a514d935ee51c84f1147d35864d584f113492996008807894b7146c28e89e1077a277a4afca5b084a2544657895f14ca25646b089471ad70c3c4914d6194b610944a38caf0d3a1a646b0835106ce19fc2fb8bac9ac3077c4af842512a232bc53289590bfe130434c8d6123cd299634e869f0ec2))) (q (ReplayFast.packedGroup 6 0x6348e741cb809e205a0e4c96b12a9071615a838c837f171487e404f809e16f20b9c13702e505fe00c8236828329142fd40d7800e404a027c04f224501a61638260809f05040e581c9037e0714312804f16722cbc1ec8b32809f050434f81c906160b9c34c804f00d2035c0bf863f0be611c20bfc04f01ae01a407781410d3e072418582e70a2e146c485810b08e2291413185e881af01a4027830b0c4a2c04574821301ae145c28d911c81af050434f81c905ce1a6431f85f3092e12642004069809e18940348139080e0f6456740698d3e050402781c906160b9c31280690df22ba2034c1c5037e145c34f81410a3607240ab890b217214644638069209e1a6431f85f311ce0d2c14a827d15922b1c139801300ee05fa027c30b0c4a2dd4582845915ea2ed456a8295006a084c02781eb0742050428d85190ad23a4c37786f71ebe1b6c10382c716523edc5d380d71eee03d435e817d03060f24040908115811166077830b160a18945ba81410d3e0724173806908462bd4109845917720a5c2b684c304c62d72238c3d3092e12647a6847115cd116624c8f4d08b110067a684010e7a2ba2200c1410d3e07241738069084611c45a88401163d11c628d83d315fe2c745ac82c704fa129c4e3445980d2108c5ae84011651101e5ba8139159110062b7827d09850f260e581c9037e071422c430b8b0607f4312840107920c2a200c1410392146c34f851900aa3f4c17280791f6e00fc01e849c8697050434c869f24450c2e8aa8b6f07e62a420a0c73f0616146c28e8141079e16445bf856d22460d2c30c851916f619a4200878b0f0e175c33f85b9163e3edc5b8440188020c2c28d851d02820f3c2c88b7f16f619a439f856d00d2108c2d786e30b3a2daa200c30b0a3614740a083cf16f616445bf91230e7e2d4424d85e900721a442db850c8617050418591530793101c1f083dd17290d2e0a085911fd229142b985e886170c2c0a081c9037e0d2c0aa91230792050403485170a360ecc7f486190c6e127c23d8471080244dc47384c7099a27c2200c49f08f611c489d869d0d322b54200817d030a19ec1c68b46869706fc034814122460d2c1e4c4a30ae218dc7f4434b9fc60ed41d9914f17823fa2185c14100d20d2c333830b07920ecc2f843c982820f2413c851b0a3a0f3c28b8519094617a46bb811122a6151448588c71fd2339424143c98d3a1a645c791230bf21662185c5f306960f24159830a879317cc1e48788869701a41a582b3056a128c1d98141095e17c67f49122895f0d2c1e4c2b3056a128c03483b5028207240df90c3229e0f240bfc3e102fd0f2603482b3056a128c1d983b50e8e05021a5c1bf038a0f242f8834b01de06140cf875486970f243b085f107921a740e2811105520d2c25787548e8f1d1c5ca45f187922d1c3c980ef0be11e4e0a08789224617e42f98fe88f13146c28c925505811d862f88ad48eab146c28e895d12c91d1e1ec83dd1546448c8a78583063a1662185c30b16991cfe0a081fd22be1be637c8af48b231a7434c8b8f224615c431b8598828316440a08af48e7b0f4c57341418b2205048158ae90df30f6457741418b2205040e485170a3606fc57a86f915ce12640aa890b0c6e448a37cc59115ea0fb45474591a246189437c85910e7a0f4c1f28b6e8e7b18945a883d916ad164637c874707fa05048918b5d0e7e164439e473f80d2108c2b791f90e7e1b7401c913b092e463c5948ad501a60a2407b80f5030a04cc3648b468e8f1be45ae8b8922722dd41e88b948df3050424986f9174e1d1c5c49147156e320a3a3c4d50e7b145c28c851d115a2e5237cd1230c4a050424984990c6e072428b851b037e146448581550df21cf45b884d522ae457239ec3d91722145c28d8519094e135465384cb14f51be631286f907b22e0c8a38ab7196d1be60328a9b228e45e236cc4f112491b2631b9184895f145c28c836106f228b2241c5e90b6e01a42118bb916ba109457a414f829e01f2238c5190a362b647db8b2d15a1101e551817f87b22a7a0a0d12302fe05043128b7e828305fc23881410d321a7433d912300d2108c2b686c90db218945648b7b092a19a45b88b750b7212bc2eb87910e8e1d3c3718b6b09aa000e203800309051b8e8a38ab71622090c55a46d98c4a2d42364c17f22461b24334862516f51b26034842308e215b48fc873b0f0e0ebc0bf91230cfe126c348d13b0c4a2c7a33fc56d05164a2a0bfc4710282098c33f86910742126c2f4847b227616dc0bf857d160e2bfc57d80390a1b0a2c62c417f8ada07a4034842302fe47e45b28b1d051617743c8877f0b3a167c5a99147161d05fe2b681e90e721cec3bf87870bba0a2c286859d0b3e05fc8a38b0a8d2305042388263074207a4034842316122f0c5b4857d0ace47e439c85e90b6e1a4233fc14108e2098c1d081e900d2108c2f485b70cfe159c3348b0916d215f48fc87390d231dfc2ce859f163519fe0a0826316ca0f4c5da426384c61a445da42638d321a7433d82630a32147433485f115aa12543648a750b222adc33f46c98a2e146c28e8a8322b229c22f8c5170a3614642f88a7f150613cc29084cd12ca243c0838ace8be3145c28e84bf077a29e2257c4cb0a2e146c2628a8288e3050434c869d0cf6448c28d851915f22bdc5628669095e) (q (ReplayFast.packedGroup 6 0x325c11e8cb296073a8c7d58d948fdb4a1c60c824704961fb45e341d991aa269c4d481d913290d7e1b0835e928b0d541b7894486c30db41bc836114392c06359867c95ff16fc28d82c086e70d9c1b98375129d2bf647c84d114a12bee26588fa95f3071c0de815695ef042c1c64af591660e32060c1bd038e03040ad8157007a01e2578c08f23a92bbe46d84bf11ad2bae15991cc95d3183c1744ae78b521562564c38d15920e22571c08f046d2b8655e817095bf3fa48594add931e192c4df45678ad615bc2b38dda95b70d3c32e866095b309941c44ad7967a3e3a56ac58125d521d6200840710e92b460808022959f0f7463f4acd959a2b3c63183e518f12b3e1f683f31de52b2e1f683f31d092b1634d8ac495930a9c1a74ac789fe499a562c5a90c1d2b0e33191d88d3f00ec8ed869e95830d3c1c44abf809e0f3255ec69b066e0ba255cc60f08010b9634d833705c92ade0e38ab585ce0ba4153832695631ac42e44aaf862e3faa556cb8f04212aae16b84009547079c19282d5039918360d2860c90eb19742ac448d891a18442ac485189fe24c217bc87710a20bdc43a46618cc2156230bc2370273152c30b4135826a2fbc09c8c7e8c6b421c8a2460f8c26183c2ac44eb801a08c419c882103990f161e284ea8b47168c20046178aa6185a317c62f0c6a100254fc28b19850bce28d82f295270ce41c148418b9a19921ebc3d71082312c1e88c4890830f741f48eaa8c3b2a4c30e8edb0c3e3b3a30ec61d0c423b4a1eac841251e3b141ea8eb495372a6c6298a9f18992a6e54d8ebb07ba3b1254dca9b153f0f6c1fa8c4a95370f8c75a4a998dfe4bbc6364a939d0239f430d8e78952322341b1889e8bdb3d9c21641898bda1a6c0c440818102443a539c085015129c65398a70826b04ec09a8d58879f2df41e7483f8c2a04c42f8883e8bdb17b4358867c951f302c6e483f51bad29fe8d2846d112929e60e181bd033d29d68fe8a7517f60fd46d94a7587ce0fa46044a7386de2d2202ec08700ba27b2538c85b06f2227a536cc0f064d145e8d1836d06de24aa02ec087095e064c02e851694c73a041508d2a92ab255476443d79d6a31341eb8eac94c3181c2384a5b9042199a52ccda707de2fe252bc151029217c2516c1510292073250fc47913b10a6614c8daa815b17c40564a0b80a2355a4f9c965097e23a24f3c6b1016619ea4f1c8211f4527561c691ef057d27365d281a0938f19bc3368f3a92e718dc2cc8327064a15fc94b496b8ada00d4889496593aa239417b89c692c3207425b495f8c124882436c86d03412576048808d0b7921f66e18f2f0516397243dc87b10f925561508d3692a3092467d48f399f6239e79682491b8520e628d8272902f340c6e582491e751d4e81c8a6f0afe166200ac013002a00442ca8ab88bf729cc2fd8cf3047638aa2fdc23d049232e2270c4c715050e8e2d1842081cb2d9c0298051239201f42d983a3029e054441c85fb093e1d4c318881709c2039240bc07d0746054401f85d68ea715cc5b3807d0b660e8c0a8814f0bf6127c8e480531072004c01f8599148a15fc24885d709c3138451445fb96ce01f41d181510b6615cc01f86370b324b9c2bf85fa8d2318dc15a83208bf70154028801104ae10042eb8345046d0e8e5b38055007e15cc3a985990afe33e49738a450b66014c0288013002246dc2d7807d0d222e84229842109c60e8c32b8e9f0b7a17ec13b923c8747108427184dd07451d4e03e8b6700aa014c0288015002246dc2b9875302ae078440b48b3993211c240bc5950b66095c84081cb08a6205c31f47538b6612643a9863e8f031e0453c846f11811e0623c88b28ea72d9c2b9807d020e01540288011236e27b4229881704ad14fe2158400874716f424f40038aca16741d184d50b721e0429f87490ea6000a471c247114b0914684486d899613144f8485f870614741c6484b90960a5413e8d26909734b41448e42882310442734845995a084c667483d807e4aca41cd2eb258a1e2a3c4d24108de11e44d640ab808205140a585f10f1202ac0c684c2906f3c1c9084835825203b2418c4cd105b11e400b482986aa49d239ac1250399076639a81d88e871aac0ee80710e850a0e1418b8d1a25209e08585f30585205e2d381f10afe181c5228fd88f5f105432f900708c91e5618b8fce8f273f64228440f890a103a3c5c5730b311e2600685f1008220e40554761824e055a3aac56f23f11d1e3e3825680d30a04034405980ba01640e6471d8e1e1c7239fc637064d1cf614691948df306340e646e3811e073234cc1cd139a1a62350c6a1027604dc68846a197ee04e45f1405f85da25cc0d082f912ed013e027805e8d3f013c4f34075809e01d22aac04f0aa91a7602792e48d33013c8e74691809e2112333c04f177506ae02781aa8c8b013c55f4625809e4b822fcc04f234117c6027886c8bd3013c97145bf809e16fa2ebc04f2011172602792f68b7b013c7c145af809e46e22c8c04f1f81147602786448a37013c2e44519809e423228bc04f10690b6e02782da8a1b013c4f944c3809e3e72257c04f11e5129e02787948907013c6db4471809e20c222cc04f1ee9101e0278f8481b7013c06d4401809e1a820e6c04f03990f260f091a702ad039602792e301c90d2e01e91628617181c31f4263809e) (ReplayFast.packedGroup 6 0x27cc9768bae988f2fdc61d8247188d0bde67983ff19f21adc2e482f7218a01c463f8c4f048e301267cc3ff0d6e18fc4b2c5c90c122592679c27b0d6e33ae1ff85c919d5298e5318d8e99df0fcc5ab4ced939a27ca57dcced24122bec0fa83671b1d33b66ca8e79053a3a92664c0e304e927ce6ca8f9f1cf125964b284c713e52bf66648d8f049239fa57dcafb15f933ae41c81a501be127a66fccf708c12c5e1228d0c92ab341c58b8f3e91c7337c76c48af9cc20a246e348a5a54a0f944574819914a20644714815902a3802489c29d24d91e864aa8da0886f1e8421b8912992b00ec8c387469227244c77e844119d52d666e38cff04923cda40cc24b10312d5e5ac8b570492092c6d04b2b9656362211fcc95047d33962a58fd304ad338619d838499ab3bd41458e5085070a141414ccda1fe1182660c1970322073265fc087185932e62a08ff48d3307bc16a869896bf0c1c5af4cb38b4610625adc977002e25fa073cf991b21038e07380e303992c1e2d1841e850f0a1c14e8d88804300845838b5b062248b25adcb5b13392ac6558831e955b17245564caf86f20db44ee4cad8b4a18ba644c039191106067618cfd03023532653cd050302355264ec54b0a86154c3c94c979f2a486a074c8ff01d2240a645d0871ecd2b661618ad9057d30b62d29079185a08da47dc03311f532260188035191518ee34d86950c7531be1bd81e68d8f1b1c94a4c118d362daa533c60f10911e56647802f194114fe35b853e8c8b020c322474388f21d0a32ec4fd14cd09a632e82688b9b1734608440f8cbe103a208c83d01c905de0bb84108d8704943ca412b82561b0a102c1eb04091916008864498c7078496045cf9f1e08342e7483385360a7469945ed884617b221dc8331df2342421d8f2c98971b5438348cb91963eda573c00d15cd01d6045807494cb0c5c81c49f988ae3bb2478c00914c91b1e36388f08e2327e4625836b06e224ca130d0f30e2209825fed1f70d4e2952186c30d18c52b7e56f859891f323e4637830517fa26a2637c995061228f247cc97917fa2742189d25312990c3647c830d06262942631c99b137a0c4446d4c4b93b20ddc4a549f992de294c1b489fa8a671a94299484993f22122134c2690691178e2ca86b7001e178a478c8f705ea23c231ec6b70c7924e64a682fd12711896093862486cb0d9462549439286318c4ec835d1431318e8ce83691395250e4a5919d12850d961b2837106ae264a625c92b24b624823bdc6a9227e1dea61ec97f137e0ddc4934c2d86820b02612c81d09712bee2668afa9847213458048ff897e133447f448d891a1002610c84d090530566f68da1042a3132608c33704e1106e048841a981f21d413b4bfd86020c3c0d04827863a209a086c659160103f607e810d0045151e94085471c0a08546e74bf5989e3b3c1fa8ec097df2fbc10f82191ac92fbe5fc821318212f0e5e18bef1b4e087c6294bef844208945fc4bc39cfa363c1118c3a97232e446c78d650436369a5c8cb910442084c6f94bbb8d5a0e5a5dccdef176b0fc41ec8eba96972ed45a583f307ba3ada5dacc4d1d820f8475a4bad9d823ad41e98eac97572dbc81c47e98fd20e325d4ccd11d46110474a46438d6e190a5d3cc411d2a0fa47434ba59ace30f25d1cd951d42088c6204b9f843e084c60a4b958d6e18c429f4b919bc2085c73e4b8f86e624bc1b78936971b13bc27e892497130d341b04b8586aa0db44a0483789f620da5c1c2c1212209da5bfcea70446365a5bdc38d07122abe1328aae96f326dc27b892696eb3eb488e48378a02249a412c83716ea209476f83db1ded2dd695083d91a15189631292eb0ab123ee01b8c88804300845ba8301061223ea5bacb75034118461f28f8c8b1718442c54b7586260c3c47048358c0e14fa176c2671069017e176805e951f17ac9644a7594ea2a3a5a6cb4d18152476494891d05f2248221cc19908720e3253aca75047a308a547ca8f168e2d341fa8e3f04723b625a6cb4d18592dc67088d8f047a39fa5b7c6970b692dae1738b7905d12c4e589823d049232fa5b4cb6917ea09045fc4b69847a091c6104b65905e20841924b5d85660c9a560c2af231510e61568ac0847f338421c823f048a360a5accd011b92091476348e39942238c66d4b57993e091c66c4b53a50a0c9a5a8c9451b72370c1f08c00969b08e462a4b4b98960f646274b499e1238f25a3ce3704723b1a5a1cd7d04823682561c38d07120a9c5614b3f9c2e08e473f4b3d9b720f846e14b39847a384a59ac2a723c12cce7808d88966336bc11e8ef2965f2ff411e8c24959f2b3c78783f318dd2b3e1ec8ace928b36ec1f983d917f924fe2298e9c86c30d844a2893f06c6253a596c90b15aa1662408cb050246087c10c881118350eb61d083ac965716ec6e54b2997aa2c9e10a8cac964b1694200491798fe087c6e848a59da222946e848f9922e23e2214cccd08512c7e58f8c970496363a590c24519a92c7e123824919912c766c98ccf1637092474c4b198aea0ee258bc2491b9d2026112821f10112c4e65182431b012c464df9275133d2c3e199845909060afa585c1310c2a07341a28400878f4bbc1e391ad21652c2657292ef20d92c1e46688d3060a23724e1cdcf044a301202fc05f03420c3c4e14b05a5262c141218e08960b))))) (q (q (q (ReplayFast.packedGroup 6 0x21412882b119050b6e5d189c30442103a158c08504a20b6c12a811300920ac409a878f24c6082c2da8c690d6623241e7848f026221d216dc049010a09440898fe90b0604d42b8857312ca498c12a820b074e2c8c1e789f084b7370c796823d1c6104d609a8b49048e08f470e413587363742042c1130092021412d82db25221e3c8198c69026a095c2da869705ce0b8c8d6826519bd0b6e00685b325ce29142b98fdd11e61564843857f08020bbc181878884b7044c0428ba7087611546b140858226012412d8043010a0b6a180c0c504ad0b6e5b792910f1e31a409a8849010e095a042c043001a16cc9738a450ae615642bf840105de1e3c3628a6705ce0b8c3e38085010e06ec16d425b8226096c2a39291061a493c23c884f10e20c44434425b822601249738ba70f1e096c1d39033026a498c2c0825715e22afa12dc78f074e1fdc2ec8135a066071c7da861305cd044e08984131215044e09a84130226096c9048251054b0c0458241358226104c2bb825b05e2125420981130aee096c1788043001a012409a820b107e498c24982c2826b012412880430226104c24982c3057e476c8698e8306f6403c3c792091f320a9409a88c716fd15de2d4800d009215dc02086a1041620fc0c981e68aef01242d4825105e2044c3508615026209544f982c30aee33042e784a715b127ce024848f022629d2350c5a902263d4c63645a98226104c12dcbf32411044e209890b0d4216cc08985710826003490492e70b523fa49418c1b091a0fcc12d46a18b66044c2b88413001a48249738fe90b322cb49418a21091a16040e38463212a12d423384930287113404483a2826b04d4690823d0d41044e0a18413009227cc485878f249a40cc7ee806109460034088811303ce20fa4f9c1430b53104c48585a904a240cc3c745a982460fcc65b414393e6104c02485a902862b2c90485731fd20fcc9414143854a311c8cd808722f6050a4f9cb1d0bc22c142d984130b5248244f98401067641e41288cf708c200443e58c1b220e09245a849f392164824582800d144215cc12889cd87ca2e922d4d2e7082701242f986410d6e18fc30283ff0b92012400685e30b2e16544e682bd88260b0c15e81010222044c13b8fd714e60d32209c413057e27c42d4833311d127c658a84a288270444089917b015e01fc2098ae6939b190435b863f0c1223bc30283ff0b92165c2ca8049139a20447ec89f1057e050c47449f1927e244421680e8939b3d4c12885fb07b232da4b2c21123da095448bccc12281244649f845091df2bbc26684c7136123a6869849e91cb08cc3a348d98d6e326431f48d796d22d32468c01102f601621e7c1ef055a010406d8f8f079e008a02ec04100ba476c21c421998362fbc468824b178e086464948d18426087c1248bc8919f09041238d7490eb330456c48098b4a11623e1d19700911a9e59f8d9a8bc32c7c57e8b211b35177e07182768bb3466c12b4135826a34c229cc5df0a7217622e0c11315a114be74b8c3f0446364a207c21f18f90e6e6bf82411b450c0e5cf89f28603202409142f789f222e2064c2f11191012606480210092032494892091a162732178cf7b1ea612d425b858723d901260648049148a15c47fe85990d6615fc2c082f1121648244e684b503ea124c6d642f18b5e0084177c2ef1b29096e5fb8c47054a09244018bcc81930124064825b25220124064825b05e20fdc1f98e9685e331141f88c3e84b7096c6ca845905df3a8c124823d048e334470a88031cf1096e006859519da072c15283f316723a62064c0490192096c35b82ef17e63f242e48f5318d10bbe35b800d0ae218b42ca84590b8215640e585a3122e0bbc97687c318090bbe0fa830305e20e6a12dc0c904b63f2417786b712ca4442177c2ef060e0c0432188ee84b70124064800d0c6618b412d92ed0b2a11642e0842b109a211c0e585a305ee2c8c1d3845f0926257c20788e9098e27c2207c4bf099a239217bcc1b070a2da212dc0490c5a18cc2b880c9001a0c1c0fa859508b216fc32d88470b4636c4178849325060fcc12d8c0717fe300c26a891085e32c8c5a8425b87e6490a064c0c91a12032402482f11f920bdc46d86b72222172430488cf11ae096c42781dd08f21a9c29787750eb641041dd8c6885ef3f245af86b70b910bc602480c905ee236c427847905e10bde18182f700de21ba181c633180a0a3c14a827d08b216fc6278beb186a0cdc5bb42f78606341c43442f184b60dd493a88d284b717ac46f40c980922ebc12d80c911b612fc46b86092221096e0068baf05e2236c42785eb11be12fc46b812b0bc2077423c862d0c6615c41ba8595108e21d48a188d11f1e192c467903704b6235420788d909e2397a178c62d0c6615c426384cd05e226c44c4812b1f1e40cc10688752285032618184cd1335012617b8afb19f20324679804917463fa46f34cf385ee2bec67c80c919e62732685c1f517ee0fdc6cc40c9a4123a9475192091b2a092466891cd1a5e0a840d0897f119a03244324d0990ca25fc4668d0788f201bc6394cf995f60082679c1f519db2fdc1f98d9299d71adc31f4afb95f60bda63fc4cd13f52bee1ff92c9001a19041c285910d6e003c6758233237d27ce1cd8c0485ef27cc17b8ced13e60bdc57d49f380420bde17b8cf3188e) (q (ReplayFast.packedGroup 6 0x253e5438bf486270c4c0d04949a466251a27bc4f71292253a543c3f107e6314a53ac05516cd29ae7608ec50c363b22527d1e1033913de27b8501149d252627a894883a7074c0178035193d074e68b8031191906160c281d2930f261c1904a6985a60cdc2004a67923a118a510ccd51b5d27e64fc8dc288cb24741cc8464869309946088348943f0734552840093e3126c4f88490927b24f41f383e91909285e69f8d4f07de2fa2506ca2120d5103e0c9840e93fb29ac27b8a8893e742c45424185830a061c64649f1a4be128a031c06300450f3e1e78a8c939b27044de84ff1251270e1548aa6934300b401b8be293332d945748324923f0d4c48f49878c1e2342433c1c3037a066a158c2b110ce261c1f583f718b5261e4338ef107da31da4b2c2d105a60d0e1a18a2903990c4e7898312927f321410a8e0c842f088c10b8c1c927b31941fa8efe92733d340d2849c8cdb19b42ad491d817e2e02489cc7b042a380a474c61b0a71232e4658d9091a72e345bc48d1983e0c82467cf53182d162e1e0858a90eb051c0e64287850e3922433c3f307ca0fc463043bf86d60efa42dcdaf1bee085462d484f8f0e19fa424cab91ea50d0e0e68343199120be41782e89087088c626448d8d2e123241fc2a9223108766068dd9043a35ca143c28724ad123634d848c9023038c13947f7a10e3d4c18047cb862e01f23d0c7a11226372c14f8d168f870994557869b06911e4e4ba891b06ae25da0bfc5a5068205fc0d547378e6e24723c7cb85142e251a39bc939061e0bd449e46f3914e02744ab46e38dc6294c1bc894a8dc70dbc1b6896e8db3077461446c594d2131452e45dd8b5a1772031c82100c51a9e82089988d431c4423c850c8117022c3714613847a348a2f8d1730de5179605380a51041178e2f889ec8bb3037c2fc45cf8bee1bea2d4ca1f10ed161e4cd836b137d06d635481b482070d040814085810a248c04e886a8aef01bc4694439887232da2a8c8690e6e21ba286d26124e2216a247cb25233510ee23a847310dd10e636083e9024510d60de89fd0339104e548836f113e0d54448440f81fe06340278022879f13e4543439b89fe1b621c5c6a7119e2dc21b2c5e50bea156202dc3cd080a016c20586fe86074ac420242ef937a266c182897e85cb3cb467d84491e510b6e00988d0843310d474841099fb2143467b41038b4a1992060ce1f19a5003e818800e80bb094411f404982160424275838a801f01240ac8107001e0124081821904ae01240ac805d018223247a982f11f1e18545bd810b0a3a364210cc00f00ba08fa007c00f2202012412881590432003c3f28af68433003c0248bab00ba01240ac839b0bc1072e79e8dcd0492341202ec04902b2041c024815913da022408182a5001e01747e192ad0b6a1acc12b8439069a0d945918a9a8183320c09183e10bf5017e0f881ca801f003402f804902b2003c537820b0431003e024815900ba040c02f800f05b603047a984630f1232da16dc04900be056402e8103001e00342ca80c1043247b400884ae801f00342cb86b7001e0a9440485a50b4e244449f8bb30b9210b437f89a3130e21ac4d3868913410a960f88041010e2084257405f80920564081805f04ae3fa42b982a504160b6c46483a685b7160c586800d0b663e3c56b861520da1644977810b01f617e45be82e5047d0a967f4857302eb3d4c1d3405f84a2017a081c1bd1f75017e024815900ba017c7a390331fce3f5c88e82ef1031017e024800d02b2017402f81e102062dd4421808702e9017e02485b302b201747eb81750216017c2f08383071a196488e812715aa405c2cc4175960623cc946847902b7219c438405d8092414c0ad805d17e609447e486b7155a4504152415b80920564006805d02ea160c1288b0d02b6165c0f08219228208fc0858af484331adc96f8aad1fda0ffc215912c82eb01240ac810702e9003e35b8595001e072c31f40c18182095a0bac04902b208640ba88110092056402e800d0b2e165408583ce84330104060807f04ad05d610c85e08227160455f405d82260c0c12880491f860a9402e8f4716de4ab43f28b7b17122f0a02ec04902b2103c08982db06063f0c0838f53008a094412a914113da084400c854d0b0e4ab43f2906b00ba042c24c886d20ea05d41a3440f8092103c09283030226094412a8159054a12bc0448a98881f0c0c0898f5300920564085805f14190c0e5f98113822609447f485730aa201240898583161a3fa42b98159018212bc0448b23074d044e02481590182095c9418c1b02261d4c7a38fe70ae63f5c181821905df0ab489a41138092056452285490182095c2d992e7022615cc74e85590b5e042c083805f1fae114c2f0809320f1044e941811305de017c4e643cf87060e341198a608737042c02f4303974a1f2c12483e917ed0bbe6f58048857b117c06292bc82270c0c6f340858146028442a4049809202148cb82bd010a1adc0068113009216542cb85e30aa60e6c1778c83103220247ec85a5127e172458788e9057d0e6e1288c8285df0214024800d0bc6165c2ca82bd022610ec2a98ba7190623cc181879305c7269c23c886a857b0af43e18084857b021435b800d009216542cb85e30aa617cc1ff85c905790ac692782b118fa0f9c62e42b187ea0fa477b40858226) (ReplayFast.packedGroup 6 0x2c244417f8d2a05fa47dc3af11f502fe05f92ca8df3064c37c47c383be27f21a4c7c30691212619d8b0e88cb00ec232440f8082103a183c1ef109103c618380f088331604181408d883e023420c437786ee267c4c1836912550f2e25c84b70b0a0f2a5afc1e1172d28c622981c8939f2fb41f38be690a3214479d49c9805600d45f445619392371c2b08dae9393158c2b78ef086af0d5c23c8a3092ef356c4bb8d4507da0fac5af497792ee27245f88d5b07e6354a4bbc97717e200fc6af80791aa6015c4e7497792ee357a5afcbf11392357a4f5c483001d273e1ed8d48939310446a28d5307ca356a4bbc3f51aa513b61e084ec87330e64007487b90f611bc23c89ea9203070c0de819c85ef13fc17b48cd9a1e2df41e54293920213ec1494865a5860c6418d88cd12ee0bac432883112fd25ee0f0815702b225ec6b7419ba3362b8c0cd410f821e27244ee8355139d27261b1836f13911cde39b89e4906b07840839101106a055c5a6c63112fb003429f4835a202041c0068835172a056241ad101020e071c0f08bc11fc6095c880800d046620d24bdc00d007617948e344f592f626fc27a89a692f713bc6b0411581ba0452484c2c712110f3628d83cc92eb25d41248247195125d66fa8245196110a614881a0843310a474c8219199d1ac64bd89790d62219423a8f2909f613bc4c1897d16820dfc4bb882912e91ac635881a1099625ee0f1897e8d6325e4358898310ca11d47ff897f099a12fc466897b03c2041c3b0897705d63202358d0550d6225fc26684bf0bd623344bd81e1020e4b443ae91b709452d2634b82d310710c3e356830f223d12c60de81c709612cfe41291c30561123624684b49673006400482310e8d2cb602a807894af0bac00743d187a239b473283f11cd10f461e88c3914ae39921e8cb2d07a22cfc5db91e500761142596c3d11cca2cb461c8bb716712cb66c68b2d1caa15cc5768cc7049239ba59fce65236e2ce21e8ce5907a2395472c841118720f7473243d187a2399259cce5507ca39a2596c3ed1cd1295e1f98e6884c7295c7ca40d781ae014400382630326130a592c03b23b623c43b785d695d72bac0cc8b21829a051c2f1437796420ddc1b889769643246c1b58920963f1a5c4684b1d931a005c4c74b1380de21aa527c00d0016004c8738b9692cb19647ae4811949e068a20dcfaf0836067231dc8470c7512c601e8156879b2594408405b801a16cc2b985810bd215642d184b1079a016c86d4afd801a18c4610853f07092bee341907925912bde48580fb20752bd67b990d118c52bbe08d84c71bd12ba61758ac695b3075403784d10d5a0c4496a900288b702ec7a1845b0d992b5e032800e95a30f447474acba0f2100247dcc8911f5176e37a87870bb6431c2dc8e5a958f01f40074abf8886115a227c485089e14dc34d8d4695731004169869c851b0a348e049c38566270a4a4c00b002601e21a5c057069513de27b89488d4f1a9c4c24aad84a2151a552c0450771212e4258c331cc20fbc728497192e2427465349719a72336c0c18ecc877315cc1dc494d9a9e3ce41508dc686f325c452a837912992a6e54183f7024528a6168833f039924de76a8ecd07ee3142081c51b0206100243ac18f10e91cde82889d0811f023c656823689c71cdc3d440918122138c514456799be1fda1a2ca29068a123a0aec56702b9229e0f780610045214671c823d1b95210e1258bf889c7138c20f433f811e0cfc8828cc88d0b3b144218da084d31a14134437386e6229a280c8510a0224da428c9e910a22792425c84b186e0f9c618484b87ea0fa4729427f909609fa54cca83153232da2fdc5fb19060f4c3604a9987b60f9c6718ee5048638824fdc637094525c61b7836d12e124de49b84fd13f5139685d8cf7046e197c272426984d21562548c24b19452a2e11f82510fd92a0e5898cb494c7346c7808d8a943b371c79b823d1c69264e092815492e7061484d84c51506460453d49638996456c2798962827305ac7238139160d0b861708c1492df3a7c1698aa692cf16cc2d142e185c23ea244cc899113613c444f493386aa0dbc4c9490d958e243245cc23d1c31122600c848918491836836860c914f32bc5c74863993e340c1508c8c822b063c08a46678cce0c9242bc4ff09fa22aa32ec86110ba13ec43145878b0e25fa297c83710ae24aa0e4c65d0392255c4b784f512cd027e04f88b91266229a04fc52f013d24ce27a88c08a0313ec280893290af13f44df452f89f613bc45e42258436371a10fc52f043e31dc1108c00843f089410f8dc684f7215c28d827a811b023423148358b2e20d2001c4310005224624692248cbb19744484409801a10224b6c6a925b125a62b88972906b1adc41a42638372098a48acd6d251906160c2896d12e213c44b448578522474413d437597aa088c67f435b8012459a087c36706b60dd450e40ff821e03fc01143cfa30648a20c2c3cf09fe13cc5454181830a0602419cf2117050d0e0bf840085fb3334180429f818a0d0a14cc0a110ad0a4e277891485230a7c17e82910532344a148c2930522347214fca631066367414f8d10950f3fc429c4621a4d249ac30f86211e7127f60ee921485fb0a5414782971a7909be18782fd1105038e071826e912346f44fe43579dd2442c448835710c5))) (q (ReplayFast.packedGroup 6 0x33497d86b70c7e44442e1884715aa165c253840701a210043c781e50cb6255c0e4813e8df318243f792190d6e255c20087a92426072442692cc8d8b48644ab4693837234a2348c00d1122160450642098afa082233cc535064d19be3b887770e421b4c3a6832e81a300340938fad0866055c02b88f101a1197627d89b68c53196c16d45f5838e3dbc12b45f183560b022eec00d181d17168888b61001d16fe2df8bd507b22f4a2dfc3f307c233c228ad26f02220ad424f451397be2f1c1238bce8a230a9c40544af9f2a0f347f08051095d143e00686ff16f2122448e4185918e13440c2450995a64882283cf291e5a370c79785038ad225ac33485f08953297c362448f8802196c583447fa3ee18a206bc4b5121502ae05580d688fb00ac754442f98f619a463c42f789520bdc45e84f311810f4e32e8857085e23021b4cacf1e590d760bd85d685bf021c84042af94ce0e8a135c79304d624841ae898c84d70da448f41f3855e07cc135893883e717d413581f3055e346419983d305ba0b7c1698ac70ea6003c5c38a9884e7291c2658a4884d70abc1358129070509ae139826b0fca1a441ccc411001d09ce2e282af04e615d433c86770b6a17241bfc5af0b3109c68db800e83e70f4c09486770cf209c48a0918316de17141578273066607cc2b8859114d20e6456242718b8a0abc094918304e904a62e280b30cee0e0433c837f225a09d41388013025211f46608ab9001e2be403d447d81660dfc23e8cf70b8a0e04138912d102206f41e982dd04ad11f6059838106fe19e433b8ab901660f4c059837f0b8a0e0413a8271025211f4660825303e617d4562447d81660dfc89685c5070209d4005801303e62d7c7ea800e816717d405942e7802606aa059c6b312ca02cc955892c81671acc4b2912d14f233a42e281f320e202cc2f5847d1992078419382e688fb0aac173c20d05cd113e08381a319d22aec8bb8f908893259424740b181621e120dbc0b1036d100e058869287db02c43c143d38cf219dc20043cd80a63f821cfc36f0c850bfe6608388837f0f3414141ad8ae216fc2ac40b181621f320c1c58112be1012058c1830ffa0fb40584183835a18f40c141ad837e1f3a058c7ff035a02c40c187f90aea1454576839f0fba1f6c3d5914c835b06b423e80b105fe06b41f58183008206fc1f687fb0f9e1ff42c08057154201dc466800d01f50bfe24b81ac837f0bfc0df87fe873f140c05842ff8162140c0df87ff016215d417f87510e92060c57687f90a2a1f6c8a687dc85ff06fc97f847d035906fe1e987cc830f113c34b82fe83071f7422483af0ff2293c0c181ad0fce02c41cf873b0ed2061c3a581bf092e1f520dfc4490fce0e7c39c874f01621444289847f21e6034c3ac81bf04861fd20c1c7e708920ebc288850f149e1fe40c184030a0911263ff87e7016212640d687f90fba060c22485110a1e141405887650e9e4bfc281c4930fa911f605884990ffd061e288850f030e19bc284444380a6014437c40b18fa21f743fc80b10ffe110c28184038ed21cec3aa87ea81631fe43ee87d114ca1f9c05881ad080614447b985410a8615cc3fd87eb054211f421885dd0fb61f547cb84850f9a0f7c1fb87cf21aa1ff223ec6690a061dac3cb88e90f99100e211844b080502c653287e700861fe43ee87d10cd2144428784950faa2bcc23e842308621d443ed8767011202c4283440388061f6a532c7dd04921faa527c7e70ff211143ff49fd8ada27f2514c48322fd109e2138f3694074ab437d40f983c203e4527482b89064b9a30bc617159518163028cea861f076c18741d18d5a20ac0e846358c6a08fa4bec3331571209e0459078901f267400b89bc844b2c6c6c942219996089410982211bfd08961128d688fc7058c40743078fc60c1a365c6b30cae16ba330c00d0df6129c1b2464394fe11e48d2463d80ae45da136c8271fda0c6c13686cb225a190c3198159129217e2136c26d0636182c31e860b12f909b67f6826d14de00342f786610c870c6c32146618b06198422c496f906a0e12413c8271fda0abc365c60b063633aa2cfc59f0d9521d66b18a6514050d0e47b806d13290bce159825305e62e24190832710ea2a4c39a42f385662bf2168c0df05522d24514863904a20d0c24185d905e60b4455e42f38c720aa424185d90cb20aa406f8b4905e617644b7810294530aa45c48a2905520c82514c25314512e260a68326970b0d943414b838c1241fa559c44b15652dfe5c28d3b170634d45bf841117c92dfe5bf8d36970b34dc1f88d38970734dc1f28d38970314742474b7f87e634e25bdc04522c92de620c845e861f164c18748cb83c20c7a306c60d119509061208eb280e701c4039885296ef0fb47604b0f826e00a45874b759ea6095c3fb923e83a307448764b7184c63e9a1ead1e507a9285e8f28824939f01f40a8853687eb285c6a18a1707ea273a31accf7154e18d245cc2471a3509061208247117109066bc82411b3d2d1e5a38dc88c2735443098d169393272468b80291801210e5e388431815288e2b38a22887b185425340b381661a02213c43d084e10c47984b0f81aa16ec897443d887a3c6a06bcfe121ae044406b45dd854215942dc8f790e9e1e442ee49fd8dea1e1c37b8035054216e47459168887b109c21e8f1e8913) (q (ReplayFast.packedGroup 6 0xaec11a8bb90f1108d635d89ce80a720f4072910100a61264341883d01ca187424a803f001a2d9c008805700aa25845c889af138226cc1de8ebf1d7a19a475c4053976e20f40728053057620f4072917d0dee2e443c44053807e20f407282c30aea124c11a807900a601545c88295223a3f6c03e429596fe3b446d183db1d9625c493e8294846b00344b0801104690aee75a8ec507be3b0211ac00d21320f2c25a848d03761a6c8388b45046a0aea37bd21900f90a5614a920a8c23184437f4429801a3f5c04381930046094c06d42c38586187432084288db7336c2088cd707ca33621bcc37909961b8a362c8e30d8a2c5c6eb46c5848e2a4225dcb7f11723572068c12701a212ea32ec159001a35bc01d89e28c23317c57c40e181c2206a07dc95d01f517fe180923e84eb006459c827485330a6403645f58f86073c4a545dda1a2003a2e5c3db241a18441f88e888a930bf412887f687b72b5c62085c31d423a542a483db1d0e2edc74745c395ae31042a484111d0d15265818ad718823a5401d91e515a1004e00992de8a773da42c18195961a2b1a0c7c18f032a0732142c351050a0b040d0450f8072268201bc037006a475a283c0731626235227ac1e1020e1d7226ac1271f61132648784bf123110d697692f0880f43744b540fd81fa06721eec389047d0cde27a89a50cba26ea148c401066e17e20dfc279037e0a42056c19701590bd62698f9684df228c23c8a5c84c32ac4193415b82b609bc17a420fa28a28c207bc0431565016602c80f5962a010c22f86ff08323f7400680f680b3016413080f50ae63fa4021820f026d0986072800e80b3039402c83ff13d5016696180590f1215cc7b992c300b2003407a84230906200c1598595093e120c2e5831d063215642cd8b750bea4b1447785071a9503d602c85731ee6010c07a8789258609842cc40f58d06039402c80f504f20f747618ec71b423134334802b1d261bd43c390311d8214e426589be87bb039434180590ae63dcc021800d04c216644f58b9305c324cc8e242618b66160c2d78137014a044453c8c2d04ad04ae76386691d8503de095891c80b3104400782e10ae6010c8ed80f707ba01640cb914081ef010c07b8137a30601fc3a340f785c2104409b8fa90566272407a804304f205f4107861904c2184c3a387c101a619a454380f6841f0dec2d982b3082215cc2cc92e70b5e466c10742e1826e10442b98f73080e029408882c1086a0b8461682610b32116e2bf8590886b15cc2c18fe9059e1bf431c863100262bfc2ee4407808615cc922914100fe020c12b83dd9fd20c6496f4137826e0444208804307320acc03f813507e6235a09bc399026e0c6407a82610b2a4b0c006863108222c540218c210a1e2dd43c083dd128a2b3c11e86691c750f761f98acf07b22cba130c087185a120a09bc5730b3215fc13085730b3215fc2a483991fd2104402190310b22083c09b8134841f0a9c7de825720760c9209bc49f04ae083c97480bd15ed03d6208800f026e03d41f983dd080e3f74788440781ea101c58a8043258618c42878788880f04dc07a8b1507e60f746e98f11042a2c8c7034261997e164209bc411026e321c606823d048e30bc62b808704a2200c0f885731ee6010c203826110764912203c2a7001d098615f84831056266209bcb15021604dc1308c87181a08f41238c2f2312315a130cb15021604dc07a826107e6374a130c261080e0fcc7a04407848e0fcc76942618566003a07acb1504f23c7479d8f351b9603d424a8f2709aa21441238ec904a20ab41598e0307a23a6c1638260826f010c0728a0b00ed03d62038b151e3a3cd44bb80f50822056456340f59b9600d479d856904f210441538c7b07a203d40fd8851042a094470140f581aa1bbc37b874f0db6454407a81371e4d101e79d8dcb048e3b221c8cf5f0e1e14ec83e4137892a25dc09b8f2e869b0e4c1c7839113fd0b6e16d82108623070c21a42fb8622084c6c48daf1b960bec68b43119bbe37dc68f82fb1c050bd6438889d05ea222a17cc3332336154c12982751992002c635402d806600b401c8bc6846b154c0e081c7103a177c11a834c83af3ccc3358f3482630bac09881c98bd623620c4c00d184504c600d802082331acc7cd40cd8236075403782f880db0334098885d031223140ea811912a61324491806d206a1b8439790ed128d06260668189124604644a985ff10ba0c3c4a341898232254c06684c10d8904c64a38d6b01990466066894702320c440e488c48233033408c89570996251c416885c823303344a386ad023224ec30a81310c32486446284d103ae0c441ce872f0e561b8438187210d762174037907b035e100432389230b26089c0fe8ae516d609644a0878f065904660668119118a2174491813d0d89046606681190d5a251a08cc0cd10ba04642c98922819b101c42e8947019a0624175882c831303344a3885d080e25643f78479105a49d43c781890a7e248c30582f5127506262038947019a217423c927506a225641b7836712b6062449840cd928e116c2038959099a12fc46280cd12a5116e4a3885d080e25641758479106212fc46286f912a5101e818895685f311bc22d41c985d62174066895924320be41828957127624c423c84cb0c2a2abc3c79274819b217400681270c12) (ReplayFast.packedGroup 6 0x3bc088810710f20efc07440ad801a03fc05681a1027d02b60b7800d08c6030c0de81c714f2002c05690768343003407f85810b0a23240db85cb0b8a09ea061c463037a030c0ce8465001d04fe86a800e81ff05bc1e184852362139c34d8695082e12f407f83c10cb62a5c24f41058a3e09bc29385250a3e119c1e9809f11260bac1ce872f0dc221ac57780e9168204141bd8129862e159a082c5270a4a147c04f88ab11260bac1ce872f0eb61b842908879070a42ec23d848504de2bbc30183b101d2221418d88a8813f147c0828479013d041628f84670d66421c23082fd0a9243fc464843d0fca3e5c20f83070ae623c421c401b827e006c4ce40b98db21e640d88b9d0ee5006e00d851f020a27344e080b912510416438801b125204144d4847709fa2d544ce410590e2006c494809d020a26e43f1899c820b21c400d8929013a04144d78fa10da61cc435986570d020d4480c899c820b21c400d8929013a26743f1901d1371006e438847910e209b44ce81df003627044b6836f0e662ef482886d5135213c44dc800f08120682059c2370caa100200dc99d003620a493a899106a204a200dc51f10e2006c4dc899d24ee02cc27781051351006e4ce81df10e204641a8901920a21ccc00d86d51352003c81281a180ca3d0c4d7401b8a3e13f4277892913723d544ce801b03420d9c88e927484db147c175887104da26a423b899d101e32043d489c109de26e40b790591eaa2cec083902316da3f1c3be426d90e2041417588dd133a21c4418813fa06226f2082c99d100a048408381e102ae0bac41d806508f21abc3ec89af21124aca059c9bd0d5e21c40ee813f04e214b43d487770da602cc4d78fa1012a09b41a881290262068c4c8810506a60682059c2eb06a20db4494868302522ba483880b31fd6159a138c47910e109b61b68928827f26f409f8870817321c41b8813e80cf019c05c9002849b078c03641299f9a04a408641d98cc61722074c0e90a0e0764429826d120611e447b86af01d21f7c0db82eb0ce620b43d487d9120a23fc47e86b725a218242f78493233213b4126426d8d7616d4074d03111ee240c13880e904d909c647b890310a624146b18672849b0a4c14a909281d31824305863101d20932136c85308f216542cb86b70fbe11c4200853f120e196c47a829306b1076603e81d9220224120eccc6d0776235442987431552240a0dbc00f08222aa4138826d030206dc5b792ad0fca0a644d489a703b218848358493134609fc2608f28853309b410f8a75044109fe4d389ab066e13fc8d7806c84db40c4136427b90ea23e2136c4670302118c0618b67001d06de1cc81b6849b1b1c2e141b78c8215d42ee41ab864e0c840f2899283032edc0074147834606020a2d03b04ad047e04392448213144c4218249048a315207dc019010e1d1a051cb471686091c70d4099a0c2096402f89cb215207f4083800d0d66026405181db06aa0e54399872b0e5a1c8438580fb06222ec412b89f50456194207dc1fd023e12941c982c5012a042405a8257010e03ec4018a8f0c2d042636a81b7018e0cac10a824c81f741c453c844904ad026682a8098814749244ec4099931e48ec4bf405f8bee04441c082c0806b00ec16f8443085100be2d28482805b00bc016841113f500be03e802d15f209b47f1825700fa09b42cb89490d6e00bc41c925d005a10442ca800d00be0b0c1858bb316c2169c64e845f085a0aec13f89df13ca278443c8689138900be03e826d006a00b457c89490b2a1adc017805f109206ac15f402f805e01f201ac03500fa00b434984110b2e165435b810924ba1184228807788ce2d5a01ac07d005a2be4017c26d1fc6095a016c07d02960514861814f005a18142cb800d0d6e0c2c03e803d00f201548f28145258a052c26188f112921044083802f006a1b7c472817a806b478c4f8402f80fa053c013802d020e00f403c805514de1adc1ff827b0cfa0dcc92e8501005e4acc233402f8db60a640518736805b00f403c807d0296130c2cb85950d6e18b401685531012168c5738107002900b62ca86b7001a06b2013c41108a900060178035005a12640004025828e05340e64001a58600d4016802f0002009430c8495004e00ac0188be117b22f5c5ea8bdb0b72148403b83b90ae6108c2df858123e619a48b587910f2e1d3c3b584810a1608f425284c702fa2f2c0f888b309920edc1c686a1179d01de018802b17b20fc45ee4027806a009c6008c0500ee0fc46044077806a00b49618027180225142c08573181a003401a8c01178e00b40178c07087e30142908495180616e430c8c0b0cd245ac459879711821dac04c850a804f009c64f83f3194100b60168bd117f6009c64d4057828a0f3201ac02f004a003401a80c318be01da01ac00d08c6015c1a5807701f61842017c61d079600d431f802e879723ec1e58411178900d647d83cb178a104401a8031192218fe1f881d28c3b323c01a8794805f346c0178ca28797322464d802f1a2907462fe8b6f0b1a0742044cb25001e0f2c044917b0c3a4ab45b78661056a0e3415a85b50d6e1df48c2461da02218dc00743cb81ee02248bd84a28303060403642c388023f2402f863e8577117c23340078022001c3b791db09850a5632d91b0846b092466e405380a62edc41e80e514ea)))) (q (q (ReplayFast.packedGroup 6 0x226c50385930c02001411387070e021c1436a87150f46032c93d862708fe025412c85d10702179c419400581ca078c18b8039140e18044cd85931432226c04c82eb020e07840fe800504ba04740678257024204a2002c1e300720c5c503899b103e208c50c889b000a025c0fe8099027a08040fe82eb01ca164c07e80990162180413c810703c605f409981550b3643d437681650dba022c079847f070212ea0aac23711e2151a09ec31d25ce08dc47892388253026472e4121854e177c2a9819a812f078c01c8317140e266c07285931432226c04c831d05d6041c0f085b704be025c2ef8e6725ce08dc4788c32812f031404b400583c600e418b8a07133607f4175889b01ca164c07e809901622864083830104ae001404bc097148103f604d81f70196312c11440cf8e361c5436a879b019611fc04a838110cd02c62c981f904521c1c38287290f460fec2b58626812f02ec12f864d012e02c406580cf012a06a443391b306a21c5a058c6d10d9a1c0c3908229065a08e41984097835e069c8d990e11e8500160f1803903fa0c5c503899b0602290407286010b26208c50c834d01320bac002816502ce43d4525864f0b622db48fb80b0800b078c01c899b062e281c50c81fd04ae03942c98099060229043a0834d0009022e3d287a70f3e1ca436a870907f2032c1148097048a0eb43278128800b070c0f18317140e266c17587f123ee0014529403981ca026418b82eb0d5603f4434888d11061f242c98601239647ac3d2879b0f4e06a40d387290e2a1c8438491b3059a0fec1fc811d0452097c0fe82010ade00e41dd822d057a22541de8897024e022c12b8107038629e43f8835120be227a045c3af01320c7413c810703c205f4099808b046e443c97386d701e6350207ec6ab209603f409e8567140903f62b3899681cb026418b831d05d6041c0f1801b01ca294444e8a0900e211e409086d301fa1ddc0fe90ab0d4609a41c087f120e229e40b580b304ad0486528889d03be3d0c2b38a4281fb078c528889d0da21b4c38c877721561a1c13482c904b2017a072c0e501fa159c45840fd917e11bc0af40e580360bac00b81ff117d026618b831d05d6041c0f080e5024201940a48949003a026407e84cb03be055450d862b1f1209dc399805f04561de451990b11455055618e81df03c2041c00e894900ca0c5c0aa889d0c5609dc02f8a5506c6192c1158a4d21623ee43bb866f0da6090c0654155820e0c5c0f087bd003a252418e82eb0f520554315827700be230c27888bb045705bc26a415585d63e2439587210e661b541aa831d020e019423580cb012a068c5d88381016a095c11581550ca2422a07ec10703c200740f180fd003622fc52881ff945e076c1aa83950e661b542a7815f8ace29da07ec10703c2019400e80990f7a12941a6894903c603f44cd8a19140e164c315827700be47dc529800502be059c26a8a4a800b192c1b181e3103e208c44d817d000a08a438387010daa1c84065832f012a08ac12b81c320450016325836302521c0c002822682531b44392901f019500160ff81f703f2192c1b186010e321e7c31185d3023a08b419787270e421c8c36a87450f5a100c06580a1012e092400290f50cea1d5c3b685a10a0a120426d411d84ba04748d940fd820e0784032801d01321ef435681e1020e00744a4806503c618ac13b805f01fa0b844df886f15ba263c5dd8d250fb21cac0d889ad0e420cbc115830081fb017c35688f1003a0194006859302521f4c4448413111e23043008bbb0c961cbc3958ee70e061e7c390825d04be08a4113862303f207dc2e882c1164a08b4197815f098603f20aac0b5036209ba094c6ad03b615e43ec90ed016a06c439787330e56073438186d50e4205bc11480cb04760914511832f0ca2192c544409984f2078c0f0911d02aa04a404c8593098a09045238a250e5e1ccc395857906aa1c0c36a8721016a08a406581cd047605bc3288a7a8133078c5408a51142a28bc0ed8355072a1cbc399872b0e321b5439080992152033c54681fd016a06c4325826f9c8a095a0aac4bf099609cc5088a2703be22dc7c4835508d61ccc05a81b103661de40e6867102de096453e805f13e5048608381e303c200343ae81551f8a447409084a904de12fc265827319021fc4542426f825201c405080cb0da21b4c38c873104822a045288a1503b6201c8308395151a09642fb82848483131452381db21d9039618e810703c6078400680e50eba055409084a908ea11cc094c8bf098a22d2072c3e5063a0c5c08381e303c2052400e88f10252119c13780e525ce08dc22a8b25048109be0f1878908ce23c44a483f107b20f943f2826f04e22d9c5db803f00a236f43a38cf71e2a091c22982ff176909c64128db3167e18f42a58cab046e08ec712426f94ea3d4c41240e38a32038a0efc1df03ba2272136c98b0a3909a63578bfc83e71a7c00741bd8d662e02066c4c7019902462d1809081f7002407d41b983e62b020b9c03908f903fe0e180fe803f007c2444029805205ca0d0ce9d15e904e60b78138820b003413440ff83720cfa077c83905ba0a42061c02d1fd102b621d82e2813f027c28f8467015a195c6d286fb082a00341b286cb0fc902b623c8473013e147c1e9800d08ce149429088ab112603fc1378105015a) (q (ReplayFast.packedGroup 6 0xee400585f9130d06a621683a7029e051a05ec00d18421acc22a857306fe19642298cf70cae3f749738257210e02f421041a786fa04320d2c54d0aa615145308a44833729a40d2419985521762098c94f0261064e26484cd09c106360f481ed1b11059e6818a9f193d05960358b21079d057e42a886f09fe21ca0aac5f9177e006483c825682a700b4007409b801a026a09ec42f18e904e60d68633202104c66268ec507ee2fd2094c19d2052068a093cf91020e33a2090c03b20d6325a08ec2c707223d8a08bc06b1fad02e627f80b881fb10ac4f540f9829a079a079c2632101039602789ec819f034488e40cb8436006a061c641003502d604782510fd20e0c19e85b315fa2aac1904099a532372204bc3350049023e16785cd1451017e49f821c8073026401c86b3011e04c402f809720e2068c9378f4b0a3a176405a831f0bc102d606182e8812f026401c808f00be025c0e480b5026241542238499092606048d384b716762ea205ac00d0392017c1888131084602d43f286b30846111c7ee82191316118c6594097813200e41c0808f001a032a02fc00d0846017c1c080970197026c1934097832e07ca02fd0e720e206f464a809721ce41c40de805f026229e412b80c3063e0e2a061c4a7001a08345c2405f8d6641c420086530a3a017c0888d7104ee29e41678256811f026401c86b30846041c0f080f90752023c02f83810fe249bc28d827702d63e9c361408f8132108c227809903c2041c01c86b3084602d404780cb21fe106c0628301019e408c72385430caa2a3c09c8aab0416054c2678b6701862a62067cf971982152c58640cb813200e421180cb1b52041c006809b0ef9032e04c810718c6003418880cb019e095a065d02308462bc42a190d10859023e0f0810707521acc00684230eba1d845b89023062205ac06580cf0d16095c190808f15f5033e53a842c8197391c87f843d19c902d682c8119070202d408386e91f8e2e6c3be40b582320e047aa90550262195c13083db17362cea04bc06b001d00e606584fb0132108c067833710de266c0728111007202d404b836f11b603f44cd86a901e503f608b811b170626c2079c5f31336236c0379049090e23ba05acae9012f17cc3748d7700b2440201cc09901ca044406780cb09f600e4186891503c224d201cc0cb09f6033c00d80f3013203940888423066e05bc4cd886f01fa02d408e81e1012e1cd400e8038823b006c4cd8ad911b503f64cd906f10dd03ce067843a81cb026406584fb019e108c19b899b0d5221bc0ed897f0b0e0394346864715ba46bc8d8847b01e6006c88e8a9c81e726c44cd886f106a4aec46d872f02361d6c47784aa81cb033c06584fb0b0e0264211833713361aa41c7886f03b6003421d80e501e64aec39583ed0bfa16b40da85d10d6e122c200865f0c7503ce06580cf09f6161c4bf899b10de076c07940e5819e032c27d858712fe108c19b899b10de076c07280f397160bbc2d6877a81cb13ec4bf886f0b5a1adc347899b0d52076c95d81b50e5e1cac38c872101421c3482e8297051606c40d982cb065a26240ec898e819f078c04c40cb8132078c04c8423066e21cc4df8477133e032c57480cf11be13344df40cf83ba1abc93c40cb937e2d041a88b11045612fc4da4099813240c429740998196026443f88d30d66266c32b8b9b0b9e1bec00d82ef080217440e840cb813221fc4934099971a13f442a84771736006c32b903d0b9e0d4448d8b991241025e90c86190996447404b88d3106e121426a89bf1ed60bc40e184e504ad025e90c8619223a049c2658f91019e132c437843b00ca032c36987310c32447409381e1020e055c17584230132113c6d4897f06a22eec04b40cf814221ba05bc60b0be60c6485b40b18086047c539834e813717ac37d884d1405025e0f1889b020e318c1e4806513360bac06581f50da2164c509408b820e1df2038c38304da0e32035c1070222013c880832680cf04ac764404f820e01f40278111020e06641938637001a06245ca810f1695013e0838111063e00340c681930082103c0278083010e1a6412b4017802e3cbc6e1829d1d8100ae3c481f510f5005e91c8dc31d8231cc7948f2f1e4600ac3364005820e078400e8099062e0bac0f180e5000a1ab4035808b0e5e1e7c033801710de22242c987c480cf1ab4045872f0f3e01c43e2859300cd022e7c4839706aa223a038c88908da159c443406b800a039404c831705d6078c416803900d6159c507406b8c020c3c033c5670f1100e60ed90ed0e5e1e7c38c875b105a1ab40f18067007218043e2830f0b1e2c74400811d00d601941f1904109ea26c2035c60103b643b439986d50e5e1c642bc80cb036602dc04d8205059900e60ed90ed0e561c8439986d50e5e1c0c4168a0113120d542c98071061e15e411480cb0d1a4082002c0e501320c5c17581e300720014035898500e2220a035c1e30072041c300808b10d2226c44687c90b2601ac35591eb239606a40d387a50f361e743bc87150e421c2c294811d059a46cc0fe821504be025c209889f1132192c5d8832f012a08b42d5824e812f041c1c086b30fe241c453c81a3068a095a045c60100ca078c038899b0d5642ac7f2877507c61d6c27a86a68073159c321400581ca026418b82eb020e078c0f080391336) (ReplayFast.packedGroup 6 0x1e5988e23006a34fc16f817d010e00ec025856103e236bc00380d30045050e89e88d08097012c0a18b311c46003c03e802d164a0b7c01a897a8287012c5988e2303e236bc0178ef3172a466c03ac24919cd012e0a181471d0a01d40a4804a80eb005477a8b311c4636bc1508a2105a234fa025c04b02863bb40a38e851662388c2d9807500fa4b9c0a8853504a608dc1908b0b10d905262d9804b1662388c00a81431dda051c742807500fa4b9c0a881490a6a094c11b81cd0a32069c57883791d59051e5988e231b5e084c1288df68287006c00a8ef5028e012c7798daf0286091c75641439662388c03a8eed1b5e005477a856d05e601f412990791a7e04cc516896b054227f486585911dd603542e38b351ca1012e6d78c5b1de6005477a8b311c4605640a18df7001e012c1238ead05e634fc4b586ef1ebe1c3c10182c506420c941538e51051a002c0028a9482872cc40a141599662388c128885a828f3a1430f8eec81a7034c7bb414384a2388a0a0c57710d1025604a8cb716ae04f403e81510292053c1298a2d104e0ce45788cf70a8605042da848306fd05063598385056a114c409413d980204d61248c78821b1adc5a685b481970f6c32086211e56032c6fd40ef805e08da076c06b245103466268c01048e31e205ec13d050e10d2055c00d008a125461284b91e960d6a048cc791802092411e91f117a901ee003807a80ef0f841f98e8c802b00540318ac6802b003403180bd002a056401d807911e2278c8a04015817a010424c800d00c615c42d980150b32003c03b837f0b0202ac4a488f10d960abc2264015820e1164048917700ae052c0288015039902f60318571017a16042cc802d02b218b4319800d0966125c2d192fb060502f6031800f005a018c2b880d711e2104405e800d25ce283490c80d081af4acc258846281a34b9c22a841d085a12a447940bd80c6024420880bd15f2118c90c845508cd02f6016800b00ed0246031800e80ef15c4085814080c702f431b85711fd2024490c80d701a20adc15582b504f204cc031807716fe392c7688da301aa15a412490cb19b603cc94d40778a2e206453880f30dc611e491c4063812248642b880bd0c6e4b9c348911d0b3215fc5228fe901ae01dc06882b7056a16440768063093a113426e849112e625244ed4063812248642b880bd0c6e4b9c348911d0b3216047f480d700ee034415b82ab056a104424983b51f8a40ec03189da81db48641bc406380c605dc4b94063801a018c41080ec80ef034415a8091089e024490c80d1056a18dc2b885990b0202bc843807681af024400280d0817b17dc06840918c6e15c42cc80910b0201f41d34091817a034415586370ae216642c0807d0d920244084863508a6141a048c5710c6e024436485990b0215fc08f90310926035c09a40bd80fa1b2421180ef217a02f2077c091084602bc21b40d18c6e15c42cc800b1971024639f86370ae23fa415b82b519d225a201bc0371a29004e0f7858318421662005c00b0b06004c0d490108027002c2c1809104aa004c7b481948123002c006884d13d645f401640138d06002c06880130d6602bc2c18fe90ae60244044846081231b7c0a1867a8027002c7f4857308aa02440e6801300ba002a009c00b0d660344048801304a20e0c07784010cae04347a98b2320622c1c0f388f1062e003a086cfe90ae617ea077c00b1fd215cc12880ef0c2a23242fd40ef9fd215cc7f1817480271acc32c851d034e0434128834f05ba004c07740918d66002c7f48573028e043419c8090828f1acc0058fe90ae64b9c5718091828e421c23087f7119218540484147a5de17ea068c00b0b06026c9738fe9202209542b982510a7603440a381e1039a11547238b230bf5051e2b9807d087103466608682811b17c4190400b81a2003c3598189080202340a380d100161a0c4018aeb028906260a3898a811b051c068800b011a06220ccc5810bfe095a0c4c6b30cf6262c3418803001e095c55b8324828f034400586b3011a4b9c0068571035a04e41bf86cb0afe1604818865916a20e9c5a591b501ea17dc24984b5028e242c1238368828f40c4006883b04d6250c0a3923910f6190c23c8858828f258c1d540d180161acc04692e7001a23c4208803b256603442b8813906fe1b2c1d1844d1f4d03465928682811b002c0d4808d164a0622046c00d109a27aa005c00d0016213401689ea8017051c0468573001606b424d400b80160234563800d034a051c0d68573001e252435986df092219ec34d80d10296128a046c00b033216642c081470d660dfc32b865925ce06b4005808d0b32160481882bb035e06dc552841105ca05649419208835f003c2518ac711e2252401e814b020e0d720d6c6b30ae206a433b837e828f002c35986830ae206a4973901106fe066436585810cb20234808858120620aec0d68437158e2eb40a381070f1d06b681890110b024b9c2b8800d036e104424982e52506123488e41a9801a213422c419987321152005c1a900161a0a05ec81919de0422005c1a9017a003461081a50d6609b433d898b0cae002c251819905662342005d2e7154a0ee42b98fdd093e002c248862516a506a605e800d18424b9c3598571035a0dfc36585810cb219dc04685f725ce00340d685810ae2117c33c84670352))) (q (q (ReplayFast.packedGroup 6 0x43a03bc2311595013e269922b073613cc49540458cca040c19d82c0802f006c26892308007000400380290006126400b804d0255005e0018499009a3b22001c01709321a0c0018e751d823b2430f8044800712640018f3b048e372a001c003002e023c027841101a2024430c861f1fba01da048c4990d06011624a801b20620112047c0170932163430d80c28103028c08b8b56809f371c1238f36802f40c400b801b09321a0c02780032412041c08584cb1879013e00d8ec114d64474904857325ce1a4200bd031010212640a78495255e013c00b8ec91d8e3b0c334804480d3014c098404f80060114026c9c703ad01164df84cd097e237c97d89b4800702446e14001800e00a40008499000601141cc80c2808b1864022404b95e232da001c00304a22bac94e4013827a2f52001c0130006186424a82f124324472022c1650c41004e24c801300060e643104013800618645ae40038006006c24a92c305e223ba001c01b0932000c8a984110c81000e0078499020e0acc1c6898b233215cc00940018052001c0018001008a0f7c1fb8db9176e3002000c0450096186c1fb849900022bac0a7813517a9000600080c280971264022804b07ee31ea025c499008a0f7c5db8f0a808b000450e918916b100c62ae8dc88007001c00184991e5d000e0038029008a012c0c684950ba200047958dfb1cba370c796887d0abe15ec79183a50b763ca433480030cfe156c78b879100621d3c3bf8cfb21e6166c22582f480970acc24a800101be3cac6fd8dc31e463cb40f5857b00962cdc7948cfb00063c5c12191031c61012e2bd81eb1e5a125479181071e52000c78b900f12a1011600380290ba2032c000c04504f20acc15c82ad00b210440008dfb07b631cc7978e5d1b863d84163822f01b212547914001882201340278fdd0c3212540c1800100d201c46c98d691b12370409d804a80e315b42ed81fa80d330fc6098c3318022424638404f809e30fc6098c3318ce30045ea82c70062081c37890d8809f013c7b08b5100d20f846fc40698ada07ec37a871f0f0e01a409d83e121e2395a034c56d218e390a027c61f00ee30fa026c4111d3631ec70183d1009a18647ee83e11e15013609d80710239012e163861f050201a438e8314808b0e64031800d009e025c055810703c60c7c572886511de21f2014c00700520134047804b008a003404c80ab8566013c3188b950aaa0e1a04cc04d011e011402780970c620acc083831f05d2071c1798256812f18c415980df0291013e159804f01be2d240a4404f85660c9c08388d10d2e1a6c67a838c808b023c2b98fe9011e01347b4858303de0acc03185730c7218c412a8251012e063c022814d13ce287a022c045022a2b6c4f38386809700a4003808f0ae60134025804f020e05340b2831b0b0600342418b950cb60b6a027c08f001a013402785830ae63fa4088863106324b0c5ca859125be079c314404f811e01347b480630ae6104402284950d060bc402780991fd24b0c05e81928133370c7608091848e3cb2027c0df059e45943db88cb01c5012e0148007011e013403184111f52305491c8091009619ac04c8683009e2dec14388ed206231fa027c0630d06013c0f18193064602aa04cc08f009a018c3418091011e104460a810706e50246026808f00c601645ab408f809a053c02689f7011e1a141288aeb013202440ac824306e9025e15982cf107e095404b408f93ee0d44040c251014501361cc821f008a0132038c0d9092a3c9a014c007005210440388dc7176e01d66dc83df1b8501c653a8411102a091c1248053164a1efa026cb2d044100a600380d3000e01c40c480291b82013403a8d17139216cc57e80b30336364203ac189009a00546d0808100ea028a040c683021d01d66008189005237040268dc9002a372c6d0866b0f42159403a80eb06822d242c8404d8312005468b89c900b22d5c13c8dc9002a372c2b28c01054e362459580d5009a18646e190cd0f6101361538d8901aa063400a8059193e09e46e48dcb0aca30047ee8db9074201341218d7d04a235a42be80810dae1ec46e14029831200546e58c011a2e023c0148fdd167900a66e485650c3200a46e140b39b1200546e58321064e0b1409987ba811f062400a8dcb0b720e946e4856504f246a43d0808f1ad207ac0ca82c505a616cc0a48afd14d200647ee8385016636e46be857d0b3e08220cac3210b9a120a0c4c9f704aa094400680a3196e010c8ed92ad22021f945648cc105aa3dbc5b283250a8202940d0407180e227dc1288159047a02468138f3680e3001c0388189032a024424141958f6a3ea20c4c00700e20054006818882ab146c153833302aa25f2040c0d50b76020435e41899f5208f41248247182a1ecc594817780b2010c043832718d62282048cfa9048e3054124907910062c9c0484175859e0b9c37e40718a760954128807082cb15cc7f440b58a76095402c8cc1016901c600a8cb701460164660807082b338d41118c26829316cc14841479a2e085468f40d38732087a03acdc31a2e2c3c6c4404b9226372a003cb311c46012c00382511979001e6d78ef300ea2cc47118daf000e09e40698ead05f23944144827d1a7e2bac74240d384f236bc147829b1d0a059469f4007800e012c1584007800e3ab46d782471de5) (ReplayFast.packedGroup 6 0x1f437b813f0a962bc42238f6509520f6a019cba100f900c637b90870021006e37b8011002e00ec9594017805a4402008c4670001002636083e71505001e006802f108d000600080110066002479b8dc7048e3b145758a1d0b6a4404018894d1e72005c0038d4f04a2094c01482a71cc2006c06c402984a200a2018c251056a00a617c8b1e802f0044000803300123cdc6e382471d8a2bac6a78a1d0ad20ebc07b811f00523cc42138f1b02fa16742818f39002e124c9058f24802300240198015006a02043d08011075e016401486830062260a008c03500222b346d88007048e2ddc6264011806a028c004803308222dc4079803b010e00341298010806b0024592803300122bac00a89c9006a21443098049016a3da42c18255000e05746609141015e084437e8423058a3e9439c870f0e7a383c731823d1b1101260248033006a095c0048aeb002a001c02c8afd20760c9a024c035075e066471440358066002400a8aeb1006120c01a8015094500d6006817680670124019800f164a32da019c049001a003c004803b006600d4043882118d6055a024c04915d2364c74c82471ce901265ab80a3010e003412982a5001e00ec4f182de806701ec0044031809a019a00dc087001a00a44fb83af00762dc4079801180fa113452d8cf68007002c3f2400180060024018801b002208f41238033000e00a407b805703fa094402586130002012202bc58d0066001c018801b048e01a42c680090066001c0218137032e476c07d801b006208f48808b2500ae07341298c2707ee096a02bc00d16ca208456340338b1a00241d780328097028c1288dec800716340048003006700cc1584003875e000a019c03b142d004e01984ae8003012c0be80012416124c7174001875e16340518001003600c411e8d230aea0a240098e0e8097163481880f7255a010c02587e50f822dbc249825b220206142198972809700341e2902f228101261d780290062006c0008d231c7238cc716859d0862140a019c1070c8a4202018c009006230041fb8dc2806318f403a401b8012006c79683f718f1006e796801b0052001c2c68b6f001a2edc09091012062447200dc3eb1e59005e04f8f391d8a15d4009d101037100462b18030801332dc00480130092034c1d7800303a6165c0068595005a1adc4f5865b109a1a6c01480fd0c3200540178cf7020603bc4238461102e46a400885e9220e01c45a840138092054c004c0090026003a004c049002e006c00992e70012032c478807d006626540428cb7044a0c140f086b1020e424411b4033804e012200bc049002e01f44788029075e004c9738015019632dc5ab82250096094412982370b7a0ccc17d401780260344941401380924b9c00b8029075e004c02b845100660c941938cb716ae012c2d9825319ee024c5658c6f05b20732019c0cb026600cc0328094806701242d9801700520ebc02b84510092032c0148033002a32dc5ab8095102e09441298cf705e605540a38fa9065209245994057802e00a402480150012032c2d98cb716ae025440b825104a60bcc0aa806500e6051c7d491a90266092423480d51b11004e00486bb139e015c90c85070025015e00b8029075e115200bc0572432015c35d8049001600240f18cb716ae0c9c1c4827904a201dc288857f002e1e2c4fc40578092006c00a80cb0b6632dc5ab809504a60bcc0aa83512352015c175800b099623ac588855116b6050405c80051241015e437897f00de027446d8005124d01260658b6f22022aa43f280a1009232dc5ab8b59012a094402b886f00de027446d8927000a050a02bc0cb05d6025402b8869028202741f78921000200140f0812880af23ac00d404996ae003c65b82530fca01f4067814b00ae063c02440cf96de440455480a1196e094403e90390fca4ab406580df03c2033c47340df996e0d4406580850712275419c80df02be013c22a8493013a13a449240df81c6027449084e3124d02860658cb704a203aa004c0cb01be00240508039088a00a2050c0cb196e2d5c050825106a2038c075c22118560252071c86920a221ba004c423086e15cc20883b9001216cc0078cb716ae2b2c83c863106fd037e21180cb086e0ebc01481e30109034e006802d01fa27ac426800f01be0c6406940df8196159c069831d012a32dc67b85ed08a2141a069c38516ad032e0658d0301be03ac07140cb81a6032c68040d3993e0a5c17580d301c503ae1f58cfa81c733ec0758d0319ce038c30c861b19fe10447ee85be81c734040718c8d01d6340c0148c9f12d6218c37a87870a7219a467e40eb802a33fc6738cfb07ee0f7c5ea8bb719e1038e0008b5681bf005467f40d992d6115c37a85ad109d032e65d8b57199e094467e80df1a0619a406580e3227a059c06c8983075e00a2065cd03193e09e415982a7191a074c66180cb0b7600a420340e39316340c67e8c9f0df61964329907919ee09d43f084531986059c46885bb12f21864212802881bf00543f282b5070a33841c6816d0c5e408c8c240d999fa115468084370cd227a2069cc9f19fa340455f884501a3094465b40cb9a0609e466185bb18b23402061c0c5060203fc39a40bd9192421a059c1611df60fbc65240ab873e1e0204fc8af1a9d02661d98890812f027c295409192160f6a047c37302da)) (q (ReplayFast.packedGroup 6 0x4c01486310b2a165c35b90310002000c2c88033063e00d401789671dde00dc020806b22ca023a01bc001001e004c03192b7083221ec141860d093d00d604a806310822d3c17481c10376071c089807108c606fc43d4033802600a400786b70066021457f8041022e04043a340338052003c009802f00c601640cc83a68053003c19383250026018c0198b3904ca0b040208117014200a2019c013001e018c1938059206200040018035058200cc020811701ba1d1a01ac0630552128a019c063064e01641928ae5058201ac0f3835702260f5a009c0130561008e58483c6803300040559286802700e40f1800f006a006402180030026112c052800116de00ec01180370b6a02ac3c4820b025a1adc55a9286802700e40f1800f006a0064035804300262c64008910114da03040198256803344040b4801900d6010c19283270142099c1768493058233045b780988077030437f4039808601fc0078035248a29cc04185b504ae1adc35d8aa2806f44041924035801e00d400280ae806b48640078005000200d43c48b7d248a0ac201ac003001e04cc01a800500024ab401d8039054e0acc15a8389065202c401b83f510963c0449e403b8002003c0028035062e000c05586e30fee11e480e811f05ee233c059403980ca023201ad1010076003c0d5808b1f8a027409980030946403c053838d00962dfc033803504461afc49b8b7f0072034c1e88283009a3932053d00f05d60d441bb835f0e220c4c2868f99014e19cc48640a7982e09448bf8346807700ec007409d801e00ec880800f0356022c00181c500021a84098409b82120fdc40c40978c5e2d12043c09724e901be004800e80db0f0400640338086471a013c033004e486407440279126027451e80330d72009c51b80cd146a2aa42cb8595017a3ffc036806f0bfa100404a82fc80df224c04e8a3d013628fc0138a37019a28d4263811b132a07540998033010e1b940788aef00de02dc36340878066009c5548b7907fa16542cb86b9146e1d7c3b184ad095613641dd847b14721ebc05f8087019d02764498027146e265401985930f721a94554800b147d009e01380331ef611ec04e806d1126061c43f8a3909ee28fc0b180a6813b078c01940278066061c06a80270d9e1b9c0f18a3f1472032c44940278066093405480e9112600cc0c3802703aa027444980c70176152451a40d590fe00ca065c06d09ee058c0c540a980661ad451f81e300da061c27b81e51472224c29b86970866058c23d80a789ae1d8c375818a806728ec019889280df029c43b80a911c201bc000847508de27444e981e310fe260449789dd13ae01f427c92c300420c9c62140a9a432029e2d48000811f0d6c062408d94b2035201dc107164100a63c68348804f0d0c449401d8d6e2c7a002c107003a023c2918003000a0c6c01d816b02de000c53c92e7148a19942c882d7004d0016083808f14f2148c0d1801d03c600a435b831d00021a74002806305063f1443d863d08c500a6083808f0a4605a4001801d0076018c2d9808c800b00143f28028811f001400e80030709007608381e1106a05b400e819f033a004c05280a70152032c190825304aa2b843e3403b800a00a60148351011e148a014c10703c200ec1c2816d00520672018c5d50f0100a600980a91982029c1c2803106424ab42da802902e21f1a01dc1070346049c01d805307a9015e0e787c300ae17d206ac04b1b3d034e02780e701c1019601a822300c9015e0ed8860806f143c0b98036802702bc06980d501ae0c9c192837b00ae2dbc04c8cc105aa095c67b80128133071c12a8ab480af035406980d7064a02bc2d980570131035e8808afd169a004418c856681ab0354880831d15f903560698b71015e0644035819701aa1cd43be837b0ace004206ac1c71f21026666082d505b20262069c1e3015d026612b80fb15950036006809881a3003418540cf801a123a065c00d14b50316006882e8183003448e40b9801a1702054c00d0bc9028e0068c20814300345b2409f801a183a04ac00d0cb5021e0068606810b00344234023801a008a040c00d0ab101ee03184a280ef2a6c6414075856a2d12027c04f13760e6c4db40738556462a038c0db01d901a62d98321148a01f40a8829f15c9019e5fc8067189a31241f28c4e80cf31540338249179d019e0328c4d18aa2da4043801518ae016407b868318a2019c52b80e51875019e3348b7f05421184440846f13dd01964a78c4c80ab01543414057818a004202ac0150fc90136203853d0a05012e6d1805317f20fcc6d040359d8a00d402988a4806b253c762401b9b1633141248e6a80271bfc00840098026002400d86f702b62454019c4790001004e00991008063026c4b7402d8d661b7a013c23704ad00260048013175601f2004c05522ee29d4009800104a20022009c013004e1bdc0088013005a4b9c03e80d70dee0044959803d082200342c081390945006e00d8013802600ec03e88f1164a1974054401b8036440400d80c100621bdc0009087210a164c3c4401b804e006a018c01b006200b480d403187b600041f880c0803700c400d81810b95006e03e8035003600c40a580330b02404400585e113aa2c12024c463002100d601a86f70022035c03e40358aae01f48f2803f0bc22c1457c87610036) (ReplayFast.packedGroup 6 0x37800700160c94002801500120004478894914ea05445b3803f00a2095c2eb8003056a007c275802d02f5000e003800b064a000400280152062004c02a805306f22062000c00700160c940028015001240c4000800300aa003400782c100c6005c28b804f004a3b5a007c0070016003c192400d8002004c11f800b002a05fc006809b0d89000e00081190026000411f800304a600447a880270212001c0058325000a00548188361009625d410a8028800700240098001047e094c0088f51004e00548188aa70cc60aac580800d003200a2000c00700160c940028009056a000c01683891586002c1288003002200241598007064a40ec7a88013178a0a9c15a8133002a40c4194866300021e24842800d155a1f5c60c801d0492186c531400d800e00ba001c021255a0004004800306fa0acc1a89031000e002c192800500ae0bac0098fc5159208cc00d800d0f02190c3c49085115a083c32485330c362ab2006c00b04a200440038325002a008c2c5800c8047001c0058325000a40c40118aad12e6305a011c00700160c9400290310026013c88e81ca8037000c008800700160c94002800906fa008495682b31f8a2b24119825100020ca415382b502660054818801300362554011802b0f1201b488e402b80262f143eb8c19003a09247808d1a804700440099087228a114a010c00900060df415982b5000e002c192801525ce29140b2878b0b6615fc2d780450289000e003800b064a00140018388803f13ac1c4400f82160022005c0090f960044009800b04ce0b3c13282a9001e0ed43a38cf708a5003e008801308a2011c67b87468017000400483170f96001c818800b249a46ac0078251000e002c0048317206249340098c82801f00441da83b3000e003c06280a115be2dba007c0110766002418b80072062002c92680010f9646ec3c4854715be071c007809304ad003e008801308a5002e00380110046002c00a83b51fba2dbc17480c5038e103437f400b80121f2c008801305aa0b5c59188c90b120184886840d0816007c05c8081114e0ecc0234009800e00241938ac6801301bc00280070642002416b885f001500260108009001e0086005800720620c840158021000a00cc1c180310cb21642019c005071900c6359802b000e0c84973869b202e027a017c45b0f1500ae005802b0fca0e32015c007006d002e015800100161f9481880070066009c010802f0d422dbc09282e92072030c0a8813080430c9c81980208057009c0059031002600043c4802b00fa1fb2015d031000e0004842887b0f120c2401780570c8643b4397871300162dbc0198027024a0ba412c802b0b6a0d9c15186b3006100be083803480430084048400b802601740058581000e00cc017807d21aa470c5b984a1024a01a2017c039000e002c7ee80012062003c19380050d4200ba01cc011000e002c7ee801308a241c428e8cf70331002e0038a4500163ff48188007000200e484390850f0200ac05587f280730004818908710f500d600981a28067001c1908009000e0c8400740298f120002013c01300b9001e0039100804b004c28b82350095007610e821700bd001e0038015802611540084007802a004c0128029003a08fc2ca85970906025435b80110026001c8a2891115fd007600a8025005216542cb8483012a028c5a682b3003a0e24008801308a624048a28256803b009401480a3169a007400982510a2a009a014c0152062000401280a3169a190c3c0887b06d600ac1c2804a804f004c1ee401d803a00960098152803b1adc2f480850026004431885a308a5005635b85b5003a421c01280c900290096008801300b6114a00ad087002a1adc2da8b4d0c6216540128cf716c6095a012c5090831007684386b7002216d40098451081602142f48015169a33dc0648198802b1adc00885b5002a165c5d980d108162de200bc0131515004600b8aa90021005e00885b30a61004601c80010026004400b802519ee09442da8aa90d4602b45f987d718320bac22082490496009c943839722061cbc00e870306f61bcc8008086804b005c008801300ed005e00980170022048c4068000802f005c0318f67191633dc87f845d0b0205e4086878b094600944e18326802f003c008c009005200cc01f803d11e2252403e86f7002200ec00b804108ba28b425180630fca4ab40218035083d010e2a58543082a169c03a809700e604140bd4041806600f401f807b006600fc41240178026005a01dc6f700731184008403589be1272019c07900a2479437b80488027004c4789081002600a603e80050011004e0148033002600d41d34013801e004c03180b4806b00cc00980290b0602245914033801e004c0148f690002018c818803500720b04141887b01ea00ca01cc00f0026160c12a85b31ed20b3c37e817522822d34333403580d603e42f140298052003c0098063006a00e402c83a70b021014883923f025e245a01cc013001e000c1c68385169a00de0028326806b004c84384610b020222014c001001e004c00190310052001401a835700ce00bc1f980f525361e2201ac00f002640c401480050002000c01a86a1169a2d2c7ee802e806b004c007806300b20004019cdb1159a091c017c06707e60fa47574029801e004c0148b4d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24822 : (runProg 6 (evenMask 217) (s24822,get4 s24822 0) p24822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h72 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u87 := (R (R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88) u96 96)
  have u120 := (R (R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88) u96 96)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u23 := (R u87 Z1129 87)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u119 := (R u127 (R u120 (R u87 Z2841 87) 120) 127)
  have good : Claims4 f s24822 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4239 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5594,Z926,Z926⟩,⟨Z1886,(R (R Z6757 u82 82) u104 104),Z1886,Z1886⟩,⟨(R u63 Z3025 63),(R (R Z7381 u104 104) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z194,(R Z4825 u72 72),Z194,Z194⟩,⟨Z1292,Z5858,Z1292,Z1292⟩,⟨(R Z2107 u42 42),(R Z6878 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3227 u110 110) u118 118),Z7642,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u106 Z495 106),Z5024,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1405,Z6260,Z1405,Z1405⟩,⟨Z2368,(R (R Z7020 u104 104) u118 118),Z2368,Z2368⟩,⟨Z3508,(R Z7768 u118 118),Z3508,Z3508⟩⟩,⟨⟨Z688,(R Z5233 u84 84),Z688,Z688⟩,⟨Z1545,(R Z6603 u104 104),Z1545,Z1545⟩,⟨(R u113 Z2623 113),(R Z7199 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4538 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z5679,Z985,Z985⟩,⟨Z1923,Z6782,Z1923,Z1923⟩,⟨Z3091,Z7444,Z3091,Z3091⟩⟩,⟨⟨(R u22 Z263 22),(R Z4868 u72 72),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1308,(R Z6011 u108 108),Z1308,Z1308⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6912 u82 82) u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 (R (R Z3263 u95 95) u119 119) 127),(R Z7679 u108 108),(R u127 (R (R Z3263 u95 95) u119 119) 127),(R u127 (R (R Z3263 u95 95) u119 119) 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5062 u84 84) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6420,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2465,Z7070,Z2465,Z2465⟩,⟨Z3589,(R (R Z7813 u110 110) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R Z721 u110 110),(R Z5277 u84 84),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6651 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2712 49),(R (R Z7241 u82 82) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4694,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1085 22),(R Z5728 u96 96),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1940,(R Z6824 u108 108),Z1940,Z1940⟩,⟨(R Z3121 u108 108),Z7567,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4900 u72 72),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1339 u82 82),(R Z6084 u108 108),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2248,(R Z6944 u118 118),Z2248,Z2248⟩,⟨Z3319,(R (R Z7713 u104 104) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z590,Z5129,Z590,Z590⟩,⟨Z1491,(R Z6507 u104 104),Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z7132 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3652,(R (R Z7848 u108 108) u118 118),Z3652,Z3652⟩⟩,⟨⟨(R u79 Z747 79),(R Z5312 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z6703 u118 118),Z1808,Z1808⟩,⟨(R u113 Z2943 113),(R (R Z7272 u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4764 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1259,Z5806,Z1259,Z1259⟩,⟨(R (R Z2027 u104 104) u119 119),Z6845,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R u127 Z3165 127),(R Z7615 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4968 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1388 u95 95),(R Z6188 u82 82),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2340,(R Z6990 u118 118),Z2340,Z2340⟩,⟨Z3434,(R Z7737 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z621 15),Z5179,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1508 22),Z6559,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2544 49),(R Z7173 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3739⟩,⟨⟨(R u79 Z785 79),Z5553,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u36 Z1827 36),Z6730,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u106 Z2994 106),Z7332,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4400,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z943 u23 23),(R Z5606 u96 96),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1899,(R Z6761 u82 82),Z1899,Z1899⟩,⟨(R u127 Z3050 127),(R Z7392 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4834 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1296,Z5865,Z1296,Z1296⟩,⟨(R u106 Z2113 106),(R Z6884 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3234 63),Z7649,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z500 106),Z5042,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1409,Z6292,Z1409,Z1409⟩,⟨Z2372,(R (R Z7029 u108 108) u118 118),Z2372,Z2372⟩,⟨Z3515,(R (R Z7780 u104 104) u118 118),Z3515,Z3515⟩⟩,⟨⟨Z694,(R Z5243 u84 84),Z694,Z694⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6612 u108 108),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),(R (R Z7220 u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4605,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z996 u24 24),Z5698,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1928,(R Z6788 u108 108),Z1928,Z1928⟩,⟨Z3096,(R Z7454 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4874 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1317,Z6027,Z1317,Z1317⟩,⟨Z2211,Z6921,Z2211,Z2211⟩,⟨(R u63 Z3268 63),(R Z7685 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5071 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R Z6432 u108 108),Z1447,Z1447⟩,⟨Z2475,Z7106,Z2475,Z2475⟩,⟨Z3613,(R (R (R Z7823 u104 104) u108 108) u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z727 15),(R Z5283 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6663,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2750 u118 118) u119 119),(R (R Z7246 u82 82) u118 118),(R (R Z2750 u118 118) u119 119),(R (R Z2750 u118 118) u119 119)⟩,Z3866⟩⟩,⟨⟨⟨Z88,Z4718,Z88,Z88⟩,⟨(R u22 Z1095 22),(R Z5741 u96 96),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1944,Z6829,Z1944,Z1944⟩,⟨(R u63 Z3127 63),(R Z7581 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z375,Z4917,Z375,Z375⟩,⟨Z1363,Z6136,Z1363,Z1363⟩,⟨Z2252,Z6971,Z2252,Z2252⟩,⟨Z3327,(R Z7717 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z599,(R Z5143 u96 96),Z599,Z599⟩,⟨(R Z1495 u95 95),(R Z6519 u110 110),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2529 113),Z7144,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3665⟩,⟨⟨(R u79 Z753 79),(R Z5521 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),Z6715,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2953 113),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4007 u72 72) u96 96)⟩⟩,⟨⟨⟨Z155,(R (R (R Z4773 u72 72) u84 84) u96 96),Z155,Z155⟩,⟨Z1268,Z5812,Z1268,Z1268⟩,⟨Z2032,(R Z6851 u108 108),Z2032,Z2032⟩,⟨Z3194,(R Z7626 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),Z4975,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1393 u95 95),(R Z6200 u82 82),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2344 u110 110),(R Z6996 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3456,(R Z7746 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z645 79),Z5185,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,Z6568,Z1512,Z1512⟩,⟨(R u49 Z2548 49),(R (R Z7181 u82 82) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3746⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5558,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1831 36),(R Z6741 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u106 Z3001 106),Z7340,(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),Z5641,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1906,Z6768,Z1906,Z1906⟩,⟨(R u127 Z3061 127),Z7423,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4848 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1300,Z5968,Z1300,Z1300⟩,⟨Z2135,Z6898,Z2135,Z2135⟩,⟨(R u63 Z3242 63),(R Z7660 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u106 Z504 106),Z5047,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1413,Z6316,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7041 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3560,(R Z7790 u108 108),Z3560,Z3560⟩⟩,⟨⟨Z705,(R Z5256 u84 84),Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6632 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2662,(R Z7228 u82 82),Z2662,Z2662⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4634,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1063 87),Z5704,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1932,Z6808,Z1932,Z1932⟩,⟨Z3106,(R (R Z7469 u104 104) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R Z298 u86 86),(R Z4881 u72 72),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1324,Z6052,Z1324,Z1324⟩,⟨Z2229,(R Z6930 u118 118),Z2229,Z2229⟩,⟨(R u127 Z3291 127),Z7694,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5106,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1473,Z6464,Z1473,Z1473⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R Z7116 u118 118),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3617,(R (R Z7827 u104 104) u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z732 15),(R Z5299 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u42 42),(R Z6679 u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2820 63),(R (R Z7252 u82 82) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4737 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R Z5748 u96 96),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6835 u110 110),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z3140 63),(R Z7590 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4925 u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1370,Z6148,Z1370,Z1370⟩,⟨(R u36 Z2262 36),(R Z6977 u108 108),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3394,(R (R Z7725 u108 108) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z608,Z5157,Z608,Z608⟩,⟨Z1500,Z6536,Z1500,Z1500⟩,⟨(R u113 Z2533 113),(R (R Z7156 u104 104) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3701⟩,⟨⟨(R u15 Z761 15),(R Z5533 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1819 36),Z6721,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2965,(R (R (R Z7285 u82 82) u108 108) u118 118),Z2965,Z2965⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4782 u72 72) u84 84),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1283,Z5827,Z1283,Z1283⟩,⟨Z2039,(R Z6863 u104 104),Z2039,Z2039⟩,⟨Z3199,Z7633,Z3199,Z3199⟩⟩,⟨⟨Z471,Z4982,Z471,Z471⟩,⟨Z1397,(R Z6212 u82 82),Z1397,Z1397⟩,⟨Z2351,(R Z7002 u104 104),Z2351,Z2351⟩,⟨Z3489,(R Z7751 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z656 79),Z5192,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,Z6580,Z1516,Z1516⟩,⟨(R u113 Z2569 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5573,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1835 36),Z6747,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z3006,(R Z7349 u110 110),Z3006,Z3006⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4520 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z978,(R Z5659 u96 96),Z978,Z978⟩,⟨Z1918,Z6776,Z1918,Z1918⟩,⟨Z3071,Z7434,Z3071,Z3071⟩⟩,⟨⟨Z258,(R (R Z4854 u72 72) u96 96),Z258,Z258⟩,⟨Z1304,Z5996,Z1304,Z1304⟩,⟨(R u106 Z2182 106),(R Z6906 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3251 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z518 15),Z5053,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1424,(R Z6344 u118 118),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7048 u82 82) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3575,(R (R Z7799 u104 104) u110 110),Z3575,Z3575⟩⟩,⟨⟨Z714,(R (R Z5262 u84 84) u96 96),Z714,Z714⟩,⟨Z1629,(R (R Z6640 u104 104) u110 110),Z1629,Z1629⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7235 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4680,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1081 22),(R Z5720 u96 96),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1936,Z6817,Z1936,Z1936⟩,⟨Z3115,(R Z7473 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z305 15),(R Z4894 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1333,(R Z6075 u104 104),Z1333,Z1333⟩,⟨(R Z2238 u108 108),Z6937,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3296 127),(R Z7701 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z581,(R Z5116 u96 96),Z581,Z581⟩,⟨Z1481,(R Z6476 u108 108),Z1481,Z1481⟩,⟨(R u49 Z2511 49),(R Z7123 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3632,(R Z7831 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z742 79),(R Z5305 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1761 u100 100),(R Z6688 u108 108),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2920 49),(R (R Z7258 u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4756 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,Z5792,Z1235,Z1235⟩,⟨Z1990,Z6839,Z1990,Z1990⟩,⟨(R u127 Z3154 127),Z7604,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4932 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1377,Z6168,Z1377,Z1377⟩,⟨Z2319,(R Z6985 u104 104),Z2319,Z2319⟩,⟨Z3417,(R Z7730 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z615 u108 108),Z5163,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1504,Z6548,Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R (R Z7165 u108 108) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3716⟩,⟨⟨(R u15 Z765 15),(R Z5538 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1823 36),(R Z6726 u108 108),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2988 u42 42),(R Z7291 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z4068⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4817 u72 72),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1288,Z5834,Z1288,Z1288⟩,⟨(R u36 Z2048 36),(R (R Z6867 u104 104) u118 118),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3216,(R Z7638 u108 108),Z3216,Z3216⟩⟩,⟨⟨Z486,(R Z5008 u96 96),Z486,Z486⟩,⟨Z1401,(R Z6232 u82 82),Z1401,Z1401⟩,⟨Z2358,(R Z7014 u118 118),Z2358,Z2358⟩,⟨Z3496,(R (R Z7761 u108 108) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z660 79),(R Z5226 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1520 22),Z6591,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2597 49),(R Z7192 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3762⟩,⟨⟨(R u22 Z877 22),Z5582,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u36 Z1843 36),(R Z6753 u82 82),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u106 Z3011 106),(R Z7363 u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z4206 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4240 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u23 23),(R Z5599 u96 96),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1892,(R Z6758 u82 82),Z1892,Z1892⟩,⟨(R u63 Z3037 63),(R Z7382 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4827 u72 72) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1293,Z5859,Z1293,Z1293⟩,⟨(R Z2108 u42 42),(R Z6881 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3228 u110 110) u118 118),Z7643,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z496,Z5025,Z496,Z496⟩,⟨Z1406,Z6272,Z1406,Z1406⟩,⟨(R Z2369 u42 42),(R Z7021 u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3510,(R (R Z7777 u104 104) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z689,(R Z5234 u84 84),Z689,Z689⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6604 u104 104),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2624 113),(R (R Z7200 u82 82) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4539 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,Z5683,Z986,Z986⟩,⟨Z1924,Z6783,Z1924,Z1924⟩,⟨Z3093,(R Z7446 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u22 Z267 22),(R Z4870 u72 72),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1310,(R Z6012 u108 108),Z1310,Z1310⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6914 u82 82),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3264,(R (R Z7680 u108 108) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z543 79),(R Z5064 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1444 u84 84),(R Z6423 u104 104),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2466,(R Z7075 u104 104),Z2466,Z2466⟩,⟨Z3591,(R (R Z7818 u104 104) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z722 u110 110),(R Z5279 u84 84),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6652 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7243 u82 82) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1086 22),(R Z5730 u96 96),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1941,(R Z6825 u110 110),Z1941,Z1941⟩,⟨(R Z3122 u108 108),(R Z7571 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4903 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1340 u82 82),(R Z6096 u118 118),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2249,(R Z6964 u104 104),Z2249,Z2249⟩,⟨Z3324,(R (R Z7714 u104 104) u110 110),Z3324,Z3324⟩⟩,⟨⟨Z591,Z5134,Z591,Z591⟩,⟨Z1492,Z6512,Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z7134,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3656⟩,⟨⟨(R u79 Z748 79),(R Z5510 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R Z6712 u118 118),Z1809,Z1809⟩,⟨(R u113 Z2946 113),(R (R (R Z7273 u82 82) u104 104) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z3982 u72 72) u84 84)⟩⟩,⟨⟨⟨Z139,(R Z4767 u72 72),Z139,Z139⟩,⟨Z1260,Z5807,Z1260,Z1260⟩,⟨(R (R Z2028 u104 104) u119 119),(R Z6846 u118 118),(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨(R u127 Z3166 127),(R (R Z7616 u104 104) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4970,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1389 u95 95),(R Z6192 u82 82),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2341,Z6992,Z2341,Z2341⟩,⟨Z3437,Z7738,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z622 15),Z5181,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1509 22),(R Z6563 u118 118),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2545 49),(R Z7176 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3741⟩,⟨⟨(R u79 Z788 79),Z5554,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1828 36),(R Z6731 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2995,Z7333,Z2995,Z2995⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4408,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z960 87),Z5621,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1900,(R (R Z6762 u82 82) u118 118),Z1900,Z1900⟩,⟨(R u127 Z3051 127),(R Z7395 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4836 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1297,Z5868,Z1297,Z1297⟩,⟨(R u106 Z2115 106),Z6891,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3235 63),(R Z7650 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z501 106),Z5043,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1410,Z6300,Z1410,Z1410⟩,⟨(R Z2374 u42 42),(R (R Z7032 u110 110) u118 118),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3528,(R Z7781 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z695,(R Z5245 u84 84),Z695,Z695⟩,⟨(R Z1551 u86 86),(R Z6624 u118 118),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2645 u119 119),(R Z7224 u82 82),(R Z2645 u119 119),(R Z2645 u119 119)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4606,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5700,Z1023,Z1023⟩,⟨Z1929,Z6790,Z1929,Z1929⟩,⟨Z3097,(R Z7459 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R Z295 u72 72),(R Z4875 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1318,Z6032,Z1318,Z1318⟩,⟨Z2212,Z6922,Z2212,Z2212⟩,⟨(R u63 Z3270 63),Z7688,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5072 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,(R Z6444 u118 118),Z1464,Z1464⟩,⟨Z2477,Z7107,Z2477,Z2477⟩,⟨Z3614,(R (R Z7824 u104 104) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z728 15),(R Z5284 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6668 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u22 Z2771 22),(R Z7247 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1096 22),(R Z5743 u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1957,Z6830,Z1957,Z1957⟩,⟨(R u63 Z3128 63),(R Z7583 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4920,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1364,Z6140,Z1364,Z1364⟩,⟨(R u36 Z2259 36),Z6972,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3328,(R Z7718 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z602,(R Z5144 u96 96),Z602,Z602⟩,⟨(R Z1496 u95 95),(R Z6528 u118 118),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2530 113),(R (R Z7153 u104 104) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3680⟩,⟨⟨(R u79 Z755 79),Z5528,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1814 u100 100),Z6716,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2955 113),(R (R Z7277 u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4775 u72 72) u84 84),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1273,Z5813,Z1273,Z1273⟩,⟨Z2034,(R Z6852 u110 110),Z2034,Z2034⟩,⟨Z3195,(R Z7630 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),Z4977,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z6204 u82 82),Z1394,Z1394⟩,⟨(R Z2345 u110 110),(R Z6997 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3458,(R Z7748 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z646 79),Z5186,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,Z6572,Z1513,Z1513⟩,⟨(R u49 Z2549 49),(R (R Z7183 u82 82) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3747⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5562,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1832 36),(R Z6743 u108 108),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u106 Z3003 106),(R Z7341 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z5643,Z972,Z972⟩,⟨Z1907,(R Z6772 u104 104),Z1907,Z1907⟩,⟨(R u127 Z3062 127),(R Z7427 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4850 u72 72) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1301,Z5980,Z1301,Z1301⟩,⟨(R u106 Z2170 106),(R Z6901 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3247 63),(R Z7665 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z505 106),Z5049,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1414,Z6320,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7042 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3566,(R Z7791 u110 110),Z3566,Z3566⟩⟩,⟨⟨Z708,(R Z5257 u84 84),Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6635 u104 104) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2667 36),(R (R Z7231 u82 82) u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4636,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1064 87),Z5707,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1933,(R Z6811 u104 104),Z1933,Z1933⟩,⟨Z3108,(R (R Z7470 u104 104) u110 110),Z3108,Z3108⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z4882 u72 72),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1326,Z6063,Z1326,Z1326⟩,⟨Z2235,Z6934,Z2235,Z2235⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7695 u118 118),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨Z565,Z5111,Z565,Z565⟩,⟨Z1478,(R Z6468 u104 104),Z1478,Z1478⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z7117,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3618,(R (R (R Z7828 u104 104) u110 110) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z735 15),(R Z5301 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1755 106),(R (R Z6683 u108 108) u118 118),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 (R u88 Z2903 88) 120),(R Z7254 u82 82),(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4742 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1158 87) 88),(R Z5749 u96 96),(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6836,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u127 Z3151 127),Z7594,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,(R (R Z4926 u84 84) u96 96),Z406,Z406⟩,⟨Z1371,(R Z6151 u108 108),Z1371,Z1371⟩,⟨Z2295,Z6979,Z2295,Z2295⟩,⟨Z3395,(R Z7726 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z612,Z5159,Z612,Z612⟩,⟨Z1501,Z6540,Z1501,Z1501⟩,⟨(R u113 Z2534 113),(R Z7157 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3703⟩,⟨⟨(R u15 Z762 15),(R Z5534 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1820 36),Z6722,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2966,(R (R Z7286 u82 82) u108 108),Z2966,Z2966⟩,(R Z4035 u72 72)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4783 u72 72) u84 84),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1285,Z5828,Z1285,Z1285⟩,⟨(R u36 Z2041 36),(R (R Z6864 u104 104) u108 108),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3200,Z7635,Z3200,Z3200⟩⟩,⟨⟨Z480,Z4989,Z480,Z480⟩,⟨Z1398,(R (R Z6215 u82 82) u108 108),Z1398,Z1398⟩,⟨Z2352,(R Z7007 u118 118),Z2352,Z2352⟩,⟨Z3491,(R (R Z7752 u104 104) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z657 79),(R Z5222 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1517 22),(R Z6583 u108 108),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2570 113),(R Z7187 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5575,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1836 36),(R Z6748 u82 82),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u106 Z3007 106),Z7350,(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4524 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R Z5661 u96 96),Z979,Z979⟩,⟨Z1919,(R Z6777 u118 118),Z1919,Z1919⟩,⟨Z3085,(R Z7437 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u22 Z259 22),(R (R Z4855 u72 72) u96 96),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1305,Z6000,Z1305,Z1305⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6907 u82 82),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3253 127),(R Z7672 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5059 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1430,Z6348,Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7050 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3578,(R Z7800 u104 104),Z3578,Z3578⟩⟩,⟨⟨Z718,(R (R Z5264 u84 84) u96 96),Z718,Z718⟩,⟨(R Z1630 u24 24),(R Z6643 u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,(R (R Z7236 u82 82) u118 118),Z2700,Z2700⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1082 22),(R Z5721 u96 96),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1937,Z6818,Z1937,Z1937⟩,⟨(R Z3118 u108 108),(R (R Z7479 u108 108) u110 110),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4896 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1335 u82 82),(R Z6076 u104 104),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2240 u108 108),(R Z6939 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7702,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z585,Z5118,Z585,Z585⟩,⟨Z1482,Z6483,Z1482,Z1482⟩,⟨(R u49 Z2515 49),Z7125,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3637,(R (R Z7832 u104 104) u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z743 79),(R Z5306 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z6691 u110 110),Z1765,Z1765⟩,⟨(R u49 Z2921 49),(R (R Z7260 u82 82) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4757 u72 72) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,Z5802,Z1236,Z1236⟩,⟨Z2002,(R Z6841 u104 104),Z2002,Z2002⟩,⟨(R u127 Z3162 127),(R Z7612 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4933 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z6172 u82 82),Z1381,Z1381⟩,⟨Z2321,(R Z6987 u108 108),Z2321,Z2321⟩,⟨Z3418,Z7731,Z3418,Z3418⟩⟩,⟨⟨(R Z616 u108 108),Z5164,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u22 Z1505 22),(R Z6551 u108 108),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2541,(R Z7166 u108 108),Z2541,Z2541⟩,Z3719⟩,⟨⟨(R u15 Z766 15),(R Z5540 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1824 36),(R Z6727 u110 110),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2989 u42 42),(R (R Z7292 u82 82) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4074⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4818 u72 72),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1289,Z5853,Z1289,Z1289⟩,⟨Z2083,(R Z6868 u104 104),Z2083,Z2083⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7639 u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u106 Z489 106),(R Z5010 u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1402,Z6244,Z1402,Z1402⟩,⟨Z2362,(R (R Z7017 u104 104) u108 108),Z2362,Z2362⟩,⟨Z3498,(R Z7763 u110 110),Z3498,Z3498⟩⟩,⟨⟨Z669,(R Z5229 u84 84),Z669,Z669⟩,⟨Z1532,(R Z6596 u118 118),Z1532,Z1532⟩,⟨(R u49 Z2598 49),(R Z7193 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3763⟩,⟨⟨Z888,Z5583,Z888,Z888⟩,⟨(R u36 Z1844 36),(R Z6754 u82 82),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z3013,(R (R Z7378 u104 104) u108 108),Z3013,Z3013⟩,(R (R Z4210 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4246 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u23 23),(R Z5600 u96 96),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1893,(R (R Z6759 u82 82) u108 108),Z1893,Z1893⟩,⟨(R u127 Z3045 127),(R Z7389 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4829 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1294,Z5862,Z1294,Z1294⟩,⟨(R u106 Z2110 106),Z6882,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7645 u104 104),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z497,Z5027,Z497,Z497⟩,⟨Z1407,(R Z6276 u108 108),Z1407,Z1407⟩,⟨(R Z2370 u42 42),(R (R Z7027 u108 108) u110 110),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3512,(R (R Z7778 u104 104) u110 110),Z3512,Z3512⟩⟩,⟨⟨Z690,(R (R Z5236 u84 84) u96 96),Z690,Z690⟩,⟨(R (R Z1548 u86 86) u96 96),Z6608,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),(R Z7215 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3773⟩⟩,⟨⟨⟨Z35,(R Z4540 u96 96),Z35,Z35⟩,⟨Z990,Z5694,Z990,Z990⟩,⟨Z1926,Z6784,Z1926,Z1926⟩,⟨Z3094,Z7450,Z3094,Z3094⟩⟩,⟨⟨Z282,(R Z4871 u72 72),Z282,Z282⟩,⟨Z1311,(R Z6016 u110 110),Z1311,Z1311⟩,⟨Z2189,(R (R Z6915 u82 82) u118 118),Z2189,Z2189⟩,⟨(R u63 Z3265 63),(R Z7681 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z5068 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z6424 u104 104),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2468,Z7096,Z2468,Z2468⟩,⟨Z3593,(R Z7820 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R Z723 u110 110),(R Z5280 u84 84),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6655 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z7244 u82 82) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1093 22),(R Z5738 u96 96),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1942,Z6826,Z1942,Z1942⟩,⟨(R Z3123 u108 108),(R Z7573 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4912,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1341,(R Z6104 u82 82),Z1341,Z1341⟩,⟨(R u36 Z2250 36),Z6968,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3325,(R Z7715 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z593,Z5137,Z593,Z593⟩,⟨Z1493,(R Z6515 u108 108),Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z7136,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3658⟩,⟨⟨(R u79 Z750 79),Z5512,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1810,Z6713,Z1810,Z1810⟩,⟨(R u113 Z2947 113),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4770 u72 72) u84 84),Z141,Z141⟩,⟨Z1262,Z5809,Z1262,Z1262⟩,⟨(R Z2029 u119 119),Z6847,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3175,(R Z7617 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),Z4973,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1390 u95 95),(R Z6195 u82 82),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2342 u110 110),Z6993,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3439,(R Z7739 u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z632 15),Z5182,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1510,(R Z6564 u118 118),Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R Z7177 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3742⟩,⟨⟨(R u79 Z791 79),Z5555,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u36 Z1829 36),Z6737,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u106 Z2997 106),(R Z7336 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4448,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z961 87),Z5623,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1901,(R Z6763 u82 82),Z1901,Z1901⟩,⟨(R u127 Z3056 127),Z7396,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4838 u72 72) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1298,Z5871,Z1298,Z1298⟩,⟨(R u106 Z2116 106),(R Z6894 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3237 63),(R Z7653 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z502,Z5045,Z502,Z502⟩,⟨Z1411,Z6311,Z1411,Z1411⟩,⟨Z2401,(R Z7034 u118 118),Z2401,Z2401⟩,⟨Z3531,(R Z7788 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z702,(R (R Z5247 u84 84) u96 96),Z702,Z702⟩,⟨(R (R Z1552 u86 86) u96 96),Z6628,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2647,(R Z7226 u82 82),Z2647,Z2647⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4607,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1031 22),Z5701,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1930,(R Z6791 u118 118),Z1930,Z1930⟩,⟨Z3099,(R Z7461 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4878 u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1320,(R Z6036 u82 82),Z1320,Z1320⟩,⟨Z2214,(R Z6925 u104 104),Z2214,Z2214⟩,⟨(R u63 Z3271 63),(R Z7690 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5103,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,Z6448,Z1470,Z1470⟩,⟨Z2478,(R Z7111 u104 104),Z2478,Z2478⟩,⟨Z3615,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z730 15),(R Z5288 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6672,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u22 Z2773 22),(R Z7248 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4720,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z5745 u96 96),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z6832 u104 104),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u63 Z3137 63),(R Z7586 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4923 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1366,(R Z6143 u104 104),Z1366,Z1366⟩,⟨(R u36 Z2260 36),Z6974,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3392,(R (R Z7723 u108 108) u110 110),Z3392,Z3392⟩⟩,⟨⟨Z603,(R Z5146 u96 96),Z603,Z603⟩,⟨(R Z1497 u95 95),Z6532,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2531 113),(R (R Z7154 u104 104) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3684⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5530,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1815 u100 100),Z6719,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2956 113),(R (R (R Z7283 u82 82) u108 108) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨Z158,(R (R Z4776 u72 72) u84 84),Z158,Z158⟩,⟨Z1274,Z5816,Z1274,Z1274⟩,⟨(R u36 Z2035 36),Z6853,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3196,Z7631,Z3196,Z3196⟩⟩,⟨⟨Z455,Z4978,Z455,Z455⟩,⟨Z1395,(R (R Z6207 u82 82) u104 104),Z1395,Z1395⟩,⟨Z2347,Z6998,Z2347,Z2347⟩,⟨Z3465,(R (R Z7749 u104 104) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z647 79),Z5188,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1514 22),(R Z6575 u104 104),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2550 49),(R (R Z7184 u82 82) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3749⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5564,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1833 36),Z6745,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z3004,(R Z7346 u104 104),Z3004,Z3004⟩,(R Z4148 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4498,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z5648,Z973,Z973⟩,⟨Z1911,(R Z6774 u108 108),Z1911,Z1911⟩,⟨(R u127 Z3063 127),(R Z7429 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z247,(R (R Z4851 u72 72) u96 96),Z247,Z247⟩,⟨Z1302,Z5991,Z1302,Z1302⟩,⟨(R u106 Z2171 106),(R Z6902 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3248 127),(R (R Z7668 u104 104) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z506,Z5050,Z506,Z506⟩,⟨Z1418,(R Z6323 u104 104),Z1418,Z1418⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7043 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3572,(R Z7794 u118 118),Z3572,Z3572⟩⟩,⟨⟨Z709,(R (R Z5259 u84 84) u96 96),Z709,Z709⟩,⟨(R Z1627 u24 24),(R (R Z6636 u104 104) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u120 Z2678 120),(R (R Z7233 u82 82) u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4676,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1069,(R Z5717 u96 96),Z1069,Z1069⟩,⟨Z1934,(R Z6813 u108 108),Z1934,Z1934⟩,⟨Z3110,(R Z7471 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z300,(R Z4890 u72 72),Z300,Z300⟩,⟨Z1327,Z6068,Z1327,Z1327⟩,⟨(R Z2236 u108 108),Z6935,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3293 127),(R Z7698 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z579,Z5113,Z579,Z579⟩,⟨Z1479,Z6472,Z1479,Z1479⟩,⟨(R (R Z2503 u108 108) u110 110),Z7118,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3619,(R (R Z7829 u104 104) u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z737 15),(R Z5302 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1756 106),(R (R Z6684 u108 108) u118 118),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u120 (R (R (R Z2906 u104 104) u118 118) u119 119) 120),(R (R Z7255 u82 82) u118 118),(R u120 (R (R (R Z2906 u104 104) u118 118) u119 119) 120),(R u120 (R (R (R Z2906 u104 104) u118 118) u119 119) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4751 u72 72) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1161 87) 88),(R Z5752 u96 96),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z6837 u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u127 Z3152 127),Z7596,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4928 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R Z6152 u108 108),Z1375,Z1375⟩,⟨Z2300,(R Z6980 u118 118),Z2300,Z2300⟩,⟨Z3397,(R Z7727 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R Z613 u108 108),Z5160,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u22 Z1502 22),(R Z6543 u104 104),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2535 113),(R (R Z7163 u108 108) u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3704⟩,⟨⟨(R u15 Z763 15),(R Z5536 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1821 36),(R Z6724 u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2978,(R (R Z7287 u82 82) u110 110),Z2978,Z2978⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4813 u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1286,Z5831,Z1286,Z1286⟩,⟨(R u36 Z2043 36),(R (R Z6865 u104 104) u110 110),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3201,(R Z7636 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z483 u42 42),Z4993,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1399,(R (R Z6216 u82 82) u108 108),Z1399,Z1399⟩,⟨Z2356,(R Z7009 u104 104),Z2356,Z2356⟩,⟨Z3493,(R Z7753 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z658 79),(R Z5223 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u22 Z1518 22),(R Z6584 u108 108),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2575 113),(R Z7190 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3760⟩,⟨⟨(R u22 Z875 22),Z5577,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u36 Z1837 36),(R Z6749 u82 82),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u106 Z3008 106),(R Z7351 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4536 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,(R Z5662 u96 96),Z980,Z980⟩,⟨Z1920,Z6778,Z1920,Z1920⟩,⟨Z3086,(R Z7439 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4857 u72 72) u96 96),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1306,(R Z6003 u104 104),Z1306,Z1306⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6908 u82 82),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3255 127),(R Z7673 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z5060 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1436,Z6412,Z1436,Z1436⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7052 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3581,(R Z7802 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z5266 u84 84) u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1631 u24 24),(R (R Z6647 u104 104) u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2706 49),(R Z7237 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4691,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1083 22),(R Z5723 u96 96),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1938,Z6819,Z1938,Z1938⟩,⟨Z3119,(R (R Z7481 u108 108) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4897 u72 72),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R Z1336 u82 82),Z6080,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2241,(R Z6941 u108 108),Z2241,Z2241⟩,⟨Z3317,(R Z7703 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z588,Z5125,Z588,Z588⟩,⟨Z1483,Z6495,Z1483,Z1483⟩,⟨(R u49 Z2518 49),Z7127,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3639,(R (R (R Z7844 u108 108) u110 110) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z744 79),(R Z5308 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),(R (R Z6695 u110 110) u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2932 49),(R Z7262 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4759 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1247,Z5803,Z1247,Z1247⟩,⟨Z2016,(R Z6843 u108 108),Z2016,Z2016⟩,⟨(R u127 Z3163 127),(R (R Z7613 u104 104) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4935 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R Z6176 u82 82),Z1382,Z1382⟩,⟨Z2338,(R Z6988 u110 110),Z2338,Z2338⟩,⟨Z3420,(R Z7734 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z617 u108 108),Z5171,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1506,(R Z6552 u108 108),Z1506,Z1506⟩,⟨(R u49 Z2542 49),(R Z7170 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3721⟩,⟨⟨(R u15 Z767 15),(R Z5541 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1825 36),Z6728,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2990 u42 42),(R Z7300 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R Z4822 u72 72),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1290,Z5855,Z1290,Z1290⟩,⟨(R Z2104 u42 42),(R Z6875 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3225 u118 118),Z7640,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z491,Z5021,Z491,Z491⟩,⟨Z1403,Z6252,Z1403,Z1403⟩,⟨Z2363,(R (R Z7018 u104 104) u110 110),Z2363,Z2363⟩,⟨Z3500,(R (R Z7764 u110 110) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z671,(R Z5230 u84 84),Z671,Z671⟩,⟨Z1533,Z6599,Z1533,Z1533⟩,⟨(R u49 Z2610 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3764⟩,⟨⟨Z917,Z5586,Z917,Z917⟩,⟨Z1871,(R Z6755 u82 82),Z1871,Z1871⟩,⟨Z3018,(R (R Z7379 u104 104) u110 110),Z3018,Z3018⟩,(R Z4222 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4374,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z5604 u96 96),Z941,Z941⟩,⟨Z1896,(R (R Z6760 u82 82) u110 110),Z1896,Z1896⟩,⟨(R u127 Z3049 127),(R Z7391 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4830 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1295,Z5864,Z1295,Z1295⟩,⟨(R u106 Z2112 106),(R Z6883 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3233 63),(R Z7647 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z498 106),Z5028,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1408,(R Z6288 u118 118),Z1408,Z1408⟩,⟨(R Z2371 u42 42),(R Z7028 u108 108),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3514,(R Z7779 u104 104),Z3514,Z3514⟩⟩,⟨⟨Z691,(R Z5238 u84 84),Z691,Z691⟩,⟨(R Z1549 u96 96),(R Z6611 u108 108),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2635 113),(R Z7216 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4552 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z995 u24 24),Z5696,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1927,(R Z6786 u104 104),Z1927,Z1927⟩,⟨Z3095,(R Z7451 u118 118),Z3095,Z3095⟩⟩,⟨⟨Z291,(R Z4872 u72 72),Z291,Z291⟩,⟨Z1315,Z6019,Z1315,Z1315⟩,⟨Z2191,Z6920,Z2191,Z2191⟩,⟨(R u63 Z3267 63),(R Z7682 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z5069 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1446 u84 84) u96 96),Z6428,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2469,(R Z7100 u104 104),Z2469,Z2469⟩,⟨Z3595,(R Z7822 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z726 15),(R Z5281 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6656 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7245 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3864⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4716,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u22 Z1094 22),(R Z5739 u96 96),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1943,(R Z6827 u118 118),Z1943,Z1943⟩,⟨Z3124,Z7577,Z3124,Z3124⟩⟩,⟨⟨(R Z374 u24 24),Z4916,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1343,Z6120,Z1343,Z1343⟩,⟨(R u36 Z2251 36),Z6970,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3326,(R (R Z7716 u104 104) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z594,(R Z5139 u96 96),Z594,Z594⟩,⟨(R Z1494 u95 95),(R Z6516 u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2528 113),(R Z7140 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3661⟩,⟨⟨(R u79 Z751 79),Z5515,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),(R Z6714 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2952 113),(R (R Z7275 u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z4771 u72 72) u84 84),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1264,Z5810,Z1264,Z1264⟩,⟨(R u36 Z2031 36),(R Z6849 u104 104),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3177,(R Z7624 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),Z4974,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1392 u95 95),(R Z6196 u82 82),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2343 u110 110),(R Z6994 u104 104),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3452,(R Z7744 u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),Z5183,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1511 22),Z6567,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2547 49),(R Z7178 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3745⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5557,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u36 Z1830 36),Z6738,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2998,(R Z7338 u108 108),Z2998,Z2998⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z962 87),Z5628,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1905,Z6767,Z1905,Z1905⟩,⟨(R u127 Z3057 127),(R Z7416 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4845 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1299,(R Z5964 u82 82),Z1299,Z1299⟩,⟨Z2121,(R Z6896 u108 108),Z2121,Z2121⟩,⟨(R u63 Z3241 63),(R Z7655 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z503 106),Z5046,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1412,Z6312,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7040 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3553,(R (R Z7789 u108 108) u118 118),Z3553,Z3553⟩⟩,⟨⟨Z703,(R Z5254 u84 84),Z703,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6631 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2655 36),(R Z7227 u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4608,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1032 22),Z5703,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1931,Z6792,Z1931,Z1931⟩,⟨Z3101,(R Z7468 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4879 u72 72),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1321,Z6044,Z1321,Z1321⟩,⟨Z2215,Z6929,Z2215,Z2215⟩,⟨(R u63 Z3274 63),(R Z7692 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5104 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,Z6460,Z1471,Z1471⟩,⟨Z2479,(R Z7113 u108 108),Z2479,Z2479⟩,⟨Z3616,(R (R Z7826 u104 104) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z731 15),(R Z5290 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R (R Z6676 u108 108) u110 110),Z1712,Z1712⟩,⟨(R Z2774 u56 56),(R (R Z7250 u82 82) u104 104),(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4734 u72 72) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5746 u96 96),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6834 u108 108),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u63 Z3139 63),Z7587,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4924 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1369,(R Z6144 u104 104),Z1369,Z1369⟩,⟨Z2261,(R Z6975 u104 104),Z2261,Z2261⟩,⟨Z3393,(R Z7724 u108 108),Z3393,Z3393⟩⟩,⟨⟨Z605,(R Z5147 u96 96),Z605,Z605⟩,⟨(R Z1499 u95 95),Z6535,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2532 113),(R Z7155 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3697⟩,⟨⟨(R u15 Z760 15),Z5531,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z6720,Z1817,Z1817⟩,⟨(R u113 Z2958 113),(R (R Z7284 u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4780 u72 72) u84 84),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1282,Z5824,Z1282,Z1282⟩,⟨(R u36 Z2037 36),(R Z6854 u118 118),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3197,(R Z7632 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z459,(R Z4980 u96 96),Z459,Z459⟩,⟨Z1396,(R (R Z6208 u82 82) u104 104),Z1396,Z1396⟩,⟨Z2350,(R Z6999 u118 118),Z2350,Z2350⟩,⟨Z3488,(R (R Z7750 u104 104) u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z648 79),Z5189,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u22 Z1515 22),(R Z6576 u104 104),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2551 49),(R Z7185 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5565,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1834 36),(R Z6746 u118 118),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u106 Z3005 106),(R Z7348 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R Z5654 u96 96),Z974,Z974⟩,⟨Z1912,(R Z6775 u110 110),Z1912,Z1912⟩,⟨Z3068,(R Z7432 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u22 Z250 22),(R (R Z4853 u72 72) u96 96),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1303,Z5995,Z1303,Z1303⟩,⟨(R u106 Z2172 106),(R Z6905 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3249 127),(R Z7670 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z512,Z5052,Z512,Z512⟩,⟨Z1423,Z6328,Z1423,Z1423⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7046 u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3574,(R (R Z7798 u104 104) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z711,(R (R Z5260 u84 84) u96 96),Z711,Z711⟩,⟨(R Z1628 u24 24),(R (R Z6639 u104 104) u110 110),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u120 Z2684 120),(R (R Z7234 u82 82) u110 110),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4678,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R Z5719 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1935,Z6815,Z1935,Z1935⟩,⟨Z3112,(R (R Z7472 u104 104) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z302 15),(R Z4892 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1330,Z6072,Z1330,Z1330⟩,⟨(R Z2237 u108 108),Z6936,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7700 u108 108),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z580,Z5114,Z580,Z580⟩,⟨Z1480,(R Z6475 u108 108),Z1480,Z1480⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7121 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3620,(R (R Z7830 u104 104) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z741 15),(R Z5303 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1758 106),(R Z6687 u108 108),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2912,(R Z7256 u82 82),Z2912,Z2912⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4754 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z5791,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1989,Z6838,Z1989,Z1989⟩,⟨(R u127 Z3153 127),(R Z7598 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4931 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R Z6164 u118 118),Z1376,Z1376⟩,⟨Z2318,Z6982,Z2318,Z2318⟩,⟨Z3412,(R (R Z7728 u110 110) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z614 u108 108),Z5161,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1503,(R Z6544 u104 104),Z1503,Z1503⟩,⟨(R u113 Z2537 113),(R Z7164 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3706⟩,⟨⟨(R u15 Z764 15),(R Z5537 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1822 36),Z6725,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2986 u42 42),(R (R Z7290 u82 82) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4056 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4815 u72 72) u96 96),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1287,Z5833,Z1287,Z1287⟩,⟨Z2045,(R Z6866 u104 104),Z2045,Z2045⟩,⟨Z3210,Z7637,Z3210,Z3210⟩⟩,⟨⟨(R Z484 u42 42),(R Z5003 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1400,(R (R Z6228 u82 82) u118 118),Z1400,Z1400⟩,⟨Z2357,(R Z7012 u110 110),Z2357,Z2357⟩,⟨Z3495,(R Z7760 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5224 u84 84) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,(R Z6588 u110 110),Z1519,Z1519⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7191 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3761⟩,⟨⟨(R u22 Z876 22),Z5579,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u36 Z1838 36),(R Z6752 u82 82),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u106 Z3010 106),(R Z7355 u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4537 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,Z5676,Z984,Z984⟩,⟨Z1922,Z6781,Z1922,Z1922⟩,⟨Z3087,(R Z7442 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z262,(R (R Z4858 u72 72) u96 96),Z262,Z262⟩,⟨Z1307,(R Z6004 u104 104),Z1307,Z1307⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R Z6910 u82 82) u104 104),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3258 127),(R (R Z7678 u108 108) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5061 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1441 u84 84) u96 96),Z6416,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2454,(R Z7061 u104 104),Z2454,Z2454⟩,⟨Z3585,(R Z7812 u110 110),Z3585,Z3585⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5267 u84 84) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6648 u104 104) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7238 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4692,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1084 22),(R Z5724 u96 96),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1939,(R Z6822 u104 104),Z1939,Z1939⟩,⟨(R Z3120 u108 108),(R Z7486 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4899 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1338 u82 82),(R Z6083 u108 108),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u36 Z2247 36),Z6943,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3318,Z7704,Z3318,Z3318⟩⟩,⟨⟨Z589,(R Z5127 u96 96),Z589,Z589⟩,⟨Z1490,Z6504,Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z7130 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3641,(R (R Z7846 u108 108) u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z746 79),(R Z5309 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,(R Z6700 u110 110),Z1783,Z1783⟩,⟨(R u113 Z2940 113),(R (R Z7263 u82 82) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4763 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1248,Z5805,Z1248,Z1248⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z6844 u110 110),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u127 Z3164 127),(R (R Z7614 u104 104) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4936 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z6184 u82 82),Z1383,Z1383⟩,⟨Z2339,Z6989,Z2339,Z2339⟩,⟨Z3432,(R Z7736 u108 108),Z3432,Z3432⟩⟩,⟨⟨Z618,Z5178,Z618,Z618⟩,⟨Z1507,(R Z6555 u110 110),Z1507,Z1507⟩,⟨(R u49 Z2543 49),Z7171,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3724⟩,⟨⟨(R u15 Z768 15),Z5551,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1826 36),(R Z6729 u118 118),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2991 u42 42),(R Z7325 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4086⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R Z4824 u72 72),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1291,Z5856,Z1291,Z1291⟩,⟨(R Z2105 u42 42),(R (R Z6876 u108 108) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3226 u110 110),(R Z7641 u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u106 Z492 106),Z5023,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1404,Z6256,Z1404,Z1404⟩,⟨Z2364,(R Z7019 u104 104),Z2364,Z2364⟩,⟨Z3506,Z7767,Z3506,Z3506⟩⟩,⟨⟨Z684,(R Z5231 u84 84),Z684,Z684⟩,⟨Z1536,Z6600,Z1536,Z1536⟩,⟨(R u113 Z2622 113),(R (R Z7197 u82 82) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3765⟩,⟨⟨Z925,(R Z5587 u96 96),Z925,Z925⟩,⟨Z1873,(R Z6756 u82 82),Z1873,Z1873⟩,⟨(R u63 Z3024 63),(R Z7380 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4238 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24822 ok24822)
