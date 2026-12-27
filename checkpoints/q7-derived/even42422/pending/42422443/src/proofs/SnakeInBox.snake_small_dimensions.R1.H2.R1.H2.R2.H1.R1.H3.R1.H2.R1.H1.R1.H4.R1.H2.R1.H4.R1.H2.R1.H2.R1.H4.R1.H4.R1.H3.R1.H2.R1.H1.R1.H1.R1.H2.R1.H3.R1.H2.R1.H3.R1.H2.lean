import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s34149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 909804097522712588) (lf 57349)) (node (lf 88255274414891845003001860) (lf 102264245534736) (lf 97861233049650) (lf 88255274414891845003001860)) (node (lf 7315480589) (lf 131955220676686) (lf 7315480589) (lf 7315480589)) (node (lf 7852679251) (lf 1004413778718703654) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 1008913528579162128) (lf 81368558632980) (lf 11476787339)) (node (lf 1071961176664260750) (lf 14362001432) (lf 1098981670956892220) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 963883575726948404) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 1004418177570586674) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801187861) (lf 13087752250) (lf 846766894597242916) (lf 46732801187861)) (node (lf 100617327796375) (lf 113260167282716) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890928797) (lf 1117024657305698416) (lf 123709890928797) (lf 123709890928797)) (node (lf 3219847) (lf 122609640030278) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638229) (lf 1008919579315667022) (lf 93463052156970) (lf 103914654638229)) (node (lf 68723839311925) (lf 7896071247040891846696) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 105013293121556) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 6125057699778824273932) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3457393) (lf 738671707447132180) (lf 1597575)) (node (lf 127005338443943) (lf 864770297587728400) (lf 9003001997752602951730) (lf 127005338443943)) (node (lf 1843407) (lf 14630748250) (lf 1843407) (lf 1843407)) (node (lf 66528306159701) (lf 860288695306485802) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 85771370446980) (lf 107215269134360) (lf 8707809040083765051412) (lf 85771370446980)) (node (lf 1466419) (lf 116553870114840) (lf 120953259130948) (lf 1466419)) (node (lf 6510272597) (lf 8265123229802647207990) (lf 6510272597) (lf 6510272597)) (node (lf 114852675792889672658288700) (lf 1004413779926663224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 16107724912) (lf 90166933372964) (lf 3691192343)) (node (lf 31339772715033) (lf 954848888547082268) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843297) (lf 105012756086796) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 122609103339594) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 1080981569252753494) (lf 909824986230177840) (lf 221207)) (node (lf 1581247) (lf 9150666016837537234984) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 1062972117538930708) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 747674508521160716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3375485) (lf 846758097833033748) (lf 1351813)) (node (lf 31339370061861) (lf 8265105194513416765456) (lf 101162049650744) (lf 31339370061861)) (node (lf 120410953392339) (lf 7896071250339426730030) (lf 120410953392339) (lf 120410953392339)) (node (lf 134706416615636) (lf 122607894986800) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 26939175854093) (lf 107212853116956) (lf 9002758795676143108132) (lf 26939175854093)) (node (lf 33538661834789) (lf 1008911876090232856) (lf 8707854105766852788298) (lf 33538661834789)) (node (lf 104576584825608357357961290) (lf 8855401031261475225664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105567) (lf 990895278490615868) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 117658683621428) (lf 6936741474914936373286) (lf 6107144219)) (node (lf 136901614297257) (lf 95668786282536) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876131) (lf 909804096918732812) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 1098993765584724050) (lf 3408159) (lf 3408159))) (node (node (lf 1826967) (lf 123158389555296) (lf 1062952873400696880) (lf 1826967)) (node (lf 1153027620231151776) (lf 13825065012) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131957302051044) (lf 122606552907812) (lf 131957302051044) (lf 131957302051044)) (node (lf 3260743) (lf 801717704183922700) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384583) (lf 10939924496) (lf 8707664924895688933396) (lf 1384583)) (node (lf 129204361715851) (lf 92362466721816) (lf 909830483788464188) (lf 129204361715851)) (node (lf 51132995624981) (lf 864791188308672564) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131065) (lf 6980100144) (lf 8121131065) (lf 8121131065))) (node (node (lf 10403094675) (lf 783718705078321192) (lf 801730898323456036) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 1117010363385823256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057755) (lf 9150548947436481200212) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 120959097602116) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537050976269) (lf 1116999922186387510) (lf 828753595465138214) (lf 33537050976269)) (node (lf 103916399583387) (lf 8264925063722461151272) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047258149) (lf 1099000914021089292) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 1099008059235991647) (lf 3195179) (lf 3195179))) (node (node (lf 15100813469) (lf 79173158895632) (lf 129749620686896) (lf 15100813469)) (node (lf 6107553867) (lf 116560715481146) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 1062939679261450276) (lf 16040911055) (lf 16040911055)) (node (lf 3342675) (lf 846753702739410956) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155655) (lf 3309923) (lf 8707809035685718540300) (lf 155655)) (node (lf 125355601207458) (lf 117657408552976) (lf 97863514751026) (lf 125355601207458)) (node (lf 7315628045) (lf 123159530176596) (lf 7315628045) (lf 7315628045)) (node (lf 111830139851395719213236274) (lf 1004423674323501094) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13624500363) (lf 89619862355984) (lf 81370840334356) (lf 13624500363)) (node (lf 26941189333009) (lf 16643981336) (lf 6979895364) (lf 26941189333009)) (node (lf 134154714497172) (lf 1080980466318344244) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846250203) (lf 122607492726834) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980840614172431630340) (lf 13826023502) (lf 846766896878944292) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 123155772080156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160135155868) (lf 14966128703) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326211) (lf 14966128710) (lf 3326211) (lf 3326211))) (node (node (lf 103914386137229) (lf 113262784905294) (lf 828755794488393770) (lf 103914386137229)) (node (lf 106115557187741) (lf 7896161319033439420456) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642343) (lf 122605479182356) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408183) (lf 6936714439023520940044) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3539315) (lf 8707601874500905631764) (lf 1335443)) (node (lf 6715398561535624495238) (lf 9150404794865009737744) (lf 846777889579302968) (lf 6715398561535624495238)) (node (lf 1974497) (lf 136355548954736) (lf 1974497) (lf 1974497)) (node (lf 66528305913909) (lf 122606955561002) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301739535) (lf 117660831105048) (lf 1062930883168501780) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 136347495333912) (lf 134148204068932) (lf 92487031301390908245950482)) (node (lf 6510272537) (lf 864793391358541882) (lf 6510272537) (lf 6510272537)) (node (lf 1056891) (lf 101162049855544) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 16644595832) (lf 8117477209723059650596) (lf 12282159251)) (node (lf 35737953542169) (lf 7084387479601361141788) (lf 35737953542169) (lf 35737953542169)) (node (lf 1153045214564941984) (lf 1004400582834143244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326229) (lf 1098989372571549770) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 1117010368419266646) (lf 1098976173398310960) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 105564793733166) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 1004393987374891044) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 801717702841729036) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3506557) (lf 990873288056373268) (lf 1105927)) (node (lf 101716168335525) (lf 8855419019271705673744) (lf 8117477220718175928376) (lf 101716168335525)) (node (lf 133605361377491) (lf 8265069182209072152622) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 12818350128) (lf 8121147447) (lf 8121147447))) (node (node (lf 1225005489071464460) (lf 954870333855924252) (lf 828752495148138532) (lf 1225005489071464460)) (node (lf 64324987412517) (lf 1008919572671741976) (lf 9003002015344788996178) (lf 64324987412517)) (node (lf 121510733439179) (lf 9150593972437638709312) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 1062972120223285308) (lf 2056415) (lf 2056415))) (node (node (lf 10537361555) (lf 123156241842228) (lf 91264028901414) (lf 10537361555)) (node (lf 136352328261814) (lf 105564391079976) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892515) (lf 1004418175020449804) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 122610311299164) (lf 3178789) (lf 3178789))) (node (node (lf 2214830105) (lf 136352529088632) (lf 6979878960) (lf 2214830105)) (node (lf 581699) (lf 15033172020) (lf 581699) (lf 581699)) (node (lf 15906717924) (lf 909832139095752740) (lf 15906717924) (lf 15906717924)) (node (lf 3244363) (lf 828739301813977100) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1384593) (lf 878301992559493136) (lf 828743699994705940) (lf 1384593)) (node (lf 1053944578863022218) (lf 963862685005709336) (lf 1062952873400762428) (lf 1053944578863022218)) (node (lf 6241820741) (lf 1080963973643681844) (lf 6241820741) (lf 6241820741)) (node (lf 136905775554745) (lf 134155384815664) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161207443) (lf 963877533915988008) (lf 801730900605157412) (lf 14161207443)) (node (lf 31339772796967) (lf 1080987063388209176) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 1008922873085821012) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 6980100164) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127537679366701088780) (lf 963877535123947578) (lf 9002857875967457067046) (lf 85837127537679366701088780)) (node (lf 9224227824150620029098) (lf 864783491727261736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 860278798225293332) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 666609713886167052) (lf 3326251) (lf 3326251))) (node (node (lf 303139) (lf 8855139796094808195088) (lf 828760192534904882) (lf 303139)) (node (lf 99740291233317385788735498) (lf 12483264570) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1099000915631702052) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 909804095509397516) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 1062926485121990668) (lf 1106053)) (node (lf 30239724216359) (lf 136349106503696) (lf 1098976173398474802) (lf 30239724216359)) (node (lf 43435743043599) (lf 119861129461846) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 1062954526560845862) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946296333) (lf 1335320) (lf 1098959680724058132) (lf 1946296333)) (node (lf 62125695688721) (lf 864786790262095896) (lf 990902974870536260) (lf 62125695688721)) (node (lf 5839151175) (lf 119855089664052) (lf 5839151175) (lf 5839151175)) (node (lf 68727732084845) (lf 1098983324385181746) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 117108525670533) (lf 14362894422) (lf 909817289648930852) (lf 117108525670533)) (node (lf 1515577) (lf 783712100559470620) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1004384090159480844) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 134153237332038) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 1008922877850550356) (lf 909820588183814186) (lf 6936696433977169445004)) (node (lf 105565801365660) (lf 8043744278822639026216) (lf 105565801365660) (lf 105565801365660)) (node (lf 108807751488355205487820840) (lf 945837291984273428) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522871) (lf 7748371178268217606156) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 6936723450620822208532) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8855301925681393827856) (lf 101159767932984) (lf 8486322024707295297670)) (node (lf 1728595) (lf 837765192095268910) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 1004413778987139114) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956875) (lf 131952334995480) (lf 6567788577942053109796) (lf 9731956875)) (node (lf 1089973376620322978) (lf 1008906378532012056) (lf 1098989367538040902) (lf 1089973376620322978)) (node (lf 8120868889) (lf 1080966173472718906) (lf 8120868889) (lf 8120868889)) (node (lf 1007735) (lf 1099000916973879352) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 927848737299611694) (lf 8707809048879858073636) (lf 14429905047)) (node (lf 66524279119897) (lf 864776898684125212) (lf 66524279119897) (lf 66524279119897)) (node (lf 876647) (lf 846753702135431180) (lf 876647) (lf 876647)) (node (lf 3473689) (lf 1004423677276291154) (lf 3473689) (lf 3473689))) (node (node (lf 1564833) (lf 1080983770423492698) (lf 990893079265738800) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 119858445107246) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250155) (lf 860285396368900132) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 909804095509233676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 6789203541226405904404) (lf 4765048839)) (node (lf 101166412513444) (lf 1116971880747565072) (lf 8707809059874974351416) (lf 101166412513444)) (node (lf 8929206032956583854226) (lf 9150548926545760272430) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 14965850160) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 1080953531236483100) (lf 909817289648767012) (lf 1187981)) (node (lf 64325524332597) (lf 981901273039798296) (lf 1099008059235991656) (lf 64325524332597)) (node (lf 121510733373595) (lf 954876379022393422) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 6375915588) (lf 2023615) (lf 2023615))) (node (node (lf 12550627475) (lf 878307492667850806) (lf 91266444820518) (lf 12550627475)) (node (lf 33539064487979) (lf 119858042454056) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 105012756545548) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 1099000919389798492) (lf 3309861) (lf 3309861))) (node (node (lf 2214797329) (lf 79168327057424) (lf 990902974870536240) (lf 2214797329)) (node (lf 1728707) (lf 105565330604086) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 1004418176631062564) (lf 7584210991) (lf 7584210991)) (node (lf 3440975) (lf 8117396131735627300876) (lf 3440975) (lf 3440975)))) (node (node (node (lf 5033271307) (lf 927848735286345744) (lf 8707691946493453205524) (lf 5033271307)) (node (lf 25841409253391) (lf 92367298560024) (lf 8117477222917199183932) (lf 25841409253391)) (node (lf 5704818709) (lf 963872580610506804) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315284664) (lf 1004406082942500914) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7748434236364146507923) (lf 92369916493864) (lf 828752495953510436) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 131949717749784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 9150566962934502342742) (lf 6510321693) (lf 6510321693)) (node (lf 17249018081) (lf 129757338239044) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736230924) (lf 1008911880586788928) (lf 91266444984358) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 981877083783725096) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 122605479002132) (lf 15906676901) (lf 15906676901)) (node (lf 3211569) (lf 666609715228344332) (lf 3211569) (lf 3211569))) (node (node (lf 1351843) (lf 7084306408210998558736) (lf 9002839868166017318962) (lf 1351843)) (node (lf 1053955576127045770) (lf 119859653066816) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695729) (lf 860285396503117862) (lf 62129722695729) (lf 62129722695729)) (node (lf 3490139) (lf 1062926485121695756) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 6567779561946705330196) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 8264925050528321617936) (lf 9002920932959310135346) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 14362312790) (lf 16040714443) (lf 16040714443)) (node (lf 16846315699) (lf 1099000915765919782) (lf 16846315699) (lf 16846315699))) (node (node (lf 702640716170477700) (lf 13086654488) (lf 8707773011286746021908) (lf 702640716170477700)) (node (lf 62126769446929) (lf 1116988373152940056) (lf 990907372917112900) (lf 62126769446929)) (node (lf 135254830145746) (lf 8265006136212335362102) (lf 135254830145746) (lf 135254830145746)) (node (lf 68727329235005) (lf 105015709040696) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 116558232961156) (lf 15033720928) (lf 1062939679261229092) (lf 116558232961156)) (node (lf 66524279136309) (lf 8264925057125391384604) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 860278797688422412) (lf 1843423) (lf 1843423)) (node (lf 3440913) (lf 990902975072010314) (lf 3440913) (lf 3440913))) (node (node (lf 8117414155484147122316) (lf 116561319788628) (lf 9003074050948594499626) (lf 8117414155484147122316)) (node (lf 532543) (lf 963862687556223016) (lf 532543) (lf 532543)) (node (lf 13282196226605860028456) (lf 105013293416468) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440955) (lf 9002749775282748817420) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 6936741465019331723284) (lf 4630683653)) (node (lf 57727112241189) (lf 9150512881256066826256) (lf 101162049634360) (lf 57727112241189)) (node (lf 102157552558725185994768402) (lf 95665833541678) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641205973) (lf 1098983323848310826) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222791) (lf 10939760664) (lf 7453232293481722200100) (lf 11745222791)) (node (lf 33538930286643) (lf 927847081589604376) (lf 945866979402203210) (lf 33538930286643)) (node (lf 1549304248285167640) (lf 8855392024062220468288) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 115457138689183988937637950) (lf 122608163536956) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3825410069) (lf 1008913530592428078) (lf 1062939679261524004) (lf 3825410069)) (node (lf 66524279021593) (lf 8855401011470265925660) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 122604942295052) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 1062964973599031378) (lf 3473693) (lf 3473693))) (node (node (lf 1564827) (lf 1080987068958376032) (lf 103358656905264) (lf 1564827)) (node (lf 141300197728441) (lf 11677958190) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584194667) (lf 1004403882979688484) (lf 7584194667) (lf 7584194667)) (node (lf 3342661) (lf 1098955282677366796) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 1335363) (lf 7453286327881157722132) (lf 1368199)) (node (lf 10994736874783047434250) (lf 1008892084880637976) (lf 1062950674377801784) (lf 10994736874783047434250)) (node (lf 5704933445) (lf 9150593962542034059310) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 122609640030256) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 89620667662364) (lf 1098968476816900132) (lf 3422724115)) (node (lf 33538661720085) (lf 116556554731544) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029609626) (lf 1117005965608026190) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 122609103093828) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 1008913531129298998) (lf 801731997700866086) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 11275305000) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 1062926485121916940) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 134153237332072) (lf 3227943) (lf 3227943))) (node (node (lf 6509830161) (lf 963849490866044944) (lf 1062964968028782640) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 131953610063926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 105014367158308) (lf 16175194319) (lf 16175194319)) (node (lf 3162451) (lf 846753700323491852) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597722763) (lf 963877532305375248) (lf 7453331363877431509012) (lf 9597722763)) (node (lf 131403384971407) (lf 12482723864) (lf 990895279094595644) (lf 131403384971407)) (node (lf 64327672045589) (lf 963875879145439284) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 122607492431922) (lf 2056315) (lf 2056315))) (node (node (lf 29139004497941) (lf 1597492) (lf 828752498369429540) (lf 29139004497941)) (node (lf 101717107957911) (lf 10469408796) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369885) (lf 9150593986731289870426) (lf 8389369885) (lf 8389369885)) (node (lf 17248821441) (lf 111057050353734) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386186381) (lf 1116999922857476160) (lf 909818391173873702) (lf 103914386186381)) (node (lf 33539064504349) (lf 7084369471799921393704) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449944167) (lf 828743701672427540) (lf 7449944167) (lf 7449944167)) (node (lf 3195187) (lf 8117234002149041668108) (lf 3195187) (lf 3195187))) (node (node (lf 1351717) (lf 9150341744470226436112) (lf 8117414167024857743410) (lf 1351717)) (node (lf 7315480645) (lf 12885917760) (lf 7315480645) (lf 7315480645)) (node (lf 17248952557) (lf 105014501081126) (lf 17248952557) (lf 17248952557)) (node (lf 3408225) (lf 1062926485121712140) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 8707773006888699510796) (lf 90117)) (node (lf 10773348927598900822020) (lf 105562780467216) (lf 909824986230325298) (lf 10773348927598900822020)) (node (lf 7315628101) (lf 13825441870) (lf 7315628101) (lf 7315628101)) (node (lf 7852679219) (lf 945860936248999974) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 1080953530431176720) (lf 909808493555908628) (lf 13624270987)) (node (lf 1071961176664227982) (lf 14630469656) (lf 9003074060844199149628) (lf 1071961176664227982)) (node (lf 134705007206549) (lf 981897974504865844) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255135803) (lf 1004423675128807474) (lf 8255135803) (lf 8255135803))) (node (node (lf 83417800140907063963435012) (lf 12886237248) (lf 7453331372673524531236) (lf 83417800140907063963435012)) (node (lf 135801968418983) (lf 116558702215196) (lf 135801968418983) (lf 135801968418983)) (node (lf 123160135155924) (lf 122606552866852) (lf 123160135155924) (lf 123160135155924)) (node (lf 3260675) (lf 120952655151174) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682645) (lf 1080977173353726030) (lf 93465468076074) (lf 121506840682645)) (node (lf 68723839311901) (lf 8265006128515753967656) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 81370236354580) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 738667307924226060) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3482023) (lf 7453223277486374420500) (lf 1204363)) (node (lf 100616656707719) (lf 927820693310439440) (lf 1062947375842918450) (lf 100616656707719)) (node (lf 1974479) (lf 131956428636256) (lf 1974479) (lf 1974479)) (node (lf 68727329415221) (lf 860290894329774122) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85771571798148) (lf 113262784528408) (lf 9002956945263654748180) (lf 85771571798148)) (node (lf 32439284441139) (lf 117653515960344) (lf 1062970465587003460) (lf 32439284441139)) (node (lf 8120885333) (lf 9150666024534118629430) (lf 8120885333) (lf 8120885333)) (node (lf 114852675792889672121417788) (lf 1004418177973239864) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 16643981347) (lf 1062939679261245476) (lf 5838675991)) (node (lf 66524279136297) (lf 981870486713958428) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 122604942131212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195157) (lf 1062960575552520266) (lf 3195157) (lf 3195157))) (node (node (lf 221199) (lf 1080981571400237142) (lf 990889780730806320) (lf 221199)) (node (lf 1564859) (lf 11677368366) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 1098983322371915796) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 747674510937079820) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 81368424251412) (lf 10000375941)) (node (lf 57727649128485) (lf 8855401004873196158992) (lf 1062950674377523256) (lf 57727649128485)) (node (lf 133605092925651) (lf 8265006131814288850990) (lf 133605092925651) (lf 133605092925651)) (node (lf 136355885383892) (lf 105015977410608) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1224996691971784716) (lf 878301993364799516) (lf 6936741473815424745508) (lf 1224996691971784716)) (node (lf 33538661834773) (lf 1080969471201902616) (lf 1062960569982451786) (lf 33538661834773)) (node (lf 104575551798932480008470554) (lf 9150548936441364922432) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105535) (lf 1004423675799896124) (lf 2105535) (lf 2105535))) (node (node (lf 3959644179) (lf 117660831105076) (lf 801731996492890150) (lf 3959644179)) (node (lf 136902151184553) (lf 11274715176) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925351) (lf 1004413776973873164) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 1099000918718709842) (lf 3440927) (lf 3440927))) (node (node (lf 1826959) (lf 1117024659922944112) (lf 1098981670956531760) (lf 1826959)) (node (lf 1153027620231119008) (lf 14227767348) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131957302051044) (lf 105014366879780) (lf 131957302051044) (lf 131957302051044)) (node (lf 3293511) (lf 7748434228663000907788) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342585989) (lf 13087408144) (lf 9002812830075578630164) (lf 11342585989)) (node (lf 837765199679471754) (lf 819747494782369816) (lf 945859281344299068) (lf 837765199679471754)) (node (lf 64327135158341) (lf 954863182198259764) (lf 64327135158341) (lf 64327135158341)) (node (lf 8658034793) (lf 129757338239024) (lf 8658034793) (lf 8658034793))) (node (node (lf 12013707411) (lf 92369915904040) (lf 7453286336677250744356) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1008926169741606936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332555816989) (lf 963886876812034132) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 120952655151172) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 100066497888310) (lf 828753597881057318) (lf 51129237020685)) (node (lf 138001394393259) (lf 8855220874082240544808) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852630117) (lf 860277698713649172) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 1099008066416705644) (lf 3244331) (lf 3244331))) (node (node (lf 12953329809) (lf 85771570872336) (lf 134148204068912) (lf 12953329809)) (node (lf 7181295691) (lf 123157785346106) (lf 7181295691) (lf 7181295691)) (node (lf 16040911023) (lf 1062972118612672548) (lf 16040911023) (lf 16040911023)) (node (lf 3178841) (lf 8707709956493916209164) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 9002956940865608237068) (lf 155659)) (node (lf 1026913085091496068) (lf 119856431841296) (lf 1062947375842623538) (lf 1026913085091496068)) (node (lf 1495254456089526284) (lf 131955623329876) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16577896691) (lf 105014501376038) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 107212048400400) (lf 1062930883168206868) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 1015832) (lf 129749620408388) (lf 62125695688745)) (node (lf 1098999269653364884) (lf 116556554731572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846250171) (lf 1062954527366152242) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840616371454885892) (lf 14228414548) (lf 8707709969688055742500) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 131951865233436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510666338460) (lf 12818645087) (lf 121510666338460) (lf 121510666338460)) (node (lf 3350935) (lf 129755190755398) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 963886881576763476) (lf 8707691958588081111082) (lf 121506572181645)) (node (lf 105565801365660) (lf 8265096200508301541416) (lf 105565801365660) (lf 105565801365660)) (node (lf 66528037642341) (lf 909808494965243924) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424567) (lf 738667309266403340) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3178869) (lf 9002749779680795328532) (lf 1597587)) (node (lf 8486322024707362447522) (lf 837748703850086416) (lf 846777891995222072) (lf 8486322024707362447522)) (node (lf 1843345) (lf 16107143280) (lf 1843345) (lf 1843345)) (node (lf 68727329300533) (lf 105014769532970) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5301723147) (lf 119859854393368) (lf 1098959680724336660) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 864791188308672536) (lf 1099008059235991620) (lf 92487031319405306755432466)) (node (lf 8120885273) (lf 8265069188806141919290) (lf 8120885273) (lf 8120885273)) (node (lf 1056887) (lf 1062954527768805432) (lf 1056887) (lf 1056887))) (node (node (lf 14429642899) (lf 1335420) (lf 909817291662245924) (lf 14429642899)) (node (lf 66524816023605) (lf 8855274910680699322396) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 860288693293219852) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 1098989367538212938) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 117660831416406) (lf 846777889042399280) (lf 1319067)) (node (lf 35738222010417) (lf 113261375242286) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040943819) (lf 860280998322323492) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 828739301008605196) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 81370840170516) (lf 2617368583)) (node (lf 11342766245) (lf 8855446040869469945872) (lf 909828286778523704) (lf 11342766245)) (node (lf 8929206034056162730178) (lf 7896161322331974303790) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 6375899184) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 963877533110681628) (lf 846766893926055972) (lf 9731956877)) (node (lf 64324987412501) (lf 1117005965339246616) (lf 9003074072938827055186) (lf 64324987412501)) (node (lf 138003542139091) (lf 9150666030031676768320) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 1098981670956818492) (lf 2056383) (lf 2056383))) (node (node (lf 10537361547) (lf 123158389325876) (lf 91264163119142) (lf 10537361547)) (node (lf 136351858475176) (lf 113260972589096) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990891) (lf 990896930777956364) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 1062970465587028060) (lf 3195173) (lf 3195173))) (node (node (lf 2214830097) (lf 702640708586242064) (lf 129749620391984) (lf 2214830097)) (node (lf 614467) (lf 16107044916) (lf 614467) (lf 614467)) (node (lf 16108069092) (lf 1004413778584485924) (lf 16108069092) (lf 16108069092)) (node (lf 3391821) (lf 828739301948194828) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92368641507460) (lf 837759150552727568) (lf 7453313349478921994260) (lf 92368641507460)) (node (lf 8633913991695749628042) (lf 1008898681950502936) (lf 1098981670956597308) (lf 8633913991695749628042)) (node (lf 7852499029) (lf 1116992771199516724) (lf 7852499029) (lf 7852499029)) (node (lf 141303956283577) (lf 860288695843356722) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013756563) (lf 1008898686447255592) (lf 8707664933691781955620) (lf 12013756563)) (node (lf 30239992635415) (lf 1117015860944044056) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321749) (lf 9150666041026793046100) (lf 6510321749) (lf 6510321749)) (node (lf 8657969217) (lf 14966128708) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 1008913531397734458) (lf 91264163282982) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 927833887449972776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 860280997248581652) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 6567707499954620760076) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 92368640737296) (lf 7453313365971596410930) (lf 319523)) (node (lf 129207314800843) (lf 113262583201856) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 860280998456541222) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391835) (lf 945832893065232396) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 9003074034455920082956) (lf 1138821)) (node (lf 30239724199943) (lf 9664692240) (lf 7748542335944778924082) (lf 30239724199943)) (node (lf 12322920488879339946054) (lf 123159664394326) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880275) (lf 1062972118746890278) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 1597464) (lf 7748542319452104507412) (lf 9887580933094851559428)) (node (lf 35737416572945) (lf 963865983540641816) (lf 111057654333508) (lf 35737416572945)) (node (lf 5839151127) (lf 7822257256844736544822) (lf 5839151127) (lf 5839151127)) (node (lf 68727732084797) (lf 1099000916571226162) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85771907383428) (lf 14631067738) (lf 945846087204765732) (lf 85771907383428)) (node (lf 35737953558581) (lf 6862972507520915324956) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 860277698176778252) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 134148203995206) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 1080980471888609364) (lf 93465468239914) (lf 8117288054694580748428)) (node (lf 12685099164) (lf 8265105207707556298792) (lf 12685099164) (lf 12685099164)) (node (lf 13282160193960349040680) (lf 1004418175557320724) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211577) (lf 8117306059743079727116) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 747678908983590932) (lf 2483134469)) (node (lf 1384489) (lf 9150449830861283524624) (lf 909828284765208632) (lf 1384489)) (node (lf 50033618231379) (lf 864786790262145070) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 945860936517435434) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956871) (lf 131954482479128) (lf 6789149506826970382372) (lf 9731956871)) (node (lf 1089971177395601554) (lf 1080963973643681816) (lf 1098993765584617542) (lf 1089971177395601554)) (node (lf 8120967193) (lf 9150512907644345892928) (lf 8120967193) (lf 8120967193)) (node (lf 1007727) (lf 105015977476156) (lf 1007727) (lf 1007727))) (node (node (lf 963870385950048390) (lf 954870335063883822) (lf 990882084955062308) (lf 963870385950048390)) (node (lf 35737953443865) (lf 8265069172313467502620) (lf 35737953443865) (lf 35737953443865)) (node (lf 942183) (lf 1004406080392364044) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 115461539561554) (lf 3375389) (lf 3375389))) (node (node (lf 1826977) (lf 1117012567442522202) (lf 101162049536048) (lf 1826977)) (node (lf 96718788228421268288176160) (lf 123156980039726) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15772246187) (lf 1004400584444756004) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 990868890009862156) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9666409167489918418951) (lf 3441023) (lf 6936777493816350752788) (lf 9666409167489918418951)) (node (lf 1400875) (lf 10469212184) (lf 9002956965054864048184) (lf 1400875)) (node (lf 8929206034056095482002) (lf 8265123225404600696878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 111063492804656) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 1080971123422527516) (lf 990882084149395492) (lf 10805715085)) (node (lf 31339638464533) (lf 1008922871206674456) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 8043744299713359953998) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 14965850180) (lf 1958111) (lf 1958111))) (node (node (lf 14698111123) (lf 954870335600754742) (lf 1062940778772693030) (lf 14698111123)) (node (lf 32439015923739) (lf 123156577386536) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 76972794044428) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 129755190755432) (lf 3326245) (lf 3326245))) (node (node (lf 4362346521) (lf 819734300642705424) (lf 111057654333488) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 116560447045686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449731119) (lf 990896932388569124) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 828739304229896204) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885804043) (lf 954852740864573456) (lf 9002839851673342902292) (lf 2885804043)) (node (lf 61026049810471) (lf 11677319192) (lf 909830485801779260) (lf 61026049810471)) (node (lf 7852433429) (lf 1080966172666970164) (lf 7852433429) (lf 7852433429)) (node (lf 136905708437688) (lf 97861098790962) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1220629) (lf 11678277678) (lf 828752496087728164) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 136347764326424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 8855446079352376918102) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018049) (lf 134153237332036) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 1080969474624847936) (lf 1062940778772856870) (lf 86322065875085)) (node (lf 35738222026805) (lf 1008898681950601256) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547813) (lf 860285395295158292) (lf 16443547813) (lf 16443547813)) (node (lf 3244337) (lf 666609715362562060) (lf 3244337) (lf 3244337))) (node (node (lf 1368227) (lf 7822176171160722800656) (lf 846774591044419634) (lf 1368227)) (node (lf 1053962173196812426) (lf 123158187999296) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 1004400584578973734) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539291) (lf 1098955282677530636) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 6789140490831622602772) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 8855220860888101011472) (lf 9002956961756329164850) (lf 88859811120682653817520134)) (node (lf 13893197967) (lf 123159932829786) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 105014769352746) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 107214597963800) (lf 9002920916466635718676) (lf 702640716170477700)) (node (lf 11215908654132681310224) (lf 100059182432280) (lf 115455700910148) (lf 11215908654132681310224)) (node (lf 122060220809366) (lf 8855301946572114755638) (lf 122060220809366) (lf 122060220809366)) (node (lf 68726792364093) (lf 122607895085112) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 954848892909928580) (lf 15033172035) (lf 1098968476817063972) (lf 954848892909928580)) (node (lf 35737953558569) (lf 837755296490618908) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 1004393985764278284) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 1004423676739420234) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615890572) (lf 981902379597906006) (lf 828760191729549360) (lf 8117414157133615890572)) (node (lf 516155) (lf 8855446054063609479208) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 81370840555540) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 747674507178983436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 9002776801278559600660) (lf 4630814725)) (node (lf 31339370061863) (lf 7896161305839299887120) (lf 1062950674377506872) (lf 31339370061863)) (node (lf 102158438002440724053245970) (lf 7084369475098456277038) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498644) (lf 105015306240048) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892968591) (lf 13087244312) (lf 8117315080136474017828) (lf 13892968591)) (node (lf 31339638579237) (lf 954868679756480536) (lf 8707809069770579001418) (lf 31339638579237)) (node (lf 1549304248956256280) (lf 9150539929242110165056) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2105595) (lf 909830485197799484) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345598996) (lf 1116999921649516590) (lf 1098968476817358884) (lf 10330428900450345598996)) (node (lf 94300641436780481642561560) (lf 8265123215508996046876) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1925349) (lf 76972189859852) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 1062964968028889170) (lf 3490077) (lf 3490077))) (node (node (lf 1826971) (lf 1117015863829921888) (lf 909830483788398640) (lf 1826971)) (node (lf 869299194305118368) (lf 12214255668) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8389501035) (lf 860290893927120932) (lf 8389501035) (lf 8389501035)) (node (lf 3162439) (lf 6789203536828359393292) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 107212047581200) (lf 7748434233061047418900) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 85770228695064) (lf 1098979471933636664) (lf 10994736881380117200906)) (node (lf 7852433491) (lf 9150666020136072118318) (lf 7852433491) (lf 7852433491)) (node (lf 2039929) (lf 120959097602096) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 107212853706780) (lf 6789203550022498926628) (lf 5570207763)) (node (lf 64325524299813) (lf 981902372551442456) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956382669815962) (lf 8043744303011894837332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 115454224400447) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 1080963977066709046) (lf 7453286337776762372134) (lf 1286173)) (node (lf 103916399648939) (lf 783718697629237288) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 1062972117002059788) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 134148204068959) (lf 3309863) (lf 3309863))) (node (node (lf 6510092321) (lf 1008885487810838544) (lf 1098993765584617520) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 136351656640566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194287) (lf 90166933577764) (lf 16175194287) (lf 16175194287)) (node (lf 3195219) (lf 846753700457709580) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10403029131) (lf 981874338628845584) (lf 846758100785922068) (lf 10403029131)) (node (lf 131403384938639) (lf 12885426200) (lf 8707854098070271393852) (lf 131403384938639)) (node (lf 64327135043605) (lf 1008911876090232884) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615731) (lf 105015306403890) (lf 8389615731) (lf 8389615731))) (node (node (lf 46731190542357) (lf 12215148598) (lf 8707691955289546227748) (lf 46731190542357)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890978005) (lf 1008926171620704346) (lf 123709890978005) (lf 123709890978005)) (node (lf 1157561459784024256) (lf 122609103093830) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 121506572230797) (lf 105564056027200) (lf 1062940778773151782) (lf 121506572230797)) (node (lf 68723570860085) (lf 7822239234749645635624) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 1004403881905946644) (lf 7047274567) (lf 7047274567)) (node (lf 3227955) (lf 666609717644263436) (lf 3227955) (lf 3227955))) (node (node (lf 10773132748219717271556) (lf 95667175669776) (lf 846774593460338738) (lf 10773132748219717271556)) (node (lf 5033730061) (lf 116562057658446) (lf 5033730061) (lf 5033730061)) (node (lf 140753663541484) (lf 122606687125542) (lf 140753663541484) (lf 140753663541484)) (node (lf 3440993) (lf 1098955282677547020) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 9002920912068589207564) (lf 155653)) (node (lf 125905424130181) (lf 113259361976336) (lf 945853783786160178) (lf 125905424130181)) (node (lf 6241689613) (lf 117661971955796) (lf 6241689613) (lf 6241689613)) (node (lf 8255332403) (lf 1004418176765280294) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476885643) (lf 1116982327450206224) (lf 945837291111743508) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 15033171992) (lf 111055641034820) (lf 8781505959233624260750)) (node (lf 134155184283858) (lf 113258019799092) (lf 134155184283858) (lf 134155184283858)) (node (lf 16846315739) (lf 105015306682418) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980732527781374738436) (lf 13087801408) (lf 7748479277853414228004) (lf 83418980732527781374738436)) (node (lf 135801968418967) (lf 117658213859356) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008927827197329564) (lf 14965792816) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3285391) (lf 122610311200838) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638221) (lf 1117005970372755534) (lf 6936777505910978658346) (lf 103914654638221)) (node (lf 68723570810909) (lf 8855301938875533361192) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 122605479165972) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 6567779557548658819084) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3506545) (lf 7748371182666264117268) (lf 1335435)) (node (lf 100617059360903) (lf 954842291477315600) (lf 1098976173398753330) (lf 100617059360903)) (node (lf 1695889) (lf 136354475212896) (lf 1695889) (lf 1695889)) (node (lf 68727597867093) (lf 105014769516586) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 116561319460888) (lf 990873288862040084) (lf 1171471)) (node (lf 63225610018867) (lf 123151745187864) (lf 1098999263142838340) (lf 63225610018867)) (node (lf 5839167513) (lf 8855301948771138011194) (lf 5839167513) (lf 5839167513)) (node (lf 114852565098911132447113276) (lf 1004423675531460664) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3691175955) (lf 16644333688) (lf 1098968476817080356) (lf 3691175955)) (node (lf 66524279136281) (lf 1080949679992504348) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821469) (lf 860285394758287372) (lf 17248821469) (lf 17248821469)) (node (lf 3277077) (lf 1062960569982378058) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 1117010363385823267) (lf 97863514603568) (lf 778267)) (node (lf 1564855) (lf 100067235512366) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 1099000914557960212) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 8707610877302113878028) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 909808493555744788) (lf 11074117765)) (node (lf 57728185999397) (lf 9150548910053085855760) (lf 1098979471933358136) (lf 57728185999397)) (node (lf 118211795902611) (lf 8855301942174068244526) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 103360468844592) (lf 2023543) (lf 2023543))) (node (node (lf 10035244966473436872716) (lf 864780749122306076) (lf 8707628904894762926116) (lf 10035244966473436872716)) (node (lf 64325524299827) (lf 1116998268757737496) (lf 1098989367538286666) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 9150566950839874437184) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 105015977771068) (lf 2056439) (lf 2056439))) (node (node (lf 3959644171) (lf 119857706909748) (lf 828753594659766310) (lf 3959644171)) (node (lf 105565532897448) (lf 100066832859176) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990887) (lf 945860934504169484) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 120959097700444) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627507527822) (lf 1117024662070427760) (lf 111055641018416) (lf 8191210140627507527822)) (node (lf 1597507) (lf 14362001460) (lf 1597507) (lf 1597507)) (node (lf 131957302051044) (lf 90166329393188) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342663) (lf 9002812825677532119052) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187973) (lf 878297594512916496) (lf 6936804515414115024916) (lf 1187973)) (node (lf 1053944579064422562) (lf 864783491727163416) (lf 990895278289092668) (lf 1053944579064422562)) (node (lf 46734814781461) (lf 963870381587218484) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121032761) (lf 134153237332016) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161191059) (lf 864783498371137576) (lf 7748434241857140441124) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 1117012562409111576) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8389369947) (lf 8855446078252865290324) (lf 8389369947) (lf 8389369947)) (node (lf 8658034785) (lf 122610311200836) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569877) (lf 107214598537270) (lf 8707691956389057855526) (lf 51131384569877)) (node (lf 138001260109995) (lf 9150368779262130241576) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 738671709124853780) (lf 7315693637) (lf 7315693637)) (node (lf 3260715) (lf 6051198665889813790732) (lf 3260715) (lf 3260715))) (node (node (lf 15101075617) (lf 7600761199080276983824) (lf 1099008059235991600) (lf 15101075617)) (node (lf 7181393995) (lf 131953878499386) (lf 7181393995) (lf 7181393995)) (node (lf 16040714415) (lf 1098983323445657636) (lf 16040714415) (lf 16040714415)) (node (lf 3211609) (lf 9002857861673805905932) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 286739) (lf 3178857) (lf 990868890815528972) (lf 286739)) (node (lf 125355399856260) (lf 123154966773776) (lf 1098976173398458418) (lf 125355399856260)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 91266445205542) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 107212852920344) (lf 1098959680724041748) (lf 1155085)) (node (lf 35737416622097) (lf 95661001654296) (lf 134148203790404) (lf 35737416622097)) (node (lf 134155184283796) (lf 981902372551442484) (lf 134155184283796) (lf 134155184283796)) (node (lf 16846119099) (lf 1062947375842844722) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840616371656237060) (lf 14228676692) (lf 9002857874867945439268) (lf 83418980840616371656237060)) (node (lf 9076653869361651826838) (lf 136349911810076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160135106716) (lf 860268902083624972) (lf 123160135106716) (lf 123160135106716)) (node (lf 3457287) (lf 129749620613190) (lf 3457287) (lf 3457287))) (node (node (lf 121508719730837) (lf 981901277938794580) (lf 9002857878166480322602) (lf 121508719730837)) (node (lf 12886450362) (lf 8855392010868080934952) (lf 12886450362) (lf 12886450362)) (node (lf 66528037642281) (lf 1004413777510744084) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473719) (lf 738667309400621068) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 747678905225494548) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 7822284257551779889168) (lf 8707709980683172020280) (lf 8486285992611741450374)) (node (lf 1974417) (lf 16644014200) (lf 1974417) (lf 1974417)) (node (lf 68727329169461) (lf 122606955577386) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301723143) (lf 123156241842200) (lf 9003074038853966594068) (lf 5301723143)) (node (lf 133603213631667) (lf 954863182198259736) (lf 111057654333510) (lf 133603213631667)) (node (lf 8120967253) (lf 8265123232001670463546) (lf 8120967253) (lf 8120967253)) (node (lf 1056879) (lf 1062972119954849848) (lf 1056879) (lf 1056879))) (node (node (lf 12282159239) (lf 1597564) (lf 8707773020082839044132) (lf 12282159239)) (node (lf 31339638497305) (lf 837755300919853084) (lf 31339638497305) (lf 31339638497305)) (node (lf 876645) (lf 1004403881369075724) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 1099000918181838922) (lf 3408153) (lf 3408153))) (node (node (lf 1319063) (lf 1008926176385433690) (lf 101159633616944) (lf 1319063)) (node (lf 96716463925156082222497824) (lf 116559910174766) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040943787) (lf 90164181729316) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 846753699786522636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 1062930883168043028) (lf 4764852231)) (node (lf 12416524455) (lf 9150593946049359642640) (lf 8707773031077955321912) (lf 12416524455)) (node (lf 8043744303020015894674) (lf 8265096203806836424750) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 14965833776) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187983) (lf 981891931620196380) (lf 90164517273636) (lf 1187983)) (node (lf 33538930286629) (lf 113258019799064) (lf 1062970465587101788) (lf 33538930286629)) (node (lf 121510733439131) (lf 1116998269026631744) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 1099000917242314812) (lf 2023663) (lf 2023663))) (node (node (lf 12550643867) (lf 10939760692) (lf 909818389160394790) (lf 12550643867)) (node (lf 136352328261800) (lf 116559507521576) (lf 136352328261800) (lf 136352328261800)) (node (lf 1925315) (lf 990868890211549196) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 1062972122370768988) (lf 3227941) (lf 3227941))) (node (node (lf 4362346525) (lf 756683904919994384) (lf 134148203774000) (lf 4362346525)) (node (lf 680003) (lf 16643981364) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 945860936114782244) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 7453313345080875483148) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1138699) (lf 864780748316999696) (lf 7748461254658811691028) (lf 1138699)) (node (lf 1433647) (lf 1080956277062172696) (lf 909830483788480572) (lf 1433647)) (node (lf 6241820693) (lf 864793387331960884) (lf 6241820693) (lf 6241820693)) (node (lf 140754200477940) (lf 1004403883919212594) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161240211) (lf 1008913530189774888) (lf 9002812838871671652388) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 123153624596504) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057749) (lf 8265123247394833252438) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 129755190755396) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280076) (lf 1080966176089964602) (lf 909818389160558630) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 954855485616848936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 105013292957716) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 6789068428839538032652) (lf 3506479) (lf 3506479))) (node (node (lf 352291) (lf 6420223621556246741008) (lf 828760194950823986) (lf 352291)) (node (lf 1053962173398212802) (lf 116561118134336) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856913457) (lf 105014500917286) (lf 62129856913457) (lf 62129856913457)) (node (lf 3440987) (lf 990868890010025996) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 6125057704176870785044) (lf 1204357)) (node (lf 56628540203047) (lf 783705503489703952) (lf 909824988243640370) (lf 56628540203047)) (node (lf 12322920488879339945998) (lf 131955757547606) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 1098983323579875366) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 107214061027352) (lf 8117477200926966628372) (lf 86321394720907)) (node (lf 62126769446953) (lf 1008901980485435416) (lf 1062960569982206020) (lf 62126769446953)) (node (lf 7986667591) (lf 7822284278442500816950) (lf 7986667591) (lf 7986667591)) (node (lf 68727329366109) (lf 860290895269298232) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 954848892909928580) (lf 14631329882) (lf 990882084149559332) (lf 954848892909928580)) (node (lf 31339772813353) (lf 7084333436405832597532) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 738667311078342668) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 134155384815686) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 1117009268907638868) (lf 909820590197129258) (lf 8117414157133615939732)) (node (lf 12886450332) (lf 8855401018067335692328) (lf 12886450332) (lf 12886450332)) (node (lf 13282196222757368004648) (lf 990873288258060308) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359035) (lf 738667311682322444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 8707610881700160389140) (lf 4630618117)) (node (lf 26940786663461) (lf 8043708236831480463376) (lf 945857082321043512) (lf 26940786663461)) (node (lf 50033618214931) (lf 963865983540690990) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187076642734132) (lf 1004423674591936554) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745239183) (lf 136350381572120) (lf 6936723459416915230756) (lf 11745239183)) (node (lf 1089973376418857106) (lf 1116992771199516696) (lf 129749620686918) (lf 1089973376418857106)) (node (lf 1549304248956272724) (lf 7896161332227578953792) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1007711) (lf 103360468910140) (lf 1007711) (lf 1007711))) (node (node (lf 1677910037) (lf 963877534318641198) (lf 8707854084876131860516) (lf 1677910037)) (node (lf 66524816023593) (lf 8855392004271011168284) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 105012756250636) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 115455701016658) (lf 3391773) (lf 3391773))) (node (node (lf 1269911) (lf 119859854671962) (lf 1062950674377408560) (lf 1269911)) (node (lf 96718788228421268019740704) (lf 131953073193006) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941613) (lf 860288694903832612) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 76972793659404) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171591) (lf 3506559) (lf 801722102096216084) (lf 1171591)) (node (lf 10994520702000933650442) (lf 954848888546885656) (lf 8707854095871248138296) (lf 10994520702000933650442)) (node (lf 1744981) (lf 981880384600621102) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 122609103093808) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319057) (lf 1116982328255512604) (lf 90166933192740) (lf 1319057)) (node (lf 64325255864357) (lf 1080980466318344216) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191345281055680184474) (lf 963883578277150798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 111063492804676) (lf 1958079) (lf 1958079))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 1098969576328527910) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 131952670539816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1597603) (lf 122604942589964) (lf 1597603) (lf 1597603)) (node (lf 3162407) (lf 129749620686943) (lf 3162407) (lf 3162407))) (node (node (lf 6509830169) (lf 864770297587499024) (lf 1062960569982206000) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 117659958689846) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194347) (lf 990882084351082532) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 8707691942095406694412) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2885902347) (lf 954870333050617872) (lf 846758098370002964) (lf 2885902347)) (node (lf 91277957943850287122137102) (lf 426008) (lf 8707773033276978577468) (lf 91277957943850287122137102)) (node (lf 64327672045637) (lf 102262903357492) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200477880) (lf 105015306387506) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 15944596496403) (lf 13087653934) (lf 7453313358275015016484) (lf 15944596496403)) (node (lf 93696104730988573316399126) (lf 92369446043676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369941) (lf 9150593984532266614870) (lf 8389369941) (lf 8389369941)) (node (lf 17248952545) (lf 134148203995204) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914386186389) (lf 1080969471201927232) (lf 1098969576328691750) (lf 103914386186389)) (node (lf 35738222026781) (lf 1080956277062271016) (lf 35738222026781) (lf 35738222026781)) (node (lf 134156258156708) (lf 1004400583371014164) (lf 134156258156708) (lf 134156258156708)) (node (lf 3326257) (lf 7453151215494289850380) (lf 3326257) (lf 3326257))) (node (node (lf 1400995) (lf 8264898028930557345808) (lf 7453331380370105925682) (lf 1400995)) (node (lf 8634058124478159274122) (lf 131954281152576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242032) (lf 860288695038050342) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3318163) (lf 909804095509413900) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 6936714443421567451156) (lf 1204359)) (node (lf 100617059377319) (lf 9150368766067990708240) (lf 990889781536456754) (lf 100617059377319)) (node (lf 16040714383) (lf 131956025983066) (lf 16040714383) (lf 16040714383)) (node (lf 9224480056519836713138) (lf 122606955397162) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79174300680324) (lf 107214866432024) (lf 8117513229723985657876) (lf 79174300680324)) (node (lf 11216124835161333678120) (lf 102258474123288) (lf 1062964968028782660) (lf 11216124835161333678120)) (node (lf 1108007568553951382) (lf 9150449851752004452406) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419804) (lf 105015709057080) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 116558702747780) (lf 15033983072) (lf 909817289648947236) (lf 116558702747780)) (node (lf 35737953558553) (lf 864776894657495068) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 860280996711710732) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 111063493050442) (lf 3490065) (lf 3490065))) (node (node (lf 270363) (lf 1008923975214694486) (lf 846774590507466800) (lf 270363)) (node (lf 516151) (lf 9150593959243499175976) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 122605479460884) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 6567788564747913576460) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155205) (lf 3187075) (lf 801722100888240148) (lf 1155205)) (node (lf 57727649128487) (lf 8855391997673941401616) (lf 1098979471933341752) (lf 57727649128487)) (node (lf 102158438020455122562727954) (lf 7084387489496965791790) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136355885498596) (lf 122607492284464) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7600842263877932630150) (lf 10940022812) (lf 747687705076613156) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 963875879145439256) (lf 9002956974950468698186) (lf 31339638579221)) (node (lf 1794139) (lf 954868682440998976) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 1004413780195098684) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 107214061666350) (lf 9003074047650059616292) (lf 1269787)) (node (lf 106115288719529) (lf 981870488995971100) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 122604942311436) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 1062972121699680338) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 1117015865977405536) (lf 990895278289027120) (lf 1237135)) (node (lf 1153027620231151800) (lf 12482723892) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389533805) (lf 1004406082002976804) (lf 8389533805) (lf 8389533805)) (node (lf 3211591) (lf 6936777489418304241676) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11342585991) (lf 734172510832263184) (lf 8117369114535909539860) (lf 11342585991)) (node (lf 102816082649227) (lf 11274616856) (lf 9003074058645175894072) (lf 102816082649227)) (node (lf 5704933397) (lf 1080959576402952238) (lf 5704933397) (lf 5704933397)) (node (lf 8121131113) (lf 122610311200816) (lf 8121131113) (lf 8121131113))) (node (node (lf 5570453523) (lf 11275624488) (lf 6936777502612443775012) (lf 5570453523)) (node (lf 64325524299797) (lf 1008923970718318616) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810525) (lf 8265105231896812109908) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 115461539381316) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537051025421) (lf 1080971125167358006) (lf 801732000116785190) (lf 33537051025421)) (node (lf 103916399648923) (lf 7084333443002902364200) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852597349) (lf 1098983321835044876) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 134155384815720) (lf 3326247) (lf 3326247))) (node (node (lf 10805813393) (lf 1080943082922508304) (lf 1062970465587003440) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 105565599039546) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 122606553202724) (lf 16040943823) (lf 16040943823)) (node (lf 3277139) (lf 7748479264659274694668) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476770955) (lf 981891930814890000) (lf 8707709960891962720276) (lf 11476770955)) (node (lf 855780147877691534) (lf 13825064984) (lf 9003002003250161090620) (lf 855780147877691534)) (node (lf 134705007206611) (lf 1080969471201902644) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615723) (lf 122607492448306) (lf 8389615723) (lf 8389615723))) (node (node (lf 46732801155093) (lf 13087719478) (lf 9002839860469435924516) (lf 46732801155093)) (node (lf 101717107859607) (lf 102265050841116) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 1117012562677792858) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162371) (lf 115461539381318) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730843) (lf 954876381639639118) (lf 9003074048749571244070) (lf 121508719730843)) (node (lf 68723570860061) (lf 9150404808059149271080) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 860290892853379092) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 8707529812508821061644) (lf 3277107) (lf 3277107))) (node (node (lf 10773348927599102173218) (lf 9664102416) (lf 8707709977384637136946) (lf 10773348927599102173218)) (node (lf 7315628107) (lf 117661569302606) (lf 7315628107) (lf 7315628107)) (node (lf 1990771) (lf 122606687141926) (lf 1990771) (lf 1990771)) (node (lf 3473761) (lf 7748542315054057996300) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 945832894541742092) (lf 90119)) (node (lf 92370051022980) (lf 116557896908816) (lf 990889780730953778) (lf 92370051022980)) (node (lf 7315431437) (lf 119860995244116) (lf 7315431437) (lf 7315431437)) (node (lf 7718199347) (lf 990896932522786854) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 1116999919636250640) (lf 990873288056537108) (lf 13624369291)) (node (lf 35737416622121) (lf 16107044888) (lf 115454224416836) (lf 35737416622121)) (node (lf 120960574963860) (lf 1008922871206674484) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846315707) (lf 97863514972210) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371656237074) (lf 13825761358) (lf 8117414159328276348964) (lf 83418980840616371656237074)) (node (lf 7010591510958326464662) (lf 119857237147676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197329564) (lf 122607895044152) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293443) (lf 6980100166) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682637) (lf 113260637421646) (lf 801734196724121642) (lf 121506840682637)) (node (lf 11658900734477227950108) (lf 9150449844055423057960) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 135255904018598) (lf 81370236370964) (lf 135255904018598) (lf 135255904018598)) (node (lf 3359031) (lf 6789140486433576091660) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3539313) (lf 738671709728833556) (lf 1597579)) (node (lf 127005875364007) (lf 1080943082922737680) (lf 9003074055346641010738) (lf 127005875364007)) (node (lf 15101190289) (lf 15033401440) (lf 15101190289) (lf 15101190289)) (node (lf 68727597867061) (lf 93464864260138) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 117658683621400) (lf 8707854076080038838292) (lf 3154255887)) (node (lf 63225878454323) (lf 131948911951896) (lf 129749620686916) (lf 63225878454323)) (node (lf 8120967255) (lf 9150449853951027707962) (lf 8120967255) (lf 8120967255)) (node (lf 114852675792886373586534460) (lf 105015709335608) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921751) (lf 16643981379) (lf 7748542328248197529636) (lf 5838921751)) (node (lf 35737953542185) (lf 85770228891676) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101304993) (lf 801717705861644300) (lf 15101304993) (lf 15101304993)) (node (lf 3293461) (lf 1062972121162809418) (lf 3293461) (lf 3293461))) (node (node (lf 778263) (lf 1117010366271782998) (lf 1062947375842476080) (lf 778263)) (node (lf 1564847) (lf 102266258800686) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 860278799299035172) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 765688909446594572) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 945837291111579668) (lf 11074183301)) (node (lf 57728186064937) (lf 8265123208911926280208) (lf 7748542339243313807416) (lf 57728186064937)) (node (lf 120410819158163) (lf 9150449847353957941294) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 122608163455024) (lf 8121147479) (lf 8121147479))) (node (node (lf 1225005489071464462) (lf 927848736091652124) (lf 801730896981262372) (lf 1225005489071464462)) (node (lf 29140480991253) (lf 105561438289944) (lf 9003074068540780544074) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 8855446067257749012544) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 122608163815484) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 119859854393396) (lf 846767993437683750) (lf 6107389979)) (node (lf 1116998273120780456) (lf 102265856147496) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892547) (lf 945832893937762316) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 120953259155548) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 136350381604984) (lf 120952453627952) (lf 1318945)) (node (lf 565315) (lf 14630469684) (lf 565315) (lf 565315)) (node (lf 16108069098) (lf 122606552924196) (lf 16108069098) (lf 16108069098)) (node (lf 3162443) (lf 6936804511016068513804) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1384581) (lf 89619861766160) (lf 828743699860488212) (lf 1384581)) (node (lf 1053937981793255562) (lf 954855485616750616) (lf 103361072889916) (lf 1053937981793255562)) (node (lf 64327135158293) (lf 1008906378532012084) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943288) (lf 134148203995184) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 963862690173468712) (lf 8117369123332002562084) (lf 12013723795)) (node (lf 1499191) (lf 119855089664024) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 9150593983432754987092) (lf 6241869853) (lf 6241869853)) (node (lf 8658034753) (lf 12818645060) (lf 8658034753) (lf 8658034753))) (node (node (lf 85835946946058649289785356) (lf 954870335869190202) (lf 846767993974652966) (lf 85835946946058649289785356)) (node (lf 7010609527555859234970) (lf 819747494782468136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 1004392886789505044) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867))) (node (node (lf 1008911880453062800) (lf 8264843985735028801552) (lf 6936804531906789441586) (lf 1008911880453062800)) (node (lf 50033081278475) (lf 136351925076026) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 1098968476817285156) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277145) (lf 76970512121868) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 8707854071681992327180) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 131951059927056) (lf 909824986230341682) (lf 1368103)) (node (lf 61028197556295) (lf 14228095060) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 122606687420454) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957189) (lf 92369915805720) (lf 909808493555925012) (lf 1140957189)) (node (lf 62126769446959) (lf 819750793317302296) (lf 945866977925742660) (lf 62126769446959)) (node (lf 1761367) (lf 1008923970718318644) (lf 1761367) (lf 1761367)) (node (lf 1130536563082215610) (lf 1062972119552196658) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 117108525670547) (lf 14362632278) (lf 90164651655204) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 10469998620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 666609717040283660) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 129757338239046) (lf 3178765) (lf 3178765))) (node (node (lf 121508719730829) (lf 981901280086278228) (lf 93463186538538) (lf 121508719730829)) (node (lf 105565801365660) (lf 9150539916047970631720) (lf 105565801365660) (lf 105565801365660)) (node (lf 13282196226605860044900) (lf 945860935041040404) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506487) (lf 7453223273088327909388) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3309941) (lf 6567788569145960087572) (lf 1089541)) (node (lf 8486322021408760414342) (lf 8265006115321614434320) (lf 9002857885863061717048) (lf 8486322021408760414342)) (node (lf 131956429406352) (lf 819750793317351470) (lf 131956429406352) (lf 131956429406352)) (node (lf 112434676557187077582389332) (lf 909820589593149482) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301985295) (lf 123158389325848) (lf 747687701318516772) (lf 5301985295)) (node (lf 837769598262853778) (lf 963870381587218456) (lf 1062960569982206022) (lf 837769598262853778)) (node (lf 6510256153) (lf 1008908579434659898) (lf 6510256153) (lf 6510256153)) (node (lf 1056863) (lf 1098983324787834936) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 878301994572759086) (lf 9002920925262728740900) (lf 14429642887)) (node (lf 66524279119913) (lf 8855301932278463594524) (lf 66524279119913) (lf 66524279119913)) (node (lf 942181) (lf 860290892316508172) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 990907373118521426) (lf 3424537) (lf 3424537))) (node (node (lf 1319055) (lf 1080983768276009050) (lf 909828284765110320) (lf 1319055)) (node (lf 96718788228421268288241712) (lf 117659421818926) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846250187) (lf 105014366699556) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 76970377740300) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 1098959680723877908) (lf 4764917767)) (node (lf 12416524453) (lf 9150666003643397701648) (lf 8117513249515194957880) (lf 12416524453)) (node (lf 8929188018558074372242) (lf 8265105211006091182126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 6375915568) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 1008913529384468508) (lf 90164651491364) (lf 10805715085)) (node (lf 33538930286613) (lf 963886874261880856) (lf 9003074078436385194076) (lf 33538930286613)) (node (lf 138003542139083) (lf 8265096221399022469198) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 12818366532) (lf 2023647) (lf 2023647))) (node (node (lf 14698127515) (lf 13087244340) (lf 990883183661023270) (lf 14698127515)) (node (lf 1531963) (lf 117659019165736) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 1004423672578670604) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 1098999263142862940) (lf 3260709) (lf 3260709))) (node (node (lf 6509830173) (lf 9663873040) (lf 6979895344) (lf 6509830173)) (node (lf 1663171) (lf 1015860) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 945846088077295652) (lf 7584211023) (lf 7584211023)) (node (lf 3408207) (lf 7748461250260765179916) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2885787659) (lf 927831143100301328) (lf 828743702276407316) (lf 2885787659)) (node (lf 26941189349415) (lf 1116985074618007576) (lf 7748542341442337062972) (lf 26941189349415)) (node (lf 7852433477) (lf 954865381221548084) (lf 7852433477) (lf 7852433477)) (node (lf 1153058410315284664) (lf 860290894866645042) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161436819) (lf 1080956280485314600) (lf 6936804524210208047140) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 1117024657037197336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402717) (lf 8855419057754612645974) (lf 8389402717) (lf 8389402717)) (node (lf 17249018097) (lf 129749620613188) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663780156267462668) (lf 1116994973108994106) (lf 990883183661187110) (lf 85837127663780156267462668)) (node (lf 9224227823600260169882) (lf 963862685005807656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 81370236190740) (lf 16443613413) (lf 16443613413)) (node (lf 3178801) (lf 6936642381429482881036) (lf 3178801) (lf 3178801))) (node (node (lf 417827) (lf 756683905725431824) (lf 8707691962986127622194) (lf 417827)) (node (lf 981897982089117834) (lf 117660629778496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084186217) (lf 122606686961702) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473755) (lf 76972793823244) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 738671705970737172) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 7084333429808762830864) (lf 8707773027779420438578) (lf 88859811120685952419553314)) (node (lf 12322920488879339913230) (lf 136353804124246) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 1098969576328912934) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720901) (lf 10939170840) (lf 909808495569223700) (lf 86321394720901)) (node (lf 62125695639569) (lf 1080959575597105176) (lf 1098989367538040900) (lf 62125695639569)) (node (lf 5839052823) (lf 7896071254737473241142) (lf 5839052823) (lf 5839052823)) (node (lf 68727329366077) (lf 1004406083345154104) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 116558702747794) (lf 15033172003) (lf 90166933356580) (lf 116558702747794)) (node (lf 31339772813337) (lf 7600842270470639566876) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 1004392886252634124) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 1004418179181199434) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939724) (lf 116559172304980) (lf 1062942977796407338) (lf 8117414157133615939724)) (node (lf 1564735) (lf 9150548923247225389096) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044840) (lf 1004423673115541524) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391803) (lf 8707601870102859120652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 9002758786880050085908) (lf 2483200005)) (node (lf 31338833174565) (lf 8265069165716397735952) (lf 990893079265837112) (lf 31338833174565)) (node (lf 102158438020456222141603906) (lf 1080959575597154350) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320661) (lf 105014769811498) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745222795) (lf 136352529055768) (lf 747687702660694052) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 864793387331960856) (lf 1099008059235991622) (lf 8929061901273685835922)) (node (lf 1549291054145634328) (lf 8265096213702441074752) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 909407) (lf 122608163520572) (lf 909407) (lf 909407))) (node (node (lf 2214797333) (lf 981891932828155950) (lf 9003001990056021557284) (lf 2214797333)) (node (lf 66524816023577) (lf 954848891231698972) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 76972189843468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 122609640210514) (lf 3440925) (lf 3440925))) (node (node (lf 1269903) (lf 1080987066810892384) (lf 1098979471933243440) (lf 1269903)) (node (lf 106115557171361) (lf 136351119769646) (lf 106115557171361) (lf 106115557171361)) (node (lf 68727060930667) (lf 828752497765449764) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293509) (lf 1062926485121531916) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1237127) (lf 3539327) (lf 801722102230433812) (lf 1237127)) (node (lf 10994736881380318601250) (lf 981870486713761816) (lf 9003002001051137835064) (lf 10994736881380318601250)) (node (lf 6241820755) (lf 8855446057362144362542) (lf 6241820755) (lf 6241820755)) (node (lf 16577781975) (lf 115461539381296) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 1062939679261065252) (lf 1204243)) (node (lf 64325255864341) (lf 1117009263874179096) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675162) (lf 8265123242996786741326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1827007) (lf 111057050353732) (lf 1827007) (lf 1827007))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 6936777503711955402790) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 136350717116456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 1062954524816015372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 129757338239080) (lf 3211559) (lf 3211559))) (node (node (lf 4362346513) (lf 927820693310210064) (lf 1098989367538040880) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 123157516910646) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194343) (lf 1004423674189283364) (lf 16175194343) (lf 16175194343)) (node (lf 3539279) (lf 9002839847275296391180) (lf 3539279) (lf 3539279)))) (node (node (node (lf 5033517067) (lf 963859940119330832) (lf 846758098504220692) (lf 5033517067)) (node (lf 131403384971431) (lf 12214255640) (lf 945859282820808764) (lf 131403384971431)) (node (lf 51132995510293) (lf 954868679756480564) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200461496) (lf 97862910771250) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 29139004465171) (lf 1335348) (lf 8117396144929766834212) (lf 29139004465171)) (node (lf 101717107957927) (lf 95667980976156) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 9150666042126304673878) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952513) (lf 134155384815684) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572230805) (lf 1116998271643877440) (lf 1062940778772873254) (lf 121506572230805)) (node (lf 68723839311931) (lf 92367298658344) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 860288693830090772) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 7748299120674179547148) (lf 3162419) (lf 3162419))) (node (node (lf 1466531) (lf 8855193839290336739344) (lf 7748479285549995622450) (lf 1466531)) (node (lf 6241738821) (lf 136352327729216) (lf 6241738821) (lf 6241738821)) (node (lf 16175194349) (lf 860290894061338662) (lf 16175194349) (lf 16175194349)) (node (lf 3375457) (lf 76972793839628) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 738671707312914452) (lf 1335431)) (node (lf 96218610196615) (lf 819734300642934800) (lf 8707854092572713254962) (lf 96218610196615)) (node (lf 1071978770998050958) (lf 136354072559706) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 860285396771553322) (lf 2007157) (lf 2007157))) (node (node (lf 85771571798154) (lf 105564055535640) (lf 945837292588253204) (lf 85771571798154)) (node (lf 11216124826914795094032) (lf 105557411659800) (lf 1098993765584617540) (lf 11216124826914795094032)) (node (lf 135254830145686) (lf 864791192335286326) (lf 135254830145686) (lf 135254830145686)) (node (lf 114852675792889672658419772) (lf 122607895101496) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 16107462768) (lf 945846087204782116) (lf 1237015)) (node (lf 66524816023607) (lf 927827290380206108) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 765688908842614796) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 111057654505546) (lf 3522833) (lf 3522833))) (node (node (lf 270359) (lf 1008923977362178134) (lf 97861098684464) (lf 270359)) (node (lf 516143) (lf 1008898683830009896) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 1062930883168428052) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 6789149493632830849036) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1220741) (lf 3219847) (lf 828743699055116308) (lf 1220741)) (node (lf 57728185999399) (lf 954842294161932304) (lf 909828284765225016) (lf 57728185999399)) (node (lf 102158438020456222074355730) (lf 837765196524503086) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136355885498580) (lf 105015708942384) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1187857) (lf 89620667072540) (lf 8707610890496253411364) (lf 1187857)) (node (lf 64325255864371) (lf 981890277923356696) (lf 990902975675990090) (lf 64325255864371)) (node (lf 51133398278219) (lf 8265105220901695832128) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 1004418178241675324) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 116561319460916) (lf 765703199339659302) (lf 3959660571)) (node (lf 136902151184567) (lf 9150593952646429409308) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876163) (lf 909832137485139980) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 1098993770618060882) (lf 3359007) (lf 3359007))) (node (node (lf 1564823) (lf 123156242071648) (lf 103361072824368) (lf 1564823)) (node (lf 9445602264933595545760) (lf 12885426228) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314408036) (lf 105014366863396) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227975) (lf 801717704049704972) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187975) (lf 878287698908119056) (lf 801722104512135188) (lf 1187975)) (node (lf 129205167055019) (lf 783718697226534936) (lf 103358791188540) (lf 129205167055019)) (node (lf 51132995625029) (lf 837769590141796404) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 12818645040) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 13087604776) (lf 801730898189238308) (lf 10134659219)) (node (lf 64324987297813) (lf 1080981565829988376) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321755) (lf 8855401042256591503444) (lf 6510321755) (lf 6510321755)) (node (lf 8658067553) (lf 122609640030276) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237069837) (lf 1116992774085738550) (lf 9002812839971183280166) (lf 51129237069837)) (node (lf 138001394393267) (lf 7822203205952626606120) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258181) (lf 1098955282677751820) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 1099008064269221996) (lf 3162411) (lf 3162411))) (node (node (lf 12953329821) (lf 1116971880478343184) (lf 1098999263142838320) (lf 12953329821)) (node (lf 1663051) (lf 113262180548666) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1062954526426628132) (lf 16040943791) (lf 16040943791)) (node (lf 3293523) (lf 8117414146134136815628) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624254603) (lf 1008895936393117712) (lf 9002857866071852417044) (lf 13624254603)) (node (lf 1071961176664260774) (lf 14227767320) (lf 1062952873401057340) (lf 1071961176664260774)) (node (lf 121510330785941) (lf 1116998268757737524) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 909824987639660594) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004465157) (lf 12483584058) (lf 846766894463025188) (lf 29139004465157)) (node (lf 135802102669479) (lf 105563585773596) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733455517) (lf 9150666047623862812768) (lf 121510733455517) (lf 121510733455517)) (node (lf 3187075) (lf 115455096930374) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 954876383787122766) (lf 846770192460939306) (lf 88521223348365)) (node (lf 35738221977629) (lf 7822284270745919422504) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986798663) (lf 1004406080929234964) (lf 7986798663) (lf 7986798663)) (node (lf 3309875) (lf 9002677717688710758412) (lf 3309875) (lf 3309875))) (node (node (lf 10773348921001831055364) (lf 100065222246416) (lf 9002857882564526833714) (lf 10773348921001831055364)) (node (lf 6241738765) (lf 123159127523406) (lf 6241738765) (lf 6241738765)) (node (lf 7986913395) (lf 909832139229970470) (lf 7986913395) (lf 7986913395)) (node (lf 3490145) (lf 8117477196528920117260) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p34149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8be0f9822e845707cc115423183e608c2134c1f504d10abe0fb82ae856707dc159445387a2114a226c3d1089908a60f98228893f147424f449d8a3a1272183c3a5060d0c2e1d2830aa5df0e8c97742b783ee0ada158c1f705610ad60fb82b484d707d413543f1879e0fc21f9c3cf07e511461e884508933147424c449b8a3a126a1dec3a107790efe1d083be87770e841dd45298a3214a226dc51b09b5135e28d84d689ab146c26a44d98a3613629acc57126b1112e1e8844aa64707d49c445558aaa4e9a105c57304154c6628e9318833707dc0cd472f874a4c8a2c1c8390e5d0a06114822f0b060a029e9c0e502354f4613e80b9016a01aa3a0c74103514f3e01c83d2a79b042c9b9d37307a51e2e41c878aa7974c1c15453c98bb617ea9e3c631105f0f4c3db882ea78b077c1e053c38e4e20ba13dc6d904f607129e0c0b9016e00b21e9c3c707a54efe22d847308de4212227c3d1089d4ef61d380b502394eee0f88041272614e498153b982ae02c40e253b7839e200c0b5873d8f5e1cf256ec4b1095a128c56e53b58bae17542ab4837907220da9d9d3b3276a299418f8a62a76b0cdc1928b78a7670ce4191833515554ec602c803f00d540161fc840720094ebe846845d253d4e7e1e3803902124dcc1e9444f8c36113a64ecc9d273d4eb61e88488a75714749c98657093d113e077844ea7530f3c2d98556a74f151c010822e86d70e8c1b553a580824e8e02c806aa743167c037853704b2202c3b4c7a10ed1327664e8333063a2df264ecb87064232729cfcab514de0c6c562539d81ca11429cdc019004201aa9ccd39127254e5e01f8115272b0074035539380b208ba225c51b0a3a112a9c8c5850b061b62154c1ef05514e3e1e880e5089d4e361e8844ea717029c13a436d87460db29c4c5b3011209a29c3c6db0c4e1a82141c3a705054e161d081df077508360f885730419400e2af859484ab07b403782549fff178c2ef85569fdb124425c4c7f83da01bc12d43c38df20f0a635cc6b18fe3fb41fc900e98ff31ac63f83f71fe131fe1fe8c6ba0063ffc2018fe895534bb45548c7f18c20cdc6354c7f863a0c9463f4aa9a5da2aa454d831f153d4e0e0238112a7031b1435d8674a6ff1b7435052a387fe0fec951537d83da01dc12d537783e24dda3dbc7f50f6d4dee2b9863c8e4f1fd43935379808a081a9bbc04504194dd62b7863ca6e71ee4394c7a10e514dc61d086f903ca0efa9b7c6f903ca0f029b6c6dd0cfe16f427286a30bea207e4218845103d4dae37083b0a6d314443748522a6cf078c1e053658ebe1d229b1c60308e6036408482a90eee1c829b0c07704b11dde41e8776a6bf16f4613420b83e2011c1054a1785160a5450b535da6ba15ac2b392aaa6bb44642b1911aa6b703bc22942f1873a0bc29acc04526054d5e03f83ee8ed7213c3b553558a22148c0b493538ff2028e4228734813f027c00980a2845b07cc116535180fe0fc29a7c3a10de60cfc1e1534d87420f0a9a5c1a301894d260a084c6a68f01fc1f953458a22076c9a285230f561ffe40087fea68b076c1da53438d06051c1ab534187461a2c2ea86d8a67f146428085288337186c07782b2833306640d5819aa67b0b2c23d80d902154cee2b08200a673160402883daa66f010c089533581a2026a999c04326630624089467783d21d243d8880d04020f4c31485948ce719dc35e8672a65f063c050532d8dfe1ec2995c24303fd4ca60f4803304054c9e0f482db0405033e02b80550022033c1b081c4a64b034404e481990622062067c185019e0262991c65902620c2a990c5410a7a0d6c15a531f8316045298ec6190d1a0ad298dc46701b6042a98cc6590262127298bc10b262b1d3c392c81b0e494c4e0d781ad05061b34186411d8bb60a0a08bc11d002a045a987c3cf261d4c469858112a61f16cc04483f0a61b14cc2ca530b81c2037c0e2530983e2092410353078eee20f44155305874e0a02973c51f0bca107a3e3c1f725cd1d768e383fd23891c2e385875c8f871fd43e147bb907a1f1a37fc6ff0f754c0e0f8820aa60319742ca475f907a1d7a3eec3fd238d1c1638287dc901f15ec1ec47018e02203a3bec7050ef91ef638087bc8ef319747dc47578eae20fc3bc52ff907e1d5a13ec3a704f94bf63ab883f0ec11d5641e8754a5f71dec3b1c8310ec54be60f8820ca5ef15f42ca40c981924bd63fe871b90461c6a2e5c12b025e00b22e3c5cb0a76171a979c12d025200b21e0c3a107814bc6053828d018d4bbe1c481df07810ece1cc83b28c87038c159406380ba018c016463f8c8614f431f52eda5da4bbc198831915554bbe9768c9d062e2b12976c32b06260ca455a52eb895e12b42508ae0a5d3115c2349234a5cf038c30882b2a5cb4b9491b83fb24914b961ff840524654b8e971924d080e48ca971c40107f648ea96fc6c30d8205dc0c181c4a5af07cc010854704613f7e7ef8fe3080a49ea7efc40708063f7a0ffc1e903fd3f9696d92df25ad3ef67de8f8905923f9296fd2df221a0aec8ff52dba5b60b4415c82cd21d94b6696c82d1059a4362970c6c30d7605341b552df857e0b5486e52dda1960b248ce52d7a5ae4b6e96d82c505b6436a96dd0fd058247c296cd0c905b646da96bd0ef23ce0b2491752d58086046a84ec45908d24272969c1db0761) (ReplayFast.packedGroup 6 0xa445db54ab852e2d5aa54d3d90d41529e28a839b0c960a8ca52c2f10f221ae2a0ac6df2829528e9ec8522a9430a0c10f82250695527e9e08282a93b0f441e784d4a93712a4678549985464672a4bc0bb050552563089374a927192c17854918fee148aa47c01d0225523639f87d6a9170cf49a694898d7a1afca42416da83a05b23cdc73b0f35507e09f8681283e05b299dc6df274e4f6c3fe86b326751cd62798734a90f1c0429b5483843a09fc13e86cd2905521610e8283290706f418654818e4e1d9aa3fc44126314f8605d93e0a8fb1c043d9547ba6160462a3cc03f274200b2a3bc03f28eb4e840355473829e13f40cb53f983b64fe2a38c0e3023151be2b98208a8db01042b892f8a8d71fac3fc5469876605b4a33c73b0f5550d6a1a83d2a8cb016401654638292052c01654618fd61f3aa2fcfb31f5e0fdc7d8545d87f6472aa2dc3e128b3174c20a46158c2a1b62a2bc1df28ab1bdc1e05453808e4be2a28c595289f1c043a5544da89a10141ff91c4a89b471c1fd91d0a89716f4a24c0a70ba24daaa23c3830dc20ecaa22c4f30dbe148aa21c6c706d90d6609f868106b151062d48264a87f0ecca1ec6a3287720a43d2543989fa14a29edc6e927b64e9aa1bc27d0506177c134542183465082a1ac7530f7150ce3b58716a8631a0c1f084c6a85f4bcc186542d815e105aa15c68d09b550a626d84d908821432a13c29927f14fde2e793f6a84b0a340539420a847010c04d54218766500c06254098b7a1b7427c81410cfe0f843519409098d1d060518740a83f1a8ca0ec73d1095506e0a384c6a8330164116541784ce0dbaa0ad3db0a454d2e9a5816ca82715c41045411829e1362a07c5cf082950360a084e9281719fc26354098f4221229fec1cf27f9501e0ac868d09b150160e78522a8071c743d55401816a4c129ffc6ed07654ff69d3935302d94fee05a93e2a7f31bb49d983b2a7ef02a420a53f5807a4fce03f80a0a7e305b49a98522a7df1eb441353ed83c214a29f5c3e123894fa62e493c8a7cf148c3ff8824a7cb1c7c3f953e38bb64c129f0c5e526094f7e38287b4a7bb19fc26253db8d464f6641487f8a7af4e9c97a80c6a7ab0e841e153b987624ece3d587ff0a454ebe3db8742a75746d48d684071f554e8602a805703891c1e3838742819303249d35399835220229c5c0910b7a1b740e5936b818a17d49b1c71f104d4d8600d806aa6ab15a49e353498cfe20e29a2c0b704f94cf60208206a67720842fa532b8bb609fa993c0ef0c360ad2989c8290d4d19de2b4867684f70e9c13d52f183da4e82969c56f0b81033e00d80ce850307cc14052a383e64e6264ec1ef26c5285e0e7935490af07cc9d54855a77e4eba429c3992689214628d93b8909f1004951484d873e4e2a422d3b31939210e14b8a16907f0e649b5483d8b424d8241cc513269120c60d89312901f0f24407482d8ad64c9a411c1e92675200601c933c8feb158499541fb83d207ea1dac3990769095e0f6825684b707b412d425983da09621f4c3cb07d11fc60eb92f08a47144429143d587920f521edc3c907b50bce1ce82f2843707ac10d421783d6085a10cc1eb043109d61cf827485eb0e7417a42ef873a0bba176c39d05d90d561cd8354840307a410041fd83d207f2101c1e904050aae0f782aa8f5f0e6496943b187320ec21d7c399075d0eb61cc83ac88770f3421d43d787920f5a1ecc3c907b10f761e483dc886f0f3421b443f879a10fa21cc3cd0871130e28984c2898f144c26344158a2e1052260c51309811cfe3d7873e8f5b1ebc3d6479d8f5e1e723c8c7af0f211c7e3d7871e835320040d4473b90021cea3eac8010fa91e8640087f08e3b200438e400f8f42003a3bac7a10ee91d4e3d087528e2b1e8438a47078fea1c1a389c7f50e251f7e3fa87de80a7208c0294821904620823e9c8230fa51e1641c87849053211442147eb908a1faa3e5c8450f951e5e42287968f0721143c14805909e2012384c84f0e111fa642787e88f9b213c3e64795909e1e523c3c84f0f0d206e40d882c8fcf206c3f3479f90361e7a3e4c8310f911dce41887728e2320c438847e5907e1f923c9c83f0f251dc641f87708e8f20f43a346fd907a1bf23ecc83d0fb11ae642b86b89017214435c480990aa1ae2403c8530d71201642686b88c1320a43044537900e14da3a3c8050a6d1d1640585368e87202429b41a98e8a06a239fc74703511c363a181a88e131cfc0d440538e1a014a007c709001d1c1e383800e8e071c0c00746fd8dfa003a39ac1cf0a22148c3fc88450e6a04fc0b588430d021a843fb884f0f2a0b2c1abc39b06ad0d661cd8358898b144c26244138a2e104a20bc517082d10f61e6843ca13b11c484e53bb84964eea9d2c24b27490f0e0f283c2a72707cc9c953a983ea4ea29cec3d127394de60f89378a74f07649b4537d8b424df29abc3cf26ad4d6e30d935aa68f0f3c9a353898ace4ca299fc1e1267d4c760fb931ca6870e6c9a15351879e4d4299cc3c9267104761d3811ca613011c984427f874e09fa142c3a70509081e0f88206841307c4104441f8a3e107a131c1f504c5099e0fa826684cb07d413243f5879e0fd21f7c3cf07dd0fb61e783ec8c8707dc3214309874a0c22186c3a506190c3e1d2830e86df0e8c1b7436987460da21b3c3a306cd)) (q (ReplayFast.packedGroup 6 0x151415b554f896633b2aa6c3a3074a54e2757c55d05963abaaa5c7050f8155262b094511045551e57284df15d555162548cf8949b12ac2598a40948b29144ef84a9149954be0ff874b0e0254bc2ca55438e9607fa757c6031c293a9e75386650cc23d62753cea70cba3abaaa0c5a7268d54fe00d809aaa7b50d4101553b8af60f52a20c4c9268d0e460c783909c2b197423986309c230e8c1d28e0b81de186c15b4df78b4e1702001c003000a096c97d82aa9be30e8c1d395329bdb0e8c1d394409bd70d445f44da7863e0c7408493c30c6135a60c4838a964f1b543618deb1ad22c9c7088d191bee37c46f68e0b0bf617c45e54d1987460e841c64b2787460e841c68b271b4e544468c8d69074606c40dc83a11bee06440b08b1b1be30e8c1d282dd058638546f895398c220ac2a88c57126ed31d61ba8c749bd754441d283a3296637c45938da7008e0e9c1d092f90a7615c41328e111bd60e3470a83a31bee0b1434b835118e954465938da71c0f011c1064e038906062c08b4df9804604626fac55b0be21662593cdf51be22c9c16382c11ad237dc6fc8e028e231c443a64e0387460e841c74df9831a06247038d19080a37e26ffc3a507420d22593d5110466382c2b08df90076208c3a887b707a61154238845908d211bc6b48e031c0e3854072860f273a13246ff83fb1a322c760c592d496372c7458d8377164d54de33695358cba2f32a99c07d04c554be32d8348a62b042498a8200aa5b15ec801552b8cc22f32a94c60701ba10eaa90c03f2a371204a8ac0e50231544e36186d10ce137d6a88823307460e941d082b1033652cc3088e031ad2385423382df006e15ac100874f103654ac32d8349155237d2a88d5151be25444a895519840618c4a8bc81b0e9d5456a8a8da7074a0e84a8c9513874a546c1d08c6116ce0e9ca895515aa360e941d383a12a2e54c46f88df92a5a546c1d283a11c2a54846b49529007211eca978c610c060aa43bf87770e4e20ac0848631066e5452a98c3a3074a0ac4157853d002a4c0aa97d511059637c2a90ce1507460e941d094b32a4237c415f8df5068f547c1a35517aa2e31845b39513aa2630baa96ce0b0abe37e2a8dc3a507420d14a8d552b87460e9415885fd0c2218c470a552987460e9406b80d9055e37c2a93c60f2739546ea8d83a11bea5496a92831b06422a7aa92ca61063a2da2a91c3a507420d12a90ce15074a0e84705951f179a0d1c32f8df4aa3f1b0c368866caa371b0c1d286d1074254446f8951b1b4e545c70a82bf1bea54763368346aa3754446f883a50742546615d9514aa2f54446f883a50742082c6b482bd2a2b0d146fa5513850e37b2a88c3a3074a0ac415794b30a7a184400a8d692606385416f8da6aa1f0e941d3950d80b208a29fec5d127f9542e1c0883eaa130e6c3408804824f0ddc093864b05460c4c178883f2a0f1e1c3d1550583ea07cc13f55038dde17ea30ac6190c291a8e34086a283f700dc0fd55018b521702a2cc0af28b153fe35e86cd0bf552a63ff87a10a460674263544589c219fc36f81cf288a0e14a5454fd82b21a3426b54fb8de219c2059c0b1016600b2a7cc50129ef1bc49f65403a8060ed2a7ac13f0d020d5aa79c6df09c2148aa78c64b024e0bcaa77c1e329db0d0ca7054eb850650dc35f92eea9d30df45f254e78f161e62a0fc4f9283d53963cb880aa9c715b41e953d9a7b21a9aa70c6f32699507e1be941ea9bf537c12382412271537e86b824523c1537632483250ccd536e9af8c22a9b32f64a6bc3250242192417954d5a9aa496433092d0a9ab1974332925ca58312ac2588cdc94b7138452d52918cfe50525eac12102462f52076cc6b109e4a4420392c081d303b407481c4a9a716f45ac54d18b7a30b259ec4ef09e2137c59e54cf88821262a66c1d307021b8419483b0a9970e8c0a681c4a99305341b65493824e524aa63c1812615531603e94c38b52099a9ffc1db27fd506e341941aa897072c36e809128954d2e0e5871d0e764d2aa4bc091292d53060549497839651149edd2f5018904d60ec8511018e1c5c09a87088e1b00f404c416788821272060c13f0736072c9ed816701822cfc38653db8e6e2cfe2c1813a87872cfc61483c317ed4cee2f2949687870f0c2de838926de1b745e68c2509de4e9c9ed87f90cfe20a4353862d0b8e303460f84ff24f50f0e1e1933b09ba13bc61294bf8df214a2a1cc5b104d14cee2de8bcd2676171c8ee8c250a0218fca608c0c878716f45e683c309de13d461294bf18190f0e1d086dd29861be41e18be729561a0419e86a317b621041518795268650e460f54c397ce309434093daa98318b48f254bf8df24cfa59fcbf7167e2842a5ec16b034204eaa5dc0f9039205aa807c1cf28892cfe61486dd179a2cfc04f85c7161a16f404881cb151203e47be811709f2403c0b8873b09f6212460f94b98cfe1a8a59fcb3f16194ff614885f4967f2cfca5c85bd0122072c36e8c25274e4f6c9fe87fb0ff21ac40d0878b014620a40b886a717b60b5c16582f0a9732c342de80912972027c2e394ab1f6d52e6a45809f0b8e52b47db479b8f3605aa59fc4ef09f22cfaa57c4ed295d52de3e987fc829305240878192a96b0a8c9a154a7824e529a3c1c2e30f061cb2a59c0e3055d52c6098849ea95f4dfc9ec93a6a95b) (ReplayFast.packedGroup 6 0xac429e953126ee093c69555398eaa08627afcd8f1ebe15a42b18dbf1a6a54447764f5f9b1e0e8c1d2957f0aca54e46f28d5d2a223d7a6c7c2a11b1e15b42b595689eb30054011809c9e73006c04e4f33802a38ce011809a9b470f4c9ef843a9b33118c1e94d8fab0200ecabe8e110456366418882371e66363caa68da32ade118c30082010e9e206c7194f339b325604238822b007608dc16995509c6718c432d8f389b335604abe8e332b0e366401d8e112a9a3ccc7ac82df2b060802ac3c22b046a08cc1d283a1068a38faac0d57d1c220a841158edd1b0200dcac0957f2b060804ac2c2351c91560e300846701b61d243a8874f0fb21c9c40d843b021212ac318558185be55a2abfc2a12ad155f61d183a52965559e11a82371c7d4dae137829ca5af0e8c1d392d69e7f16f49b54e3387460e94a598e329e53197c3184e33aafa38447198d8f08b200ec1e987b90ea61fd46b64e39a86a208a719d57d007608ac11c8e3910461d443db956707460e9471995391ab938ce01d822b0472208c3a887b71e5238cc1d183a5074e01f4135854b056138ce7088e3308ca0f4a794c03b045608e44118e1107460e9479495391e7d3ca6115857d07460e9406d8465056217f43088f289c7355f401d822b0afa38441d183a5074e0b7c15782b101ae008c2fe854b0c2209ac6ae8e391e7e119479487f51cc93ca61e3822b03d61d243ec8747087a167c2d084bd1ebe5504794557d85420e8c1d2957d296655a416f8d80aafb384476e83cd1a6a08ac2be8239054207ac1d183a5074e0abca5982b12ad2035c0118d810bfa152c01b846704d6208c71287490fb21d1c21e859f0b4212f477695411da955ee712957984de3922abbc3a3074e16a496b557582720422ab9cd1d2aba34faab8c57b0b2555be16a82df1aed55b60c480a0aad7196c318556788f60f4aab2c03b286a07fa785c56905aa2c9e01d955084572c9c785822aaac71f0c3a155618cb6400aa92c9fd1e8b2e8c1468bbe9e730e941d08aa89e23150c2e44f0b8496543a115c22b1dfb3bf42b0855f1b7d3bf6773856d1bb108ae1158b269d9f2d041468b489d57063408a4e918bd2164a6ffc5a726a11886a928b668457188411586c30da23a443368dfe9d231b0c368866f1d4e2f32745c66f1b93197c5e6422b845615bc36183a50da20e9c02c8dc90462151473dc6750c79394e2e08ccb8a9618f2310c3a3074255ac3108dbf1cea0b041c68eb28c431884ab58db1199637246da4ddf8c1e0394240938c99970e8c1d082b9071a36ea310c3a30742188466582c105760e346ef4e2b8022007408c4ddf9d2a3726126950e999755ac7488f111d0a559c01d81ff0ea21d2c3db870107a654b422a86778cb618fa310c03b2ad6187c16482d51cd639ec74285bb046638ec3fa87510e961edc38083d30c5254b22ddc3a507420d1a115cdc9045655ac2dd86211bb20b2474246218c4219dc6ef4621aad60e941d382c9007639ecab78e8a8b7736fc1648e74845737241158ee71b7e3bb4767857b2a1e09341198e491d3217c432f81fd289e1642115cdc90456180c2dd86211b863c2c1fc95631ca6167caae8e2a8c4316ec3108ddf0076543c12682331d56080432f874b0e0254b2310c5bb0c4219de30f86d50d861b441d383a12a1e09342fd8daf1b6a19bc2f8865f18b6332c034828d149d1886ab386208b770a847a2422b9b9216ec6ec8e85007638441158f33046655922ddc3c70cee370c73d8f0b03d200ec708822b1dfa08cc300846304021d243a7881b0c6655842dd87468cef55b4708822b046619dc6ef8f39007655962319551a86a080233bc22b046638442bd83c707460e941d386211b9a180423180590462150c2a282b70046038c1358d631b5600e40f6859f275e0f4a115c3a3074a0e9c114822b003a5542310c03b03d215ec1e382010cee1d443a587b70e020f4ca9685930c4216e43a34dc99b9255c4ab2556d874a0e9c73a8e7b1b623a2c01d8059045208ccab68822aae30e941d38f112ad255ac6d88e8b007655be02c8229046607fcab6c2330af61d2c38085930be238eaab5c3a3074a0e9c15882af0a8a00741184f1187460e94788556987460e9477995391ce93c4673d95391e2155961d183a51eb254e47424dc9854237247a28ee6a5af01f41354f459ea60e941d392d703e606fc0dc80590462150c201840707f23d146a88f1d007a01fc0689347005a026c264818b01e137266e495612aca3bb4a87824d0466392474c85f1057655540fe556580765594785950f049a08cc75582bb10461d2c38086652a59559601d956107f2394caae95650b3e543c1268e1b1c4217c415d82332aaa080aab2c3f91ca6558c30395649ca700ecab0950f0466394aab2d5652acf08cca875565807655841d283a700b208c42a181ff0e961c042c985f11cae100c2038e5b28823482ab1c03b078e55840f787450ea6543c11981feaac30e941d385772abf01641184dc9874a0e9c6df8dc31bca377ca8780590af608cc6d782310be215142c9880d2abe0fe46e4555f878e07bcaae8dab0b3e1d1c3038dcd074a0e9c20184071ba6344c23e84c900fe11441f9801d0a8608c2aaec3a3074e556e2d9808904d5394e0ff874b1ca61c04aacc5f10b25521ea438594aaaf1fd4aaad44f0b25554e2cf8746aaa3))) (q (q (ReplayFast.packedGroup 6 0xf4c01d8d1728d2504ca1f824f1a9e19d4241863eab07115422c844d1a9155ce6aa8233041655caaa8cd551ac211bc32e9550ab03147428d85fd0c023524abbc0e508a555462af9577289a20543db955107a555766aa855f0d821b3c688803908e20f4c3d987012aba3584336865d289a08cc5e682df2826345aaaecd111aaa11c4aae865b0072157c1e987b30e0255dca26557f8b1e17a42e1557b85ee0d12aaecd110072157c23883d30f661c04aae944d04662f349ba94130c22345c1638d28aabb344401c855f08e20f4c3dc87290cca34b4688957b2afe4dd43088d29058e557468b557f8a32147408484b3191f12ac647557b8a3a146c06b80db01b23524694861b08a5113628e851b0899112e307844a889b0394226557987a24d6aabbc233282655ce68b82431a4555be0c68506aad70b9c154556985be0802aaec571049e0822aa8c03b0072345c68895318ae2514aa34c51b0a3e517e2d383eca89f146428d8502a89b54b469e543f87ee10146a1542189f202440e586dd07060a64a109468a63f1a340ac836ca5af14ac1e94f5f8dc219fca1f4efda89a517a52dcf69208a0fec82146058c0a1a041554a5983e607c41284a5794ae296c52c4ef38dde19d2773c55f1dc3199411f8594948b29345224edd8aba385274cc34f04d139d602882189cdf1924a5247978f2e0d5a6f2c43b1ba700241ed4dcd8cba12d26dfc5a90b9136c62d383f09b4f18bc2de858e9b1f19742c74d818a8608b26bec5b307e535cea2781fe9ad714d42df4d638a0614340a784da9aaf0d6c15a4d4b8e9e206c70a4d458b3e31fa697c2f7045d34762bd85949a1b1d8c0ff4d0b85ee0aca64fc08701120db23bec03b04051d9601b835101b2096c3b2875f0efa1d24155852f04050a7e10c829f0eb31dcc3ac4c9382361dee01180a082cb34940b282c10ef531b611a81fe82cb05943bdcd191a5d1d8e97f874a82cb15b401d82030e921d7c3bb8165070e1d8cab984591a8a183c54e8c5e8ec70d449be8d3f08d211646a58d450c1e1d5e264939c870f00ec2b6953c84af00eca7141658902120c6a28d4b0c0e03741fb82ab06a255ca03ac39104d601d40b28d19070e095c16082c71af90e1e2b6803b08aa35cc1c38e6e84af15b401d84552a79059603a839104d634d468c8e75045636043ab82e91d32036416380371d660594101852d0a5e159c77695771c4a0d440fd82ab04221dec3b1825682cb3acc73a8d8101b20b1c01b8455074a0e843a487510e9e1d2c3ec872710361c04085810902ca3b84a918c6d1de60d242b586032ad531b611980d908aa08ac23e8edd0c0e10ec2558efd25ee3b9a3abc22b2b0a00dc16380d9045631b43ab4c6f8ad6180c10082a90eee1d223abcc6f0e920804297852b05521d5c10b4c6f8eaa1ddc6864c6d9be255ea03acd1900e9317e1fc8d5698730734a34479f807a028203ac39104d601d47378eb31afa00ec2b682c70f3e1d443db83d308e235f254ec56f0c811e7e1158201046a390a03ac39104d606c40dc80751a4a064416083a3074208565de8bbf06ea2be203ac39104d601d46c0826b1cea0b0411583a3074e085471283512af230c210ac0d9006e0b04aae957725ae3b54776859b0a76152c1e5856704061d243a98777045607ac1d386411de6180c34b87450552085461c443d80160aaa109c5a70b9101d61d18075072e35cc1608c6f06a2084a1cbc56d00760e1e16c953c80eb01d42388d7280eb01d4238821285d70ddc5df42139be235aa03ac2c10ada00ec11583a3074e0d441018c310e921d3c3a5826f0f3e1c046b6835107460e9462f822b074e30c417582e904e209bc10983c703d6036437e80751c7e0e8c1d28c5f04560e9c6188211042a0e84636839706922a7432d81d301f60e1c37083b50f56165468581a8872309ac6d88d131a320e446b18dbb058608ac1d183a71be236ac1a88d1c872309ac6df8d13072234646dd8db51b620e941d08d8f087a0dec1518373193d10f66df8dbb058a37946d38c930d8606c47af8481090637346e9852901ba36fc11583a3074a0e841a283490466196c6ec857d200620343ec843d09ca137c6574f5f87462f826d3c04308aa11642348dcd1ba6039498f4c9380860e8c1d28607054a0a9c6e6848101ca324c08d84690316374a6c7c3a31a3236ec1358db11a2637c46d5835104560e9c68ecda718612aae37383b480e713241f7404b83d601cc025800e8723344c5558db1072236ec15c822b05d20e941d08c61075636ba1c8c3a3074211a41c88dd298c712fc21e4aab9b6208ac1748d13074a2aac6b18d1d18c636c45558d131ac6347418886c3074a1b441d08d8f0ce22aa26c7c22b05d212046e6860701ba0aa43bf87df087612446e14d1d87460e8415c8d691b752aae6d88d1301a22aaa385c70b0f712aae11582e91b5e04e41d283a707422aac547828d13a5343610b8533055109ae6c78d0d07460e941d082af29660ac40118611071a0e8c2a583a704d636ac6f28d63045636ec16e8d1d1b4f09bc6d74d1d87460e9c1d08c3118660ddc61c4d0d87460e94aa682b10a7a34349bb8d5c9a1b0e8c1d282af056214f42a583a7004609ac2fe80d72afa3d7c11595311a1a4ddc69a8d1d1a4209bc23d803905ae0e941d383a1185e369c6194d0da6ee3432a98c3a3074a) (ReplayFast.packedGroup 6 0x15cc9a68ae51e424ddc6964f2183821b3c31e86112b253b2676486c1036635847b18f510d363b340c4934d07293b2636081b3269a3b0e76186950d32356c7908ec89d87353c7a686971d863c860c483949c8f339c56b86d30d8217ec02594530a7614f47a48e471e9a39742f88c2a9c8f146428d851f07da308472384df29b5391e79384bf1e79339e56b870f0a36147c6888da11b2e4d5c1fe8d8c95af1c3ca9895111a211c3e56b94690e1e339c2038d849b3311f4225470f99ce1c3c6cc84071b8136660258ce70ab62b5c564851b0a3e3664abf8e471e4238a49608edf03da167c1e6853725e21ef413683ef07da006c2a18ed309224ce46fd824b045916de2db858ea9c706342844f21880e339a723cac9080e55fc36481bb1dbe18043038ef71cf2561c1b68e889c3b51f48014ce795ae36843878de30a36147c1f6853b28a51c3e56b804b1c8e38746738da118fe1c3c6ee8f3c98ff15ec787470f8e1e15840f4851b0a3e31fc2cd83ec8e1f01bc01985610a36147c387874903fe08cc11c8e13007e4ec405f809302b60fbc763c023022531fe1e6875f0e8e31fc3038601069e3a3c7448f6299cf339c2038e4c9c3b2b5c5648ce71c39391ea348ad69c7b55540ff4ce795ae51a46734d99880e10247724ce78da61b042fd804b0486146428e851f085e01a4671cb53169e12a452e4ad780963b1ca718ce30ac200cc56b8ce728a2513c3a887b708aa0f4c76c84011de1339e76394e319c62b5c72a84011cc52b5e019804b0ac2339c56b8e4d1b321ee43a9956f1c8e565c7908e690582551471e556f8a32146cab7559785b63c8256bcce70066012c2b094510ea21edc56b8d99aafe4e641fd8f171b323cb2673c04b08aa120c019856119ce0f4c3dc875328a239a401f957f1cb2158432e8601278e0b6c1648e471c7a0634ac8c0e30225514601987f499cf00cc2b08e4d25823bdc121865d28a207fa671d4e319ce00d4ace959095af55fc76f804b0d821b3c9cc866d1dee197422d8ce315ad564601a8ef1006a100476c4ce7ab22565c6738f26ab2f538cacb959d0a32147c1fd8dcb085e011c2b880692605565e76385e92b2e538c025959d07f6372c2b880472afe3c5c231948d0aba4c0c32e82330b2251f41e9559daa623702acbcec729c6565c9cc8f2cab2f0fec9cc8ef69e133c243d955918802101c76c558f807e4e5408c55898ac207faac3c18d0a32146c2418506ab0b16a4134557f88fe1132aa7c57b1b8d551630884831539538e6c683fb1b0936262bd8d88a91b15ec77d5329a91a105298dc7d50829379629a85311bc94b062bd8ed29eaf090c7264f498a3a146cabb4f3788ea157c28e851b07a24d6c07284530bfa152c29e862f0c621a547a48f37059255fc7474f49808e4c0c11990029e6f157cabf8de29dd715ec7824ec79d8e3bac1ff8ec79d8e3c6a790c56126513c26380858e9dd70fec7724ec7880a3b62744c6111b3b038c15a4d5584863952673c3fb1de1012e775804b1aaa0fec673477d8ada1df26abc573159534263088d5699cf012c6aa8f211dd651a4ac34acb80824be2392c51b0a3e4d5a025ceeb0e4a1154025851b0a3e339c7a4848308fa367479b803901b634240ad818f26ae3b1c7908e8915963d5c7848f5d0e42042c16c95909ebb1bfc3ec843b087214cc1f083d49d131c946738f49009611f4ac24d0999ce3d24678c5190a361422673ceeb07ee563a671cad10a32147467084a919cd2b4628c851d09664b02392ceeb0096112c79b84590e492006308864087b301442c083d88e4b1c9428c851d0096112c79b94e319b91c9639285190a3a146c2548cdb19c613842818f488097146428d8eeb2b123c841fb8f490096140a381c60115a24c6a025ceeb2b123c841fd8d5507ee3d24068958b1dd633c422a8f5d0ad21c94684851d0a1e146c6ce8489275a00e4218935b07a63a243d887b90f6a1ddc40d804a8c0b1c14381435982b61422025c6030e5215a41e382cb1002036431986310392050430282ab055213a4262837d02421fb43f9878b0f3a1cfca6b804b06b133c639286c10a321474367851b0cda553caa28cf0aa9f146428e851b0956553aac2cf3729c712447844f118a723c429ccc5190a36120c2814ddd8a3a146c28f83ef07da008c576c54b08a52b9636086cf0ce92b2628d851f011216cc1fa44118c220ad2207c411081e4e62392c51b15da1464284815b0a06115457294691e422b24241847d1dd6367479b83fb0072036c6aa81050e4a1ed4a8894e31bb92b967ab8acb9dd656241fc8f209593561436085190d9e147c3368ae507c22b242538aca95cb146428d8ae32b0a1b04367866d15c92bb628c851b1e922bb4acb8f48ab3715cc9bb559986b60e32acbc5190a362a0c2708a8495db2b9c26f8aec94ab146428d8a54a787147428d957895cb129c5724ad1a78618ca52bca5715a22b8c2798ae695a3138c2748aec94ab2b4456984e314a939ee3088e7aab2b4d34976559386162aa2ac8d5111bb9563eac48f20ab1b1b4c36085faab17062c04f55898a36147c9ab94691aaa561e2038f56a9cb1a0ca7294b4ab0b1474540555183b61bb433f84e10702542ca1dd43b0d415136aa8944d0cb655ce2b793750a961722aaec26f04315136aae95832aa255cc6aa855f0d821b3ca2688150f6e)) (q (ReplayFast.packedGroup 6 0x151c2a28543000631fc670870f07ca34f401f8f4915c237947808efb079a1d1c2d08e2d00fa00b406b80e31b1239f2670c44d1b8e3c5416f80370aba39441218d4b040131fe4068c7f0aba000c9804ae185920b5473e8e9f05ee190a226cdfd07c614e4125820887c71b043678dfd07c639f45708e9f089a371c4d293c71e2a19bc16b8dc8889b0f8c73e8ae11d3e37f4670844d05aa0b341f28f151d721844ac38d711da63c142018f0e99c33b4c1f18e7d15c23a7c1228561007608043a5870119c234f41fd84071df651a47874ce187c639f45708e9f048a15840018ae58a32147c0688e91085d1e7e01e807d26690f8e6fe805900061b4c0e181c10d9e07bc1508ae51d3e0c2c11782310466092c6e393050ac20aec5648efb0796338478a879f01b200dc10087490ea21c9c6f78f010c0e0f8a6c4cac91df60f2c03e8d889bdf112c22a95749b131ddc0f787470556166c74c479f9bfa092c6e3856104660a840f780030e1e0f9469e8d1100fa3c043038d8903121e7a6c4c07d15923bec1e586c903760dac0fe87490e8e166c1344ce19d3e1b04367861f1d152b966fe8f2715ca33846e393c71e2a0b2c6fe93c71e2a15746fe86031b121ddc4158e1499c32b9416385611da611c471c8c7f84863942572cdfd049a1c3c1f28ce11a79000e2be857b1bfa000c38783e51a7a31fc73e8ae51d3e09346704c7f8aee15f42bd800307ca2b8474f92d51bde3c54241861125823bac6b8840318fd000e2be857b000615dc6fe844d2a9e092c10493c70a7a3c5416b82dd05963a7c9cc8e7c889b0b1c1698e7d089a3a7a9e3c24b28dd2b9600182bb057a2b929ccc6d3038637f475c82f705660ac400e835b260a08c26f7c0030af61c3c4d283e51a7a553c15d82cd1cfa37bc75c52d580060b5416b8ae49b130b9c17b8e7d01b20aa2572c9a52a9d2b866fe844d849a016469740038af6000c5728f1480072b84226857b0afa14ac29985770a3a146c0018f0107a24d6c688860f1b124b04229803901ae0f4c3d88dfd1cfa1ddcab58f2680072b8429592c125aa000c2418d8901b600e41e987b90e52042c0ad8cf080074b549608431089a15ec24380f300054b569608ae1089a15ec9cc80038e1e000c69e92d518fd4e6629585330a32036c01c939f07a61ec43ec843b0952321a984c18b0a092b862bd845515c23c5422593091e012b862bd845b08d611cc7808eeb2afe0f92226c57b089a3c04570930988b24b02570c57b1d3e2b844d2954f048a14ac9608e39807638e2226cae1134a553c1f2857b1d3e199429585331a22113478a92c108aa00ec9e34ae18af63a7c33286cf0d8219d428e851b027222dc57080db01b24bc6780935b1cf92b862bd8e9f02721b3c36086750cca1464575851d15c21284295939f25814b5628d851f07f24d5ca464ae58c3e1b04367953680072b9422f83e5134a1c3c025857b2a9e3c5469e804300961b240dd80030b5201f4134956d06d5000e2bd8e7d0592146caa0948d0a6614c436481bb06de38b403b92d51d720d4412d80030ebe1d2441652d583120e4a723c28329892b9622f8ae51c8d3c9e126939295cb0f9417b86430a7a152ca5986c903763c9c1b68ae5031217147aec42d013d3c9e1f2870f15ae0bdc321854b1e4e5312723ce4707ca2b947ae80e30d9206ec021811303120db415a8f638a9614f42e44f5d8e1e531456b4f2780fa09a41ad804301c607dc36081b30d9e0bdc32183c10aa200b410f951c9e4317a42e34ec983da09bc41e445f87ca2694387851b08be345caa093991b9637041fb8dd69d8701f41334e478da6070c1414d718d821b3c723445f87ca012c22f8d709c8f19d49ba4d71a7323b9401d8d111e62158422c83d30f721d4c3fa8e5c95cb1c3c56b445f809615841f2870f0a362b5caa08d7115ca3b6401d845f07a61ee43a9851b2a821fd472a4d718a36550426e8d111ae23b7a6f7c0e303124b52572c70f15ae012c2b083e50a32147c068842f0bd22b946f7823319c137be22b804b07ee4b047698593092220346e9cf5d1b431bfc6e94ae58ac236841fb92c11bf63b4c57285929b43090c11c8dee9b2f365c15d82cd1ce1365e74b82c11cd9363628c851d191f36346478aa49b1b129c2598aa29ae33cc41fb8f1687c70f8c3a34d1189021132670c0d127610f964d2870f009634446b38ce107ca3682641c2f705610f962b08d8500760f943dc87530fea35c21f2c51b2a8236341e983f708aa513c6cb43e38a36147c1f283e31905379628d851f00fe0fd2670c70f1a22361428d851f19c1269610689a51bca54446d04de5841a3614106851f134a146c670d35707f23632106c20d134a062c0688f3327052696106870f00961b043678d1115ae356c2ad8d3d1c0e3584ac08ce10cda19744d285f11a4533867038d61009634f4abf8d490d821474367866d0cba124422d8ce09b4f19743174ce79056369a572c491101a1bfc99c40c983b203224d2c57b2afe35241e6851d08aa12442c789a5101a1bfc3ec8de50e8d2b5ea268d388d3707b42ad9552841b339c56b870f1c8e2b947648f21008e1b040d9820d0d360f047614f218da61b240e181bb03124ddc9bc930905060e541c9853b0a7a0cf49c186430046505a764cd4f1ab61a547038d608d373d8c7a8869b1d992b9636081b31d92) (q (ReplayFast.packedGroup 6 0x3b9e2be8ee69d7302bca2d4147828e50c274cc1d9284d088e37b934c825b04b41114e9186fa53d2745c1cd288d39660f09472907b07b441e47af8dda1eba106c0f30419383e2409526889b11347074e5185122372720c903050e237271cc38d1c5b0e540a6836e9c3301bc2cf82589c2b15a41e94e1389920fca067c07d00aa0164067943704c538160238eaa9c031964a584def89fe37ba6fec64905e137ee03e8079260937ce29194b7082d37be2208da89bcb1ba42de93d9201d374e011801501a6061c04d4da9829e135a30ec6cd0d8e18749da422384460c326d1c57d043136266c482c9058e42426c4d05705be48426b8cd71244a0b7c82f4d7185920b1c8554d11aace08aa0b2c1651a6922a630a82b4914f229c4548556937707340eb81d31395269e4d384a91375341e683840307f249c2683d26507fa4982575d2eb15d64bac2528cf49a0b0a8c1714d038bba155a631c291014e4f6c9d348538dda214a5c8c0a90b9e105a569c1e5297d2b4604384d107e52b3e03e826894af077c1df4a4d839e05aa36bc1d929e5198e14c8a0c8453180c154413785be0b2c6d9404f81b6318a026c137009a0f9468889a50e1e08a42af83cd009e34a46a48d172b06181c06e84910a1f00ec6d14137809a0f944d2870f045211343e382f7009e157c0018d171a5a560c01d82450cca38741e9404f809a117c06886d30d82146428f85fb085d013609b822919c20f342af803907a61ed43f387b90e521ec43ec86ff089a000c2878a4d09ba366452b83db097212dc004804f009a198c08281cf278e148c3fb86d71ae210e40a087091a06090c68246d789ba08a467083cd0abe00e41e987b50fce04dc25c84b70f721ca400187b10dfe0f6c0048105273e1994026804f1b32113428e850f0a362b3c7518d070dae2b6a567c61f0a3a146c1268b91288a2e6252bca4d1b3204dc1148ce1079a157c01c83d30f661c0422680030a32124456890030cca129c751824d14d5293609b822919c20f342af803907a61ecc38080f3089a146428e8a4d14ae121c5678ad30922129c6d44a578a3a146c52ac60f08a5293609b822919c20f342af803907a61ee439480f3089a147406b939f020a056c9e38a4d2786121c5678a5509223cc2526ca4d1d060b1c6eb4a4d82b6146428d8a56826f11341148ce10abe00e41e987b30e02147428d81371b32183c2298015027229346c480d11bba3bf2526c0590abe000c03582332006164c25984ab149936261148ce10a3a157c01c83d30f661c0400185191b12163c25984ab085a33ca6c4c0d1089a08a467081371b32157c01c83d30f721d4c2f88d8928a237749e3943f1bad04de1148ce1079a157c01c83d30f661c042268137095612446d4d52d15a34f1c6b8413795a204e42268059045233841e6855f00720f4c3d987010f6a1f9c3dc87530f621bfc00185190a3a146c28f83d5026e33b425a8a4d19e6164c2168233274a01ac1f08013007a0fbc6a18dcb28a23952526c6c10a3214740d9858d172609340348e41269a293414c8cbe826f157c01c83d30f661c0409b87b10dfe000c1ea83db009a0024259858f0b9e1ba429187f70f9a10542f487d91b5203441f0843907f635226d4c5190a3e10ba66dc297018d2b46226822919c20f342af803907a61ecc38087b50fce03cc28e851b09ba121c568952d278e36a425a84df19b536a61e684911ae133be4029490845333bc226851d0a36379476f8d990c1e114c11493c71b8108a606b80151dca33842b080370452374c1148561089a016467081391d36093403580d11c9a34e412181631b5137966778ce1079a113428e8491278e37041148de502723a6c1268f5716dd37962b080db006e374e7ab931499df0f3436986c10a3a146c38783e508be34e46888ef11dbe12446e984831dca1c9476c84bf1c9a17ec2f88cee9ba73bc436986c10a32147472685fb0be233cc56f84af19bd3726308863c9b5300dc98b82009b132b5c6ad4d719ba2090c72c4d4b8ae6092498146d7820a3fb43318141039e1c24a48444d8a3a146c6a58e011bf6157c6b88455089a0f449ad8df31b520f4c3da87b310361c0436b83e51d5e38646cc8d888daf000cabf84811c12386436b8f369b5300e401d89a51b51346e00083d2889b38146e4844d1a3537261e684911ae211546fd855f1a96380400185190a3e03441fc842f1c2617a46e987b1101a0f4c2c7803908be1b5a6b8cdfb1a9638042268d1b1ae236261fb8e08889b37ec6a5844c9ae337ec2af80030a32146c28f80d1085e14142f4815b03160f94670803907a61ee43d987290e02163c36b8ad11b32041406d8e049a9751a470987251a36101c6fd4ae181b2180c9e58eae8daf197470c42298dae070c16f82d905a60b1c1148e191d9a3ac47498059049a0bdc697854515c108a616382d305b237ec75b8e9b1cf2093430886d30386016417b822905620d6c9824ce199c211c42398ef699c3117422a844b08e23b7a63fc7c30ea111361fd8e0087c74d949be43cd9ca23b4c2268dc7079a0f8c2a18c7f1a7a379477d8ce108be0fe47874ce1889a371c769803b0ac211c41e987b90ea61fd263fc03b0ac21c3ca28847128692b86158835b05010f361f185471e2a0f3428e851b0c02180c97843cd889a371c0f48dfd00b23c542ae83e30a92) (ReplayFast.packedGroup 6 0x19bc968853f0a7a14ec29c933d040a54dcac995a3057e0b5c91190a901c6367405982b326420d74998812d290600b42f384190115568e5e68bbf066e29d2a9bc57325a21b3435f866f267a496429e9537269a06b4ad195a584960c32ad1d5a3057e0b5c91186432151568e5e68a75064a2eeaa9bd5a12b060caca9b55a193fa0a645df559f940e0a645f652c18a721b1c9608d2f06dd081e10394490ae61b3435f866f29aa30a2acec4b3184543163138c2a840f018ca2490c5008201a4103559383c64d32ab7cbf7052a2d5a862c5730d9a1afc33790c52ade564c9a681ad03be092c18694d514222f345868a8917b60c5c0488fd4ab2f179421755938ae61b3435f866f29aa560e5fb958185322842ab7c6cd0d7e19bc8f68b57289e4f54a1fcb5309662972862c5730d9a1afc337956f06e20e54a468185218a4974a1f829913fa55d61958a10aadf4d340c2809eaadb52b4508556b87520dc4aa7556797720a44509555397460a444fe554f985a0f0c50855419786303c3138c0c9c6706247198112aa6f2efc5fb95278c4e5232862d0c513fa189c50850c5853243141e1551daa3a0a441478a02aa3b2ea414c89faa9eb063c04f548d97f24bc614c8a12a3db0a5c2c68a109f1315cc13cc6bf0d9a19b2031c6bf04f23e24a4683bd00c647b45fa9109075643e2951c21d061947b688486bf291a0ef487c83ab25e1327e5df833114f5018e35f83bd0d9a15cc337806317ea30ac6148c9f07561a5c92d4c9f8ae6327a031c5730d9a1afc33783bd0a7e1b1ca7a85bd28ca2fe41d5828f05322f3c951925b1772284c1bf82dd058a2c3c83791ed2992038c12e8062a9eb0ef491585bd17f253a6616832b179d52fe07e8b02a91b52342b994bf222d531614b89e2a97f14eca5b935b07f244aaa5bc4071f295286586949189662c22a46d4490ae951cea39911507fa4442a39c3f9080644a2a32cb59286a0a549b38bf8a89f513c501829513d5516e2598a0ca89f0a5c14c8b48a89b30b454584b3184d5126127933ca88f05341b5543596b20a5c509543197ea4bc62de8bf89f1309e493f92f11f121afc1de925907561b3435f866f287d4bc62b991389f1309e47c4824f22714bae5dc8377174d498605a827ca18b189c5df4f8984f24cf489c4c8387022f2a381c7fd104217ca13cc279190617c435f83bd0a762fd4930857325d643bc87892f104a21c0c5e58f8904ee099c044807d21894f6e1c08c2aa5e315cc35f83bd17ea4bac8778b55047a42cc96087031f122f2a975cbcb06522a1a938c28d176949862f886bf077a2fd4366866f185630a497585f1193f2f2c313832b245d320e35f8279077a1b34641910b21f60eac33a866517ed320e35f83bd0a761b342b9866f190608cca1892eb2546327c930943f051e0eac8b2923b248601446d18755101a5354a9652618d7e1b1c9519261051e49c41c09434a4e31b1c5e78ba3070609dca648af8a4c31b1c5df8bf917ee0e143138aff262e4bc4a644c838d9a1afc2b9866f077a320c930927127b653545ab543fa9aa2fdaa1ac37f17722c3c13b94c8a5474a8c5f4d43507020dcc5f4543597ba0dec5fc5431a50648b432f942797ee2f341948a88a7b708f41239164a4e31b1c29f92c106da05540a8804128c9498638192610b1a0a545fb526196922d641bb8b4699074a0c916865f048e2d5a13cd26104f217c429d824f25d6320a881d0c5222210047c550c5880e0fe47c74f898d8e1afc1b694c903562c2c1e0837f17e9320e87f840707f23e249ad910284f3498429d824f284e44646418c9f225a431401e82789bd701f404e4c83849e446429d86bf19064f6c6f5912ca18b0fec7cb4deba2160fec7cb93cf159e008c86284111bd5320e885853d0a761afc93890c5190637ae8758351254637ac1c0838517ba4f1457e5427a4c2093c2ba542595ee0a3c57f54178c5a18a46165317a5564b1c1fd901284f314f429d86c70da64b5403e82670142027413c814d01a64c5a9edc53b0a72106499193458bce4d141f8531786d6532c17c80e705654b561b694c902aa0282951cbcf177a0ddc1be8bbf278a2be2930d33d24c217c45aa823d262e14ec35f8bcb25aa2f9495193daa5ab0de41b992d516154f6e85b83f9193e42e298bc53b0a7242d4a0c85e521fe101c1fc8f8926a2440a930d33d262e442c11e9261217d4f3e06893cb807a027264fc6c70832327c1f85317a67a4c5c885539980fa4c929adc41926a14cd63019354a62f1afc5ac8b4307020e145a493c515e94c563168bcaa54714f429d86c725824a8c1b682f701d60aca975c6bf0e064bac61552c18a7614e49605303808e081a930c53b0a721afc02c94191a5e09dc95190eb218a1c0c9308351052a2f72114c0d904514c061498bf4a5e309dc76152eb97960e041c28bf525de2c2a381cc2b17ca1c0c1bb92d5a78a2fd2960c277045a006c13352a38d8e0da41b5827725230214133527184ee0992930c3c1278a1c0c14b81e313c628041be8a128e072c2ca748c2a88cf119c381476585861d92848c0b929413fb614894489e531574794416584d60592637c2c918dd3d5e27092909e93075ca12473586f61cd279bd50f254532761658c9c95d739444304add95ba2baa631c1d918c53c3e01981fe809f11840274eeb8abe4f3a570c2cb15c1))))) (q (q (q (ReplayFast.packedGroup 6 0xcc418c8ab29947328c18b8aeeabd301446d15125a24a408416590e0abcf13ec56955e580fe0272ae0d5c104f93e5e88c8f9707f644b2af1ca6d174212ac5ca55e194da2e342578b9aa74711f424e40cf807a4e8c06755c1816e0272675d5c115de33ac2578cfe99772b1466484af1975577e0ac836ea8e751cc896911907ee44d2aeed0270be240a2ad5c09d2a0f02dcad546e78dce074ca8355db998e2b0c2548cc0ab83570457484ad15a9570625984b119c93f4e0db8fd304f950de0ac814f072543163c28736952f2a5c2598c56a02b12cc4ee42e589662f3210cd0ab025b17c4856406380c60dc40968219202a43140348251141e2a1c1728bf527aa308cadd9345896630a2172c1d1051a2ed410e8bd9063a0b9461486e7286e5362172c6bf0d9a19bc1728bcaa18b1afc5aa90c52b26283cadd9345185143165aa8bf50526283c86295bb8d7e1b3433a50c5985243145435015843204b403186cd202a56ec1a18a87185212cc25584b1184630546058ad30aea11f424c55bb86e21afc5fa95bb18522a1c25984b11846571c60555979c020d2a80ac063025a086480a8c29150e4f461a584ab1c023052067c6d50da600f403580cf27a14056ae08a870d8e1afc369833f1e6e1b3480a95970cd940565438bcb16aa1afc366866d0c72302cac780fd204e08f480a55c1ab820d32ae9c05900ae0c3aae5c35b061d54fe008953eab830dc45fa95bb97960c4435f86cd150e19b4172c61f0c7230ac60594cd01fa1e9c3c282e4ab2f18e4215925b981644862578c22a18b10acace4219825a086435f86cd24b643149ea934d035a19d424f875b2b760cc489050c5a4b61afc3668675218a094403492c0a18b4314adb52c1aa3a5684ad3821d062e0ca45e84219825a018c10c92c0aac7283414b8b52a96f0d2c98dce0122471d6c3ac9121950a42c62538a808eb312cc2558c128b1b0b2c85842198a7614e410c80bf0856109406880690bce09b42c685f1296d16361d486c70da61afc89c91230af6163479b90bf047a01443ac458d867e3804671858d0eb72a24612841d8952305a10cc3b70a7a14ec2ac85390eb6179caea95532ba61034210841d08320cf41a1824d2b6a55acacb82190be2445c89090bd225643a41e381eb0b020f642ce82a52ac5086610c91ed852220eea2d89ce8eb715d430f83b707520c442e6826d0bca47b4119833d06860934ab586e3043217c488b9121217a01442c087592b9629f453b80a90c92199c41d83f9263508662ba91392232448cae090bf0b12014410c875b0f861edc1ed8491094644c47758a7f090240a28f6c57523da17c488b95a32bb618e41a594ab1c0212ac5048297169d576eac7902708e257665a68297140d47b68f695a28e171c2c77551eda2721b1c36986bf23da3cdc85f823d2b8147b619f8e01295647b42558b4eabaf027c0c78ad2abab14ec29c85e7084a570eae195d385160a5c4fd4e33808638caae8ca7305162972ae7cb4305162e8aae6d2fd0431572e2c080510522086425595c98eb61f0c99c475984321d6414d55c393d60a445a052c180c604b496080692b854b06ae192c122720344a5bd4b7222d4b061a2805f0be210ac7008ce3071a0e5411e814d258242faae3d33f072957162008414ab87513ca8e823304da0934ad395c10be242f489085750b02014410c875b0f864ce425584a52b0618e4acf55c1a27242fc2be9123223201446d1875b0eaa1f0c40693390956400aadcc9cf052229caacbcba5052227faa93ca7b051e29ca998d33117ed541ea6b9437aa0e0ec2998c28f176d496e87d85f121f14316ab7944f085612cc5f9829516a53f4e1b08085286d081e1b08268825b1afc3668573025a081ca24866f27aa3e269988c28840f04b410385730d7e1b345fa8bcb1f1219bc614832b218a496a7c4cf89049e0d32096c207025a15cc03186bf0d9a5124337952727aa4d34ac981ad03be4cf410295b92b763f4c4e782912b2e29ca7e9c3312472027c7e955bb94ea12cc5e455b9979a55b45448b0d01f256e418b92a317b556e691c906f1c663f4aad1c9cf052e2972a93d449025a081c2b995272b76568c53a80d12b7256fe7e99238ab730cac53d55a3ab460cc4adc55bd851e2ee2ad1c6cd0d7e19bcad195b8ab7715cc36686bf0cde2a2436686bf0cde2f345fb83292b7348e40688fd2ab6f297414a8a7aaa4f15cc36686bf0cde560cad095b72a4d3f4e2038fd2ab6f0cc4ad355278d9a1afc33795832a4e496aadac6d50da60acc158835d01ce0712ad9c06d07e156c62de8bceab5f063408b55ad89662ecaad5c07d04f956a60c7848cab4f29ec14c89ceaa6f189ca1a54aba9562842911d223051e0a545a0522396920a2c5d44207825a018c1b885f1289254dc54385730be21b3435f866f18522f2cad385f1040e01a450742078be2488c37381d3076217341468bb50bca3004054865d0f561f54103923ca9b3083c10e94d8ab4f2fd49ea959caa6f2a1c2b986cd0d7e19bc6148b55048e4d14507959317ea1b9c11e837103a60ec43d387850f16535c5ec953705422f2c32e82e0aa6f1cbca41c4ab18294d161498bf527aa4cc661184b3150d4c8620c930f2689081e1fc8414825b15cc03186bf0d9a081ca24866f24b204b46148bcb24470cc4543412da89249642b986cd0d7e) (ReplayFast.packedGroup 6 0x15641e1803303fe1d243af85b90be23864200840725264c3c8c945b9846654741e18559006607fc3a587010ea21edcad3826d0b7245de0ff874b0e021d443db87490eaa1bfc8bb9243254e45ec1e984a52671490e2bd85952bd252348b95177a56a4a2c8bb83d30afa12c480145b9ab4e08cc2ac824d2582496491d94af24850f0ead3951d0bca09b4119853b0ab253c42f892f51fde1d243af85b907f20f0c800930f1f4d53c62ac90111fe200ec0ff87510e963fe43db8701295f15ec801948d89620f4aa3dc03b1f914bd60ff8f0f00763fba8c5d5390e910f0e70c883d04b256cc8004253819e094c8c586bf07522a1c507809f278a077c1b88c2b29da0f0caeb959ca317033c129853b0a72462c2f38421013e077ca7691edaada09de8f68276a3171afc01e809f013a077ca83824d269909dead68a7284a7033c1298bf5141e0a345da85e5180202a40eb808d0d7e173406187170f9a105404f92f5085d094e12985bd2919094ea8e803d04a656aca8e824d04ee4b048c54253aa3a00f412995c12a3a1794ad386bf0d9a093433a9583013e10bc258933f2b3d4bd61f093ed09fa3072686c03b1a1939d697a80c28d57160473a40cf80c6033c35594af03c6033435f959303f2570c1218235085601942ba947b184653c4543547b83f215d435f83c128f652da3acc7590eb551ee29e86d50d8e1b4c35f833f0c723cdcada947b2ba957b6961901107f64a9aaead17b2066457416395b0ab870ea405f855916aa5754215826d16a6297414d876f0ee21bfc3a581ff000200ec0198fe71fde15ec25483daa87f50fc5ab55438ee2550aa57c0cf00c607e4a578a870856308ca788574aadf0e0c615554f839a0e0c41f54af819e018c0fc94af052a29ec2158bf30aea12cc257956f0c722fb2a57c06303f2033ca57842b16a552beadb8575096612bcab78639169950de3f587a4a7a3488c5aa537f828205b4a5c478381f204ea39bc4b316191cd6a1b84d88e63129460a46ab81a2033a0b7c16f033a05c20e3c6270dba1cdc39d883710924e1c35386b12bdd057e01b81fe819f018c0678735038e090498086bf141e057c1de93d5269a0dc461181df150e2c2c5e580f928ca30aa0afc735038e08d4120878316162f2c9808a0f289e1794600815f18461cc454386ab27a230a2355c0f906e2072c19f8bd9024204ec395872d0f0e20a417982ed18561aac35882c9295e1a820afc0a90a2e057a398c0a90a2e4dbc611815f950e03e40af8bd9067e4d120afc1cb073a048409d872b0e62160c3c387090e361fec17980c30d56057c291478384824c0435f93c525de30ac5e58a8717ca0dc450786bf03a21e0c611937f29e312bc605863926891e0e3c18c29297b4cfc9d1c4b118151e0e19f94f917b2302c09082a30c5a03f43c1813aa6ff308c13c93448e6b071c98086bf0d9a1cd49bf93d52bda52f4338537fa7460a5c4fe94c5046a0904ad194bd26de4dfc4ff833f295612ac2588a0915a6281c23e9318a97b568c14b8a0d2bda12bc31c8a06a95f137456953a383f215d29bfc371039203e4090813b0e561cb43c3882905da53c417982c9054628243588a01286a4dfc26e84e909ee282c503844129f91cd60e38297046a090c980853d0d7e4bbc0ef934d2b464e8c39a8a0d295e0cfcae154af93fa280436386d30d7e27fc15882a31e6e457239ac4af140e18e439a53a3838e4c04a1a82970d7e077c9a692ef046a14f4ad193a3295e52ac258933f140d52be4fe8a01067e53e44ff82b1140e0a8c31680fd22be4ec483153a3941a09e439ac4b32955071e5aa94af298a071c98086bf16861cd41de93d5297a2d4a39ad4c50d9a0c449d18734a97b0dc430f8de528694e8e18894c513d6297407c94bd16a6553c1a58b570c7e12ac5a7813127462b4aaa7c639022e02447bd85f11ef952f61b889eb286a51960e584f3201e1fec3fc8583014652f239ac61f0d8e1afc9b783c116a606ac3748a5d01f251941c28735201e2d1c3fd836b0f0a0a8417154af838e4c045a18b55286a1afc9778b470d0227ac0ef934d278a0dc452e94af16a6553cae1d33f0c7d553e52e8b470d020dc429e833f0c7257c45a282b12b5e2d3415180fd0b7a4182a57c61f295e2d3431c821989662d5a0e3d3010d7e08641de93d5269a071c0ef8b4313d62d5457a80912b8508665aa954f043154dea048b509bcb13cc6f24219a98a2d0c98086cd14ba03e413c834b16ae50fca9b8b5714ba12ac5a781310432045c569847f0939553e5aa95f326020edc1b886bf2a9e0634afa93ed16a557d652e83a92be9553e98095f3286a29745a18389076e0dc41d4853d0d7e57dcafc954f0c4e086452e80fd267e2d32afccb47067e53e45a282b1169a0a8c31680fd20c557de1d48b532beb09e4259954eabe74c0435f86cd26de0f040d68b5314ba12a424f8b4eab870dc45a98a5d01f24d4ca1a40cfab86033ca2755f18c3e18e49f68b4d295e2d4a9a9c4f3201e4d4c0b855ef8be2199aaf6c2972b46516ca5555c3a6021afc9e2809ea98b531457a544fab862d54507828917694c06a278b552602283a85eccff15de33de2548cf6943f063c1ca423b848e08ec85e49d3abda287c4e8831913a5287e1928331143d57b65148bcd062e277aaf5d3d5085d328e6518bcd18d20c945534ca39946)) (q (ReplayFast.packedGroup 6 0x18dc33655638bb657a4ab155f18bb6177c2f180632bd657bc14b891f12423ffaaf7c86310c2155aaf5c8dd11be3ffaaf4c5db2b4612cca5555d988861262aebc5db2ac6568c25795c8abab110c98c55a3ab462a1aab1d563184552aea558c28ab93576460555c394220a345db45bf8b7e28329d9c1db0dda13bc9d983272a152d46ae18b52969f1b1c2e68b4f1bde2d42adaca0705122d32ad6c3e1265152be24f94af093156ae0408266a947051ca30d4611d71516e07c8736a05f084481754298cfe0504350941d02d54d4e3168bcc9cdf15bc3364c9f993e0cdc1958a748ab312cc53a40638ab210b403145598ab210a403145599cde27f473785591406273c5068a131d9f1bb40e984ef27665332737ce6f0ab23b3a7a2c0fb02dd3b3e03185db1e8939be2ac80630bb2176c36385bf19de39bc0ec86df168e13bc29187f710061f343d694cd17522fac57f8eb928b22fc41ef814f09b213fc73ac4af17d939be5dc828d17f133be539828d14f516fe5f9828d1765156603185bf107a156450889cf0852516a176c78705d91dbe1988cee8ab3156403185bf0ede39bc2148a849cdf20f45448a750d7e07643728e6f14a6515c977837114f22a2c34084ef29464e1a737c83d15121b940ec80a7177702442788bab9cea148a3b7c559073e018c2df86bf0b9a07443b7945725de077c1b8934d29da0c4419e8bbb175639bc2148c249cdf1afc0ef934d06224bbc2ec85cd085233be61386db17fe2f8c5eb85170d020a8c0908e6e97770e7c2888ecf177a2f3c5e68bbb0d021b7c277864919dd3b3e2598be7185a2f6c34082a30dbe13bc09085230ff61fdc3c582ed8f2a0bb413783548edf16fc2ac80630ede20f458684b308522c2241ec6bf0d9a1cd23b7c0630ede20f45d5c429179120f605387390852309a39cc0f903a20e1404884f902e21ce438d80c28edf1afc366876f09661cd45e6476f968e12cc35f86cd185a1cd61a186748ab30ea42df823300c6176c2f48a73053a1dbc3ba875f102e176c119853b0ab217dc5dc85db08522ecc5d185d9175602a40e885e90d8e1afc2e684ef0dbe148c6f987f72ae21f3420a83df07c220f45d88b4715ee515c977873504ca063c7d38401232d2d1e0e880f901224d4a2dfc0630bb616fc526ca4d168e280c14389fa968f27ac526cecf05260a245d449f582620c3a2dfc063085217642ed86c70d7e1734ada89f52b82570c0ea8a4d28ae4bbc1b895ab0dbe16fc50289fb140213bc34085230fee1fe43e6882928b23ae435083df141618b439a84ff140d16fe36f81d505122eac5d380a909de1a0429194150fee1ff43e6871b0b7d293603185db2b6a27d4ae084292b86176436395ad168e28144fd8a1309e203e41c2900f09521fdc3fc8a090f9a028ca2c8eb9149a0f7c505813d28512d1e03185db2b8256d4ad680f903aa0a240489353177127d603185db2b6a10a42ec86c70d7e29745a08b4b13ea2d4cae4945725de0dc45a38b590d021b7c27785230fee1fe43e6882928b23ae435083df16a218b439a84ff16995726031842916a629744fa85db13d656d457a80f901222d649a9c38526a52d3e5ac8b47168a2d4c5a786810dbe529aae1ca0d05122ecaae0c9cf051229caadac9fd16860a245d155b396ae28441448bb6ab5b278c1448af6ab57284c1448bb8a7b313cc807838527b144968928b42966b56ac59a8b24ab5703e407d8c88966b03f459a54bfab5652fc57c55ab81f203ec5e154e5873a53929dbd3b70a45449614b89fca1d3087412849f583aa07444fa4d719ae24494874913a972f12a45cb50e985960b7c874559d941a0a445d95539ab921aaaa78c1ab09ad018e2e38062a9b30d2412854af82561142a46c4b32b054f460da830ea77304846fe52fd8dda4ee241ac829106944966b890269b13362489252f5896629ea971d51d141e49c69388bf4a4474f449118bf5050e2ed266fc4a919bd033e985813280c715040318069019d4b062778c0ea2ef12bc2598c0ca2d703ac0e24d0d86520c745dd4763a5c63f547e483f91f991a463488804882f2fcc1478bb287bb09bc35592fd10790f0e2c083dc84a705640a8845080c7033c03182530786283c54386bf082e17945da828d014e2fd43b193d5269a308c0ef8b0b01220744061871b0ffa403c61547638686343220bca8703a207e429d85390d7e173436685e7180209b40549177082e094433a8c2929b21e3c38e87d50b7f57140614417815208cc2ac85cd062209343b1841701863c3c3a587012ae2164c2be840722d5105e38b871b0f9a1ea420a84170b3a55c440b88110ea61dd440c81fd053a542c2df5243901a1d54355517784da2a1c11985590d7e1b347d281ff22ee1d44126821d0f6e19d45ec8c29064a12c41e9923a9f4b00ec0198ff09a1b30a4210959c8b7304c418643c38d7e0f0c0fc85390d9a16e42f280611a1a09449ea82310cea4c6a686c5e5068655b421082768b730f0c119853b0a72179c13685b90be21d8c12695ea8ec715643b18f0f0e921d5420391710d564a223b1c5591f463fdc97a87630d5516e629d85390bce0f0caf5826d046607e42ac824d0686343401981ff0e921d443aa87b70aea16e41e984550c7d16e694585b9254d34362ac90111f4a3fe47f88d0d2bd116e6af49172878754742f2826d0466) (q (ReplayFast.packedGroup 6 0x1a041458ba6884f040420b91ed29de2d4cab68101082e47b4a778b590202105c35f91ed2b2653bcae780f903aa0cfc5d281210622403c59f87fa882f2d2c8f68101082e15142f4854b0bce1b342138c25095e45dc6064b4ba3da040420b85450bd2152c2f38427082e1b345a59177abb21d625a5c4b31695105e8f6810122ee4cc4259842b082d4a0e21591ec974b2e941458b44a2ef45dc35f91ed2b2601a41a551778d7e45dc941933f2b3d4a0e03185e92ace0404989956b284a4cc41ca863d2ade189c1c285bd2505567e0809313266212cc20b558383e607dc1844ec38b5a3b0a989c1010d7e47b4a8e93130966560aab6caf505162bda5accb5905162ee28bbc10122ee4cc4258956c90171fac4055177a3da040435f951d22ee560e2158b52aadf56f45fc479b9d220df409f879a96a72d4c1458bb2aadb2eb41478becaad72efc1478ba2aacf168c2e2551d867a564a989cbb705162d5a5a6cbad05162d328f6c5e902025474a27883d020255b48f6931302021afca8e93d52aa64dbc1b8831103ca56e499f956f0a52072407c84dd09f6559c0e3816b02822ec41488a0aa3db04048f64d038bc2340a989c1010bd2513ca8e95b9262655ac4f584af2b3955be57b829113c555ae08093132b7212c4ab65313975a0a445034bfd8856308a080c5db0202018c9898a870bb6247c4908fff0d7e1b345fe85db123e24847ff94830d9a5762a46c63704f14c4e2ed810118162a1c08085db0e6204042ed948d0d9a018c48f892126263ffaa46c5db02022a1c2ed8101096230a2331d56f161508663d3878505c50406331842b0202198cab58455043227ac2ef85e300c657242a8948caad7198c21582190cc604044f595a70432198c08089eb0d9a018c2f185df2b92567c25295dd26274c4c13c54dda14211648454fd38032009c0504e75870a2bfa4f5c1e529d90406331842b0202569c080958300c6178c2ef95c9096212acacf86cd13d6576450449eb853257645f741018cc608642ed85e5106207949b78ad32ad61b8c4f58a7d14ee29d428b86491cea294c4e7837129ea57c453a8a7f2b5e18fc31481009ceb4dbc1b886bf0b9a4bbc27e8a7929ca2a0a080c10101223dfa4f5c5db0cc64dbc0f286bf2ad60dc456985e5096212ac73a8c05267e13ec4f54e758bb6198c9b781e52ad62b4ca7a86630d7e176c9b785c70d9a522c10c88310bbe179403186c71cea4cfc1c98fd32bb23ffa7e9c1f503e607dc7e9836e9ceb12c43718ad309ba4dbc1b895af0c7e39d4af98c0f2a8216f43538835906a5372af9c65d0be242b4a5f84fd07da4c5aaf8ca8b09f6502454155eba8122f1a73ac4b117a5112636385cd034604f40a0841515060f7c22484da8e6b08741a085b88cc71cd410c8e7517e601a433155dd97de0a645044e759cea1cd410c80692b4d5726af782992ac7240c48285569ceb39d439a85df0bc6018c3669563095e5234a9b85570d7e1b34336863717da2f0c7678c0ea91b177c2f180630d7e1b34acf866d0c6e57bc7ff82991205522e1e884989ceb1cd410c806929191d6e0fb83d10c36155a39ac6bf04321b3439a8e750eb61d64542475b9cea1d6c73a84b3216120c619e948b043a20c273ac219107a572436680631cea2a2461295d922ed575e0c78508ab93196c0318e750d9a5724aec8b4b96963022ae4c0631cea1b34aec95b7969645dc53f4e758bbe178c92d8e752869568e44888930aad50d649289290aad496e48c891d0aad39d63958fff0e5b12cc448472b8966224a10cc5db0e564c0421585db0e564c04a9b80630d7e1b34396821912422a1c6118fff09662ff6af48c2884331cb42ed872b260254dc03186bf0d9a56dc5fe8219052a24145f98fff096657a45fb42198d7e1b345a995eb043218dc1a2867097fb1cacadb872d0bb64c04a9b806317fa0a544828bf31ffe5754608c4a917dd2ff639680632bd65754671472d8bb6496c396872b2b6e0a5473a8bf293d72ff45828c1928123042485cadd13d51cae395842b12161caca9b86bf2b26018c366943511262a147ff95e906962a2470090b0a86b54dc35f80630d9a50d4ab195e91ffd558e1e8891d093212a4488553783ea07cc93054358d7e564c1a58e010eb1086610c8a5c9217242c215872aa7cb52fc53a8a7f0202294a92dd25b150d242e03185df0bc644944859435123224745428557094a4f9460954359216449425784a11502018c44985e30bbe2244a1a490ba24a29fc60484a9180a018c48685e30bbe242ca1ac55727cb1afc366866d2627183c24c512593d62d2c54484af18492d2e25884ad150927ae53f917718111cb652e8b53095e2d32395c5db0bca1afcad1956326de0dc4395933f15a6137427d872d13d6283c6008c2b161630740e880a90cfe02441f0883927ca030a4f5c297286a5314502940914151cb65aa8b4b16b254dc57a472baac64dbc1b893d50622176cad195c92bae0cfc56985c709ba56bc3968063041257c42ed85e50d8e173413c860f13d6283c6008bcb17b2074428b80a901fa0e74090813b0e561f343848415027a0f7c1f084db183927ae892943501fa16f4aee824321511cb618885db2b462d544f58b43168a03f409081d104f2187c5ac813b0dba16f4989872cabaf176cae495a3096252aaab1d5f10d7e1b34aeb95632bd3) (ReplayFast.packedGroup 6 0x2604467896b135a19242738146aa3b1bac1da50a5997e12ac5604abb95762b0220bd0a5066e105aa72c6eb0be92aee2568abaa98b03bc24444c58cfe050427484c4a94f0f44a46c019005651960898486a8b7059c2844cef82a633ba14fc581053d25e64bc88b6a7e313bc291479d8b5610641f647978f2e37f235cc39b0c920c6415186b90f221e7494acdfd18d706841ab484f83b24fc2076cc6b01da213c20484052529509627e93eca7e3024427893f0a83b18f424453a380a2086a3cbc7970f112cc60d6852886f30de41bd8b30a70f13f4a0853318e52205a624c0a9014e312239cc3850e7105c607c8170a62741948f382c721dd4a46414869ca5073ccc99b52718b7a4972519c0ef08a127464e8957514660cc44ea49d1979a288419b89d0878701441e1521d84de54e26f9c6df1be547b6441828f10d945de700834898a3313c62c84a918a1313e25984ab189d44ce0728484a17b145cad650a5882e0c7c44d497992f20c744b04cf787ee1014800429f80a20a7a639d0a522660b1c90e4c17ab7e49625acc24f2b492d4e185824d061d1d6685e8b530eb22ba25a9c4b3095633ca595cb5316b22cac3ac8c1696b32d4c5ac8cf718e52d4e5a98b2b182e129c55e828f15252cae25984ab16552d4e5ac8c7309522d4a858c3fb211539462de8f5699df33bc26d4cff8b7a5052652d13d20520b2c8754b2f8c220aca592cb2518fa32941bc8b2e99df1364223850c98e72bbc562828f1531305e5748ac1051e2a52596c37306fe0e045964b5398a20a3c6614b2b96a6313a0b8c37f0bb2519c0b84b1386fe0dcc5894b2596562c941ba8c7296570dfc1b98b2a974b16ac1f84b5999fe33241478c5896a733cc1478cbe96a301ec03c81c4969b03ac1ae82ae969716b41334a7d8546524a50bc1730141254625388a6923b121c246860f0c7920f6259883c91eb03e439c48a1823e0c3a39cc67f09d2050439c483d896232da405c05702651d662538ade884f13c450b441791420c944a8410190d20c9442d40c1a98a2c2a031c417085a04040608427107a1afc36695e900c5040620b842d0eb204040608417084e20f42dfc4290b7d1d6620b842d02020304213883d088612bc48e46d7862e2f42031c4170bae175403188f52ac5109e20b842d082e0404213842916a1109e20b86d70202109c06084af291a2d2a341c0430141105e3ac8069082e1a0c3ac8a870856308c2548c15018204049118759082e2f2c0f186bf0856308c36680d1093e126433681b5088211f4240861f183a064c615944516151d6606084170202513c50795bb068649c2341c417150e1a0c20b875918151dbe1948bca8eb3105c21591208d07105c6058a8701820404a278a0f24e227ac89045d9839a0dfc1d840c18182105c3b78a86818317640608417085230a22ecc0c10d7e1a0c99f85d88bcf15142a585e68d0703043ac8429082e0404938842b141d051e28b81470d06202a47ac5d70baa040403195ef11ea0a3447948f58bae175408080632bde4ed414688f492532fac1f08bf0923b2fb45d6828d140d1b5e03185d50bae57bc0808b4d0dad1d662ec80c126de0dc40f284170d7e1d643b7c42901811d665858c2b1796072407c852909ba13ec60e81410cfe1ce60b5941d270d176606084290bb11b5e2eb85d50202018caf78a7d2769176620b93a28ab30ffca2c444987a24c6448842ed86d24a441b540c185da105c543842d01810bb617680c1082e10b461442ed818212cc20b842d1845030608080c1083a0bb4221ccef139d1076ae18bf685db12cc2df40c1882e040403186bf224a110cad98c29124a24a45088a89184a4ed4176934d03be10745e68bdb15120c5c060441dabaa1072176cc25151204045db86c70d7e1734188833d17b62f3409080c1278a4bbc616837117ce1b7c34082a3294e0bb460b87f71bde1b5c60f40c195122f6c0908bcd184a1444a2d8b0d01822f9c224837128ca30b2224c6bf078206ac0d6844881830de4060444995121b1c366836b033612743ac4443a24a04042248a0d150a2d442ac86bf269a06b420b8c2300c6246448e93b50d9a12ac2218c128ab304045d9839f082e308c2ec8a850d7e173419e8bc90ab24bbc3b74559950a2f240808bb31612309c05387388893449422486bf269a06b420b80630d9a12cc543889111264ed42538a810887110c24e4449a24a11242ac86bf278a0dc497783110dca144408086c70b9a12cc2138a8b14f20cf43408a77294e192454094e5169f37bc5414449a24a12cc2244b4d91ea0a2446f4a7d9ca223ca224c6e50a22105c0808063150e273c53988911126294c2ec81d9014e4ed453e90b1088611243fb84f10a4511261cf86cd0f9a1124384811f09392d2eada8bac884f570452e44178202105ca9391ed0856109c08091ed082e1afcac98b4b03c60f041b883110d8e17345a792ef169a54745428a77151229d45458a790a221ba4324868129ca529c5418def15012d3e08091ed082e1afc5a581e307820dc45428a53151229d454586271bc9109e941810123da105c5a58426969b040420b95d0969753bcae84427950a56dc5444417820217a420b922300d247b220bd1ed0856040420b86bf23da564c19f94ef03c60f041b895cf06222d4c0ea842725de2d642578b4d0b7a13bc7ab9415169e)))) (q (q (ReplayFast.packedGroup 6 0xd5c78d8ac928d238d434d8f4c86af06946eb83fb07f2353c9ac8f4c833f3b9436981c30a36147c107819f00da0fbc78d83fb07f201dc6a78f4d1c8e38d20f5c1a51bae2694772845508de11941ab8f50833f3b940d28dd7134a00e40cf83c703d61bf40288f0486af112c79842ef83d61c1a0d2cee50ada00ec177804b034a000c0ff874b0e022b921aac5190a3e034421742ef9dca353c1fd8f1b080e51a47a642e18ade36fa0d3c07d279d067e06d80d9033d069602582431cb906863018601033f3a0c9e18f30828b01bc092c1250a5a14ac0a1d5cd04b104960ff81050e9214c43af8258820b462c0ff405386320a8c32486810db6189c6359295033e1e044198841107e341417086670d421a7c01b81e908da156c26e81250f323a449a1835706aa068c0d081a5028605142cf8dfd0d721e343c885eb0af2069c11c8745020a1c8439187e509de12dc17787470dfa182424880528e8b12cc25582ef0e8a1f043de8705173614da177c91b15a60bba3a2c9750fc21d145cdc4390c1125d63b4800f04b2014c2e983d485df10a44ba41a7806e38f2092c6270d021b6c1518319252a210434f85b50d42137432488330cce156c3c08d0505c200dc635819f107e0b9c32d878b05de4ee46fe82390afa069c09286b90b9a17ac9988b9b29b22b04b188ae8a9b3083c0fc8ad329b12e6e5cd8ad314c94cc623684f3020a4cc42c94b9b97362e0cb18c6f70bf5067e18c82a3033d4a563c38795252958be328849882af18e431b855682a7055c0a9560b807a582ab16c6512c571bcc33a56298a961902b13c6ff07a905b60b686a0ac4b078c1dd5623867e295ab10c1590d1a0daab0fcf3b08ca3bba1d8d43b076105c619481708c171834307860b037e12720a9c15300593b1e0098ec6a87b50f41d8561d807e4f4aa15c15928551a1634286890aad583e2b4960eac1b021c1f95609802e00a408a4dcdaa7658246e6446388c658343ed87e51b99586e28b851300ee16841f4561985ae3ca2b0bc6ef2bb958566638d9e9b9b14542888dccac27062ca11539d88fe4e723abc47f0ead583e231960eac234f7c1e9560f87a64f7cb06c5130a2a180421b560b80fe00b2b04c7e70f8154ee28b85152a75581e289851501b610e2b02c0e50059580e021818b27e55806332859884ab0d44137825498db15b46364275815e09d297ec1db25f957fe1d286530db157f632286cd05e6083c1414d7d811235f2afdc6510cdd57e600b8025013957d6afa82df05924152afbd365040550e632b849e86c70d8ca1c55f5a03e0b2c86f55198c2a0ac29a9c56b2a3118a69a98999139218a44a753538e9a2654313893e8ee7429c84583f721311d3631293528c27185c30986d8853b5144121874d0ee60a72aa1d54305391836306860b0db14d1e2b986408d174d1c34585b306d957ce0878111278157c62e98211109957be327864d0aad57a62e785f4a807075ca0155dd8ca219b2aecc1d70526500ea0180c6a1470a64a8e4b858de6564a5b1c08d03212d767b282cb1f0927de328849e93db27b45b189f7051a2e124f8d1df08d247324d3c9a72146091411f90ae93db27c414c828f13d927c65ae829113e157563788528aba3541401693c100b20a0aae7c2350482458aae4c1f3050929562468a55090d56f60eb83b284eb174ca2c95bd04e95686ad08bca940f281c5f68299181511de23b91c723be11ec82449a7a366269c86442eb977a0bac5e755c387021b84a1d94cc8f2f16bc1f6419f833e06743cb4c6b8f4e1e8c3c5879518d60bc2ae0c6c70d7617eaadfc6bb0d8a19b2adec7d50ed90436026804a820f04340028106ab730f842e786dd0b7a139433f85f3104a1e843ea84c72b6f068c20a4c4386660c6c5584b6198862d82adac47b070d56ce8e48fb507f6474aa25c291289555be2b6956e998f062c6634abb8b6a2aea39ac6530e694ee619293b8ab5b1954aec542d8ba650b29adc5671e1d16e632c85b8a65316ac9ad51458a2e4ca2851d151046e43524d3c239228926762f283cf21462e924a8c6610cca478a456c8ad134e22d2456c951115a12ac4ce495189662542602ca7f181212a46025355a6aa11bc238904eab4b12842578a80aa2f155cad1925b0952243a9dfc9a3136210cc4c950a3804a3ffa5c9cb9d172612ac535485590aa4efc238845921452b5656a8ce48c6b545c31a553d836a135a852c03b2a7920be2b4803908f620bc31a4c579f6a08e47cd447998ae46fa23bc477209e11d4821447788f211dc8e64c57a19608e48a34ad598ae2b5466fc4a115bd315e2578cde9887310c143829518ad33268528cc8a7cf1ba49f385f496c32d845c154e594da297e532828f14bd2e5e5cb8a6f094e29a25cbc4b3172d26864d0951ca7df12945c947038dd21c0c29153359692297419b8b5696bf197499a49a1a7de5392383c0510e0d23ae5af8b7f051e2e32473c8b1134212a44db488f911e239c25488eaab3f15ac8f255758ac24b42ab7c5650abe44e2ab6c5610ace15b4953556b847255229aad1cd08e6410a663c04308fe4f4a3bdc0150ef5310e663828b18852d865cd828f16c14b2e96592ab08b64a72965c45908de4b2a65dc03908f64d52519c61b14652aee2b2935c907b32ec41e8aba92f3076c0e988ac882f105c4bc556391a2138c4d7552792b2) (ReplayFast.packedGroup 6 0x12b47a64a6d958629b27a8c5a30b5250025ceca6b173a12c45c54f4d94ce12cc5c74ab3a6762e945594ccb8a76332a1b1c36307721b62130c2610bbe5002559d30f04fd2a9e5598aa7063a0c5c63e4f3f895e33ca798c2d308e21f12561c9dd05262b0a4e6c9cd14ca0a645364f1baada55bc88c855b222d3c1637987809ddb520c5434aa7954e0c4c5614ed585262dd25c6cbf72b0230a251eca3d1daa2e32772cee520ea11bc83f4ee588e211cc9354ee1a6764c3a76ac29319713ace14b829916fd32a61c28ca8972f1afca004b93972e2e4a6d1cb65052227e264dd59b2b5131a691a845b24792ace6348ab30652326a12cc47108de42b2003c26f0b3e368c00382589ce7093ca3742a981ca0aa270cce19047a090c85f4e19a27208d48bd4d81a11211cc9544d4b8cba45d2677c50d0a123306264848898832a442548c40988b33bc2844b95890656ba040c5a901012ce659c90b7047a445a59cc243046a45c2518ca31048608d48bc4a31a25608f485c4a1b847a3e52421c84314360a241438a309437286c1498c44949740545254b27948642cc11e90f89487090cae749f5a1f2197487e443d86a210f412d426584de0d445d34081ab0a0994040828290af09043e2c56d164d1dc637887698ca219d23b0c0b505051d160e784e30a45068630182bf0341041e9b981068e2b018c2fd44b98cb227d21abd1a9058e413a13ac7452235082e2648a32826b0dec15194b529ce524a07ac57d1dc101ce2ad85f12c0100360068233080e4804904857b00e6205c3a9935b21be092c59c40738ab608cc2c985f1233d00363b88407078e39e42009203241248042bd8073240a124409a84b90106082c1ed83d5001210341f684bd001a1f8421c845508ba0d5c82a400d880e4804904857b00e64814248820b07aa03d48ac855b001a48343b4875304ea51449e390de8417101c07a820b22b112e620384b9080e4804904857b00e648142488401240604d41f8840d07aa082e8cf86ff101a1f143a984072412156c9008073240a003490685f128a255c486f824700821d8209ac4072412156c9008073240a003490684910af6100490185430b66461c09a84bd01ea4564a0c826d1c321d9c3af87c30fbe1d241ed80090872117482a820b21be51448cf41358802101c90185b30b56150c3178135097303d48ac4135a60a506207ac40714864822039c407241248042bd83c90ee239cc1e38e790812481c2009203099235f4317918701d207b40378591241a19745ca813d036a021c56883ef0a9610349ce845108a6415422a848f1c0200c41ea88570f8a1f048ac87690e2a1f9c03980511c3212d425c800f04e203d409a8092972b101c20092030812481c73c83c70ee213249d08b9507e60fb4009842500d52e5620383c70ee239e420092030812481c264862f01d248242a1854b08a638049c98b39a2b2290e039919e8ee3101c8cf81af0802480c904855b0be201cc8ac8a43085a108c98793e31672016411685430ee20fc2521c407233e482403991590be2156c20492070802480c5218b398466482490095710496205c86f875328a101ce20385f10ab610249038401240608f42be8593101a1d7c37f8b29230e022403992009487467c0d6805901aa48046a584c9240a126c2488a43172a02441498b3903be33026a5cd810ee3004c03543d98992114a039d33907b21244206807324091d866a591e88b2311f47594217847a17c42be855b165209bc3b092ff0e021dc410b8591063e4daa6c0c3f30f2e360213ac401080e480c2068275261e38648c34ce78b5e133c1f947979afa4f841f7462f8106106c1f745b78922480221dc4cf0f2d0036248857b0792197422d86010876003400483db0f821bfc3de881b101a14dc2db862e887718042bd85630922197421d87db0fb21c046734eb38c1e13242284ea585920b6c16f90529d073a0c16382d923fd3a0e83f82c120c5397610e82829c930e1431386a69c8f13a49bf4e3d8a7658a2594c26f1c312c6e58d8b2d06f22ca271ac57d290d35a61d183a11ad138962648e0e9c270a8c8f34e099e224f226ebc615056d353e36e8f3e8b8314f42e04d358b7a4f9a689c3a9179a2aa4a854d05891a384c244472f82621964397830f043a0d32635c3930781318601f960498730e74090873e97371b840a084e918712d8e26f83e115cb148ca3584c68fbb0fe43ee49758dee0ef241fc2cb21b11f9629c85450c811e661bd80528f231bccb11478d852e084405385d1109a50cc0634781867e194c33a416582ca344a067c0cf03891d160fc95f5241a0b1c84647238ada158491c47118066080c38880928e43534461447078a9e15042e046fd8a9a14fc2e046b983ea572234fc32b0702189c171469b8dde0d0433a4609874a04a48b58653061515e6a31819088974ed42fd43c78c123bb41e38df11a6a0e8c99184011da90f1e72483c708960e9c1d18ba7074215e45d446099c920e8c1d383a1089637b41e392eb175115e61b98ba28a632d8c135452d85d23182225cd191d650f1e115826f1c490d5e98582a9807e04620f5d4dd08e2117494e41a583a6075c4ed41a18afa0ba411f8595101a1d543bb821b00120aa20cfc1eb1dca06946eb89a50072012c001855f078e0f4c3d887b51036067c704810d1ea20684b0c8ea50492)) (q (ReplayFast.packedGroup 6 0x16de25489471f7616dc49f8fc387a2416c2489056927f0f3c09c893e9f77251c9d685510c3e137401583cf07a20ad4a158fc301f2233446d88cf0cfe570c7dd4fc387a20f3c2a8802b056a50ac4a393ad0a7e18f415986530c3e0dc426e8fc3119e26b44e081c928523bcc36e89b89f87251c9d685510a7e18f401582b31f83194c5214fbba7aa24127c2c3b106e213742a8802b079e0f447c282b5285626ac4cd867f2b8624141c488cb01f20724a1486df27aa267a7c2c3b11f0a437c8f4920d05a6353c82a4f8587620dc47e088cb29f2063427f899f133607544d58fc31f763dac1698f849f87101c7ab4fc1805600640ad80f9022641441948317120a3c144aa43b18762251e0c689a6927f3eec1fd91ea8b6f0f442db920487630ec4755893e886b12ac4ca43b19d560dc426e8551005614fc1e783d10c3e353c31e894f1f820acc15a942b06b6251c33f843506220cfc44c89050dc2074c1d8443587a20f3ca158947069e461c4a18fc3092210d48c5838721e6440c810518b879e48c47f3910f231e4a14840813900660424a40937c9f870f447e19235210a440e09c88989f870f3c1e883871f220fec8934fc18aa214fc1e783d10c7a461c4a18fc1092248147e183fb24253f061e7920f24020fec7e04eab88aa00ac00c83d122063aac42a510388aa154429f8640927f4eb449f50b389060462793c18d0225353e24188628c634c1c3184cdb8ca60c2263ac67317990aae1a882ab25f64df2635c14d06cd10fe28a8513087d105e1df84169873270427289ac972f1bcc9b34b2d98ea2cb24d3c02b0032044a490c5510a7e243631e94f90c81218e01580191d55051601981448d371bcc1de43e387c607fa2aac6530d35141e2b681fe89174cb41e944498b024e8a1b0c23b134d09ee26f94a282fb0634244413f82fa04fc48281e30a0e20c4245940104f602d41d3855507760d8422445558a0e02d4245824d0505112601581e300424d3435e86c108920712283c02b0032044c13d848b07a20f3ca158021016a0a0c2a3822f1f02154429f863d0a7e1534216842b0b860f4424480d10a0e440a245c3d1079e09eca15853f0bb6559c7e9842b0a1203b2224d48b026509ee0f180270a9a0e4c1348b97078105f609f890503ba02d42a8802b0a7e009c2a683d102fa45aca75827b0566155448a94ed04d218f49fd94010d7e018c9e292ff089109ee0be916b0aa214fc013854d07a220c47c0863d04f60e2413493fb28024bfc0318449891618a48ed427b816a009ca7581dd004215342a383c107761afc6979401122a09a20bec4491062077405a8021004e15342a394eb02fa50041348389122a34bc1dd417d83ba1b3435f86d30d8e564c9e282fd02fa09ea224c0b50aa200ac013854d0a8e0acca75891504d2500435f8f272b2504fe48292eb027e11249bf890d10c524561c490b2921b479c2a8853f0a02190437e83d1125a248448689098b7a4b2a460cea51d05218e9cd8551005614fc00c83d110c60d0c46b888d022612c4a0e88c890c7218c9bf88d3118213749ea88cf274e1fec3c593d5119e2424a7688d709662232484d3d5119e06bc4468121062e12ccafe962b11ad24060e88cda889304fc482844911250bfe17f822e91fb07649f34449920223f4255844892034e6c41888c312c223e60ef94ec827f241409f92ea91eb12ac5e6474182420e743a094ba91bf145c451413f90c6072c8c585510a7e15342a38909125a145c05488df106223f447a925b201e200c09f8c39112504fe1e783d1028204fc48a942b120123d6496815b0aa214fc2a68547079e0f440f286f913d64dbc63595a3286a0dc4a1588f911ea245246fc86309ba024446f918b121202a449681cb0aa214fc2a685471a9e0a5c490842924b61b7c5d54d4fa3162424054892d0396154429f854d0a8e530492d84291242173c6a7537f8dee14fc2a693e8a6e750ac284536ba6d626f437489c4a6d71b8c37289b8a687245447c890111fa04d448852ff8a7e15341e792fea663154429f83d10c7a121297fc1890b8603b28efc1df29c1476e1e783d108ee475c8ef91db097e263a975c53f004e153400c809d0b92440a973c4a91119468e8d191df0592434a970c53f0a9a172294ac6f72791480e27e916aa3cf10bc8c5c5e5079e02ec20f51878ca2522a8b5c14f293944661e785cd0b9e107c4bf5103879e03b2499c3cf014e02a449950bf896612a485f89950ca2262a85fc4a92916262a85cc0bb25cd42ce97093c4926725fc9738932a0a70cfc1de45458a7215142254f97a2063e5a149caff0526278a63ac38316352cb658d8b2d18e9405680a82db1d05405680a902b058a406280ac2c305ba43b27ffd45b0a193fa62b78f4c9f03078c9a74f538dea4fb2791cbe30f322f5a76ac1cf09c64eda6a8cf53080e35425b4c3770d452c9e20383fb1e45290e3788674946328c47c78035222128c6019803b1fd108ee521823b164d286e59c8a3107f608d65b4823514352da67d182431f0109d6afa827491cb3b545b448e191de238414788e496f30ca418b8b789dab2dd41478b5a8b47168c2d286d896db15b4ab24a2194422db24e6c9cd052e0a544ea4b6d98fa3b545134a2596da0a5c5124a219ffe288414b8b689fff0a5414c89ee945b0a545164f4d9ffe155c2d493049587) (q (ReplayFast.packedGroup 6 0xac00c9371097a046c34982b3067e22dc25289948d273f0c16c893e897b2f3425e84a51131124e207807102b6067410c845506b204fc48293710df207942498385097a24eca2a9367138a512c44344bd82b615440158019067e044c1598fc302c20572249c551005600644e4833f1176253c08982b32189103e10c82f185e212f42494071833a01c42078635898e2644314d0bf1149131e25084a5115d103e2a8853f0a9a151c4c5899f05eb12bc4534071833a13741e783d105ea01c44cf899b039e50ac4b489ab0d023a4436f837d0f361e540798841275a187c350407185ea115410c83d1098e01c4249815d081e12447c682db05b23fec2418f72881f3e4416d82d92016120c7bb415d87a205742488f91070e3faa0aecfe7070e3e32038c455079e0f44314816100e205742078387092f4a3c2489284881f0f3c1e8911d0922449a0aec3cf07a20574248912721260b6c24192bc82bb0f3c88e908f05b6120c958407182c211542a8802b079e0f44038849102ba120c7e19021210215b4852837f059a0acc15a89050f5e41a20aec3d10912056c4d3407188aa0f443e7848300e24acc88f928705b60e1a038c15d039e145424a84970c6a1b7c1c283fb00e20f448898edb253e00cc349882d26a61d2429a87bb081e0fa231ac3d107f6444c94f82db006615ac31a882c8f9f05842a8802b079e0f447e19085204a0e1c1bf82cd05660ad4482906d0f5f50ac19f89b28c530bc425ec3fb07a212f2263c3cf07a226b4a15896b13820df4178849307f612f6931849124bd124e1e88fdb09223f720b4c09102d10d661c1892c85eb12f41ac42f1879e0f44936849124dd0b8e1f0839f1d72174c05787cf228a1fac24984c2833b08641e893192916126c8c386bd035a0bd4171918707a2126c0de83cf29161b3420f8985036a1b1426d89b3116e191408f83b105e21e1c3d1878f0faa1e843ff84dd082e26f44e48eb90cfe0f8449d84c7027e0674215842907521b845c683b4882f0754a7989c885c708641e893192916126c0d681bd079e1b3420f81b50d8a136c2a8802b082e1ebc25984ad1156228c45282e3111a064424182b30c522262171c4dd02b60b8a3d7c219082e522c1e89319093606b40de83cf0d9a107c0da86c509b6137445789ad130212c44c882e30aa200ac1e7819109060acc4a5862987c248648fa82db21c5105ea45864507a24c648c386bd093606b417a811f07620bc43c5839d037a0f3c366841f036a1b1426d802b0032105c314850b02320642314c501119a231c46d85130cfe1b6c40384290b9e234a20bd48b0d7a0f4424d81ad0c8a4c648c382f5023e0ec417887870f461e3c3ea87a1037a1b340da86c509ba0f3c20f83d109b616dc20b86292a9e1e269b789048c53262475c89b48b6f04fcaa7892c882f24f4498893708270f849a443b187a2522c35e91872632226c4b084b10966254c4ac842908564cfc4ae886911862594a10944b027e24ba17ac311082d0b8e17185510a7e15342a384b324b50b8e1e8849b037a0f3ca4586cd083e06d436284db023e19148c39319091e22ac44d88b71146223445781cf02821b941f0852316c61fec3fb86b30f161f346fe82f51d72104c1919538843313741e783d106e23aac10c93192916126c8c386c5036a251c26d85510a7e0f4431e848912a62654452898f133218a49dc867f0db61a84414878884333aac10c88a51d5608641d890bf132210ac43a81d10aa214fc320899910c60f3c17188c9240610a4210898f13261bf44bf85bd1f2e0f8498b82df21310b8e4cc84dd079e0f440ad80f90f36142ca158966843300ac00c8f27043105ae0e6814102d508662db83110762154429f83cf07a24eb430f863d10960b8c10c87af0686255c7c290e11a9e266a7c2c3cf07a222ac6a7d42b0725255e27f8d4e8f5f0dc44828f85133626d44ab94930f0e1e8c3d7954f135a1404466502f8cfe1b8435042198aa214fc2a685472b4612f41d885b7275a187c2a8853f0c7a212c171831106e200842a38219027e241411883431a9e438446588e912aa24d407c902ea1c33f0c25480f9119e10ac9cd50c591b626ac07c8fc29a9f0e249a1892c843312f426e8d4f20ae0864254850113810b8e188837109ba0cfc48282e31f0b0f3c1e8942b09fe0e3a6a7c4dd097a554433f82192b861404457484ba75a154429f863d0c3e0c441b884dd00560f3c1e882b3056a0cfca15890505c7415c10c85011f0a12a44d68d4f1381086610c88db117626d407c814105c64314a5d4219909619fc46688ab01f20864aa7484b8dc2570c350888d10961eb4aa750578aa214fc2a68547114e266c4d58d4f8cfe570a2dbc3b10aa214fc2a685470b6e229c8728d4f20ae440c870910f07f63f2c1698f72a21f0f3c84782d3247d438691882d32101415e29f854d07a2124482b90e1079e0f441698f77210a0fec84950e5879e0f44872910f09224af480583fb253d443e1e792b11ff60fec94650e5879e439488182d5247e3f2c1fd9230a2070f3c887911d07f63e32872c53f0a9a0f44248905705aa43868898f91080e17248985057879e0f449238fcf07f648d27ddc3d1243612449084f858aa214fc2a685472b4524fe1e890e5092243822dbc3b10aa214fc2a68547128e4eb430f863d1f0a12a42db94f924b5) (ReplayFast.packedGroup 6 0x53e430f88af135a252c4e0867f1872570a013c0271221003e05680a1001e009e2548892801f003c2a8853f0a9a151c92d400f8852003c01380190136140417a409b815a02840078027003210ac04d815b0316480c0ae8421114a1bf41e881eb03de04044da85bd136104061e783d108660f840808471212502b600785510a7e0f448c380ad02b6062c10c8501085218ec42a813f05c508668c385510a7e15342a3925b0e5650d2056cfd3001d02860078027003202841ac800f030e063c10c8905133e02b418f86f3077e0d0c068939a86b3003c0c787890433003c1ac818b0762262c0568219133d0ec626e84ff275a250c30f905686b326ac465854d0a8e14fc2a888a703a6003c04684dd0dc205c44a1431f8aa214fc0c5849285eb10ac04d42f198d211bc22c9252823712bc18f40ad8a42154429f854d0a8e18d417a898a801f003c29f801925f102ae1a18250801f003c97083d1015a02ac080840105e23faa056c3d1015a046c1fd900909223fe2178c4911fcd07be4c485bd130504061e783d1092d02ae20383f9015502b61e8929d09224a2a055c3cf07a23fd42488ffc804342fc4c8400f9222522c36683cf07a2126c0de841f036a1b1426d83b1073a047c8c39319004213741e280ab015a4dac08082f1082e07240f789bd136626143a283e10fee28c43f4800e83df07240ad83cf07a2136c15083c5096626b44c089b902820f842e78a31001e549c3f9836b0e7a0dc4a5d894a82030f4424d81b5079e522c36284db06b102b60558911230e154429f83d1015a1bf4080888d116622ec28085bd114a18ec9654101a9161af41e8849b0d9a0f3c0de841f036a1b1426d83b1073a19148c3810105c610ac09f933f119a231c46988db10be144c1f086dd0b9e19fc05488090faa503a09fc6fd29161b341e783d1093606f420f81b50d8a136c8c385510a7e263c4bf8993133218ec1f095b90b7a197496341018dfa154429f83d108aa12c431d89c912122712056c91102b6008415080ab020207bca4583d1093606d41e786c509b6047c1d891872632137420780ad136a26c4215887d2896508409f8936881f522c36683cf07a2126c0de841f1306262421588712896508409f8930815b07241ce842b015907be1e8849b036a0f3ca4586c509b611542854101a9161b341e783d1093606f420f81b50d8a136c1d8839d0c8a461c26e88b71156228c45986e30b9e051c44e836b06e2502445d40ab885202aa056c3cf07c228c40a08513078a003c3f787f30fa61eb439f94590152219444381010b6d02ae0108911081e056ca4586cd079e0f4424d81bd083e06d436284db07620e7408f918709ba0f142828455082e072405589bd136626141f08a31001e1fbc3f487d30fee5164291893b0dda04fa055c11f079e12cc4d6898107c228c40a0851303920e741e2800f0fda1fbc3f9878b0fa61cfca6b94590152083c49c93bd1101003e0a081ef1072130c35980dd2a5245143f080ab015a003a20bc1ef078a0f3c45788b71156228c46f86e5039e05041f0874514621fdc3f48709098602ac05680dd0c0a54a2207c3d1093606d41e7948b0d8a136c21482f106b31154281431f895a22da178d48b0d9a0f3c1e8849b037a107c0da86c509b60ec41ce811f0c8a461c26e82f1115e22dc45588a311be1b941f088bb0cfe52a43c788090ba6225409f831f2bf90bc61e8849b036a522c36283b1230e0a842a8853f05e212cc46789910c7a252c24482a3031a0dac4b542f1a9161b341e783d1093606f420f81b50d8a136c8c39319137a26cc4c281d5082e0f844e487f710061f343d694591276344c09f42e3932a140446b4219885226ac1e889a30dfa1e520cec3832976519ca6640718de60f02010c5510a7e15342a38219033a01c417188cb05e214044cf802106b226a2010c2f10a02267c4d585510a7e15342a383d11286103c2448183114e3b3c2a8802b0042151c1e7813f120a24d43c886f3077e25541598231068623a4108915922b60fec7ce440f928613fc26e861f20ae241437993c485e3154429f898b0c8226ac2a8853f0a9a151c1e888a7095e267c21489a30dfa2422171c19d00e20b8c263821900e2067417182f1081e12f435084a9114a08640ce807105c60bc420784bd0d4212a445b821900e2067417182f1081e22642a8802b0d260acc3c88905070222ea349c93f0d260b6c2418fba8d4326f44e0894b070204fc48289390f222e5c0ef94ed28aa2564457888111da26e40e8878c881f4b9c46742e385c6057445d82e302ba223490183d10852108437e840f0d42263c4d887958b7a248496546a187a20f844bf8983086616f480483fb2539103e1e783d1023616f49df8ffd080e4a3a08dc3cf07a2046a0aec3cf07a212944649203131e10a4210899913261bf40ae897e85c70f3c1e8850109f6233446d84290842234c37e88c702bb16f41f0811ba5761244957407180e2103c08d40718d4201c408d84ab09460b8c0ae80910856216a171c37f070a04fc2158421114a137427d893d111626244da81cb02820b8a350c071023612f625384ab115d124e31e93ac823701c40ce85510a7e15342a3811b133e0d6625988a6823726ac08d842b10f1046e21489a32896508409f893480e3067448880710432103c249811b06b2241208dc15b0aa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c40f982df0b191c1e1158dd9047e36d237ec6511de50f1623583c48827139420946e78dc22da2356c03d265d1a9601f90b28d430ea459641a983522382349c371202919161c18b9a8c171474305463b807631b231ac2892be1141e01d85068c531bcc82941db8bb639720d2c1db034916de0eb90a2882f2bac13e43bf801e09b413e93c0875f07645d5417183a605c21bcc6df27b10dce1b9837886a70c74373430784fa0c1c146829112e50c1e8f6827c84e3482c0068fbe846f075c38b871b0ed61ea442686ad051a0ed20aec6e902b906a613e8287051625ca029c3730626384a015c02b03ee07d4183892b00a609c41c18367029a22f2029c053060e24ac1df81a90aa6150447b863d075e08da0d4c311068223ec47b889102420e04a6681d303520d4c3d382c7167d0efe52c805286a709f40f881f303ea0d4c865423784fa07cc0fa8236875f06a413e81f703e207cc0fa92dd05920d4e861826f21690c1e0158902846f470c8b4826f231906a613e81f703e607d48c2919d04de455a029c02b120609f446e828700a600ac2a981f10a82153c0f98549125623fc13886e1228e39148658237075e1eac3d181a903a6568a139c97912e2075444f42718b6e240a0d4c27d073e07dc0f981f5228e45fc8ce821104e609c41a988fb2a1206a432288a080a7014c478830712c607dc0fa8367029a236413e8211005625ec14381f3228e0dfc4a6405383ee07d41b3814d0056014c1df88c5070222fa1dfc02b00a60e0c481405384fa0efc029821111b90efe18388fa80a707cc0f890b503ee455c0fa914106ce05341b4867902b20d3c015827d1c82240c46e8913117a0c6c27481cd1736105c7af8033059215acafb8d44805709f40fb802903e607d400b8053077e237449582110c5200ac45e869311ee0e1407c8113206118a613e83bf00a6237410881f703e623fc31488f70546455a1dfc8fb03ee07cc25c8891121e0e6c2558924873707dc0f986a4860f07dc0f981f506d20d9c36293d080a7014c0f181f703ea0c1ca7783c10d760da409ec8fb027a24aa184c4b3136d04f647b89250f3223fa029c0530d520c1c47d405380a604f4029855303ee07c42a08fe50d3618f209ed37112920ef4379863480a723dc35483430a82154c31e81f7005207c40fa801700a64054350811280a71aa418483430a82154c31e813d04fa014c14881f703ea0e6c01583bf0c4e470a1dfc1f7293225ba1cdc1f7005207c400b81130736189c75288d5116a03e480e405383ee00a40fa80170c762214029862710d60e6c0158112827b23dc1df888304fa029c0fb81f5077e22c44e181d10f3225b40ac802b06ce26bc468813d0a2613a41c28740877f07dc01481f1002e515c08990150736189c49243098dfa1aa2183c1f703e60cf418483070d7a06b41df46fd91721ae44e3936f096626fa35cc3430d351aa600f801700d51a9e007855303ee15042a781f30a9212e4a8b46a5867e336a350c02b0c511a4e2a985410a9e1524ad1463b83ee07d4433837b070a21ac015885c84fb23cc0f981f524c209f2314c8f712560dec47f44c7a0520af48754495892a21da13ec8f3098e09f4314842e8c6b0b9444b462983e607d499546058152500a2f2d563136d16de1bb88fe8aa3154c2a0890c8a9b0dc42a7802507e2154c014854108a21904076818d10aa26344be89970b9e4db22a3d38709fa1aec9f6453f86665762263c0bb0bca1ae213ec8f32a6e07cc99d81f52656541413e85530a82267426380a50b9a247c45e886100c64e2c495412580a20492263c6c7270e1c1cafc89071226018c1f082f4898749f488382c923f10e6e0fb81f11d0644320acc159073512f60a386730ca60d12251c6a70d521a9224bc07f2845124e2be85610472165221ac56d0abe4352219c64f0b0d105e370943b075d103e5f483d1a5ba470a1e7c2c926a50f16237845b25310ec6235846908ae4a7a1cdc1f703ea1a341b74399839e2eea1acc84313d90c7e18f838106fe2cda18fcc8b07062c8217acfb1238a101c8ea42e3947a3acc51689f2843326ec1d641ef939a29b20aec1d91fd9051e377866c827f1e4c3a541358ca60c32091c38914ad046e9728fd0822b47743ee91d082034a847f783ff252503ee98b9005252e10047f9409b87361b8c04d40ad9a0e49d493483f724f5028619b81d32145026e2e7814680e3157c775857b275d00ae1c48c6a804f0cb419c8bcc80431f543d083e12b6e502a00cd2910ff1003e00780210032009c31491872661009e0108019230e046a010c00f07a2006424d81ad29161af429488af230e26f42588021090a154429f863c8033003c2a8853f0a9a151c0138071114e267c00c94f7266226a4258898a8033003c015801907a251940138071119615342a3853f0aa2229c007802b00320f444c5811501f642748438457210901c6007802b003201c404d94a70c6a045456986f1085610a421089050a5226ec1cc81ab035e527405084a5024623244c9898f10ea25fc88c8933028242f2050c8ab114a0404451409b80e2003c1e8809b116e128ca4688a48137003c1e8948d013501c600780712662026c45284a3116d026e252843480e3003c8b594f70c6a22bc4d6809b129624144e086f303be01c41c4896b0f02256418b81348137003c8b583d1090a) (ReplayFast.packedGroup 6 0x9bc62984ef18a9013e1e5804b0006150c2cd855d0c021d1c3a1880d0fbe164c0278233048608f44d2822d216d1526360853b0a9e152c22545478a36147c9ab85471de2102469c4547880610146ad44ed89de214a271cd110e0d12e60099360887b00f4a3a41718dc213e40488170882f13bc97e439f973a2b0c5c784af14dd0c2630185630d2e167c319882b0ebe1ddc21e43078caa04ac24d4017802e23da055c4092395005e0558423002d09ce16f905081ff1b742de93fc802f21840f981f701fe0e7c00b895f097209cc354833d27aa1a9a139c0ff002e22d44e1830704fa029c4bb8329003f1baca014017860e03fc13981f703e6005c00f830909720d22184c0ff01561084353401f882e0cac198889e802f0e7c1838273003e005c47d88910662105c19e806a860f0e7c07f827d060e0a44144895b11de270c19e88b127aa0c221cfc27d073e13b417380ff04e657e42718091117a04f60158389027913b617380ff04e60c1c9768349082d138e0fb81f1092b3e0c7d482c91f7103fe00f8017015601ac21080fe882f07dc0f883e7a36e4324164919a873f0a4448f42738156108c13985e511b909ce2a985410c7a0e7c2a880ff80560dc42a981f10a82153c0f9854904a20d0c139838d069e03fc495925b1ca2247a1cfc5410aa618f401581f103e609441a18394873713fc1f9438b8b7a268207bc4e90fa502ae13e80ab01ee21841c581d9014e0a4437487d70f9a1c7c3fb881d018a148c20493fc87172184055838b130e4fdc07b827d0dd20e6c41293fd07fa1004631439b84fa261c0ec80a705221c7406286e90ffe148c1ff93f68717218407b81d9015609f414885d10b310bbe14885d103b2166207bc6e7123209f40558861052203dc2f48025005615042a786f9117a170c1f895f9267e151c2a64159a09e40f4164901681ef24ac055827d28962182055c83f12320e6c43080ab117a03dc07fc8ff02b2244a07bc1d90a2209f4053802b06e20e7c0a084e3120e21642e9892b11ee403c36f8f570cfe37cca2287f70f9e3b542ce88050c56188c2c683e701fe03dc2bf82ee815720fc48c839b00560d3c1c58017003e01ac0f881f301561cb21cdc92b082e20fc430891900560e2447f89070d021b7c288827d073e07dc0f881f30ba612543b688090736243c25c88fb027a18d405588dc8737154c2a0854f0a92191c3259435073623ea24ac6df03b21ffc9f84417882e20fc015837104fa1564437887f10da145c2e986ed27fe4fe43d587a309ba1f54a2c942d07be222427684e110e621ec0a7815909aa21ac22084952a1115663f8897b137e241c13e802b06e21bb47a493ff0f561f542ac93f88fe300ac1b8827d108225c437095bd0f561c743f8484180560dc448184ef27f1105e13e841710c20a344814417923e00ac0f881f303be0e2437b8417269a02ac19e813c907f10a448f4413a8c2104a373c861120e240c495827d051a00ac1b886e11e9256f43d587a50faa20a475c9459122610041ff81590dce23fa396c72d124920b660295a5150a129460947f38dd250123f7c09126951fb627793688fd71dfc0c947e1811216cc13347dda21a0b2c86e47d382824f74a1b954e8f9f05040e78ae48f5f07649eb46558932380432a82b280f701ec50b402189ca173c010479b8dba16f4a5c466f8d9a1afc337479589f614a40d681668b3313bc69a45978b3214ac2cb400f801e3d323c9c00f1fd1151600785448f23003ca4f478f801e31820abc00f02ad1e36007960a8d0b003c342444b801e112a0a9c00f02a515e600785788f13003cae84781801e57ca3bfc00f28c51dae00795ee8e8b003ca174741801e340a30ec00f0c3902ce00780b28e7f003ca3c472b801e4bca2e5c00f0b9500b6007802c8aaf003c2ab471b89ca173c2de86dd0cfe0084424869c8e2313f45694709991e2f32318cb5d1f3100a60f8802b0052005c3188709202e044c0c6818921a63e0c20290cc8e1317940f88233005607dc014801f002e1c6c388872b047246948f1806b02260b242b580bf02b606243848fb48e231c6c2f281f3046600ac0fb8029003e005c8a89143205a45542b082c900d6044c05f815b03123e6c384c06f0e2118c638485e504fa07dc39f82110e8208e431891a523c608a43bf87c32672473a3a0c1f703e243548638ae121b118c601b8239234a478c3018c9d045215ac25586308e7f07dc0f881f3215e45448a19155006e19741e7470981e617940fb81f10e1235c411c873d907e431a2f2c1f103e617941b0471b83e607d48c18239227d1a9e2a985410a9e152445645e58056154c014854103e6005c31e86410cd21a9c2f2871b205a044c2418189229e45242028f9a8e3707c40f990af03ee450c2a085530466005c00f806b08561904163894d112e2524254894103e61264a67847d128a13848a745e5801e08cc00b801f00d610ac13e85530a82153c2a4828b0e361cf4a8b842b03e207cc24c89f7299e11f40da81ad2176034421681930bc91cf60f881f30466005c00f806b04fa0a2c38d845503ee090c8ae9033058e0e1c59c471b8902126438d46a784fa084401586a7076e4d3c47d472ba02e08e482546a78466005c00f806b08561a9c1a2471b885a239a38bc037079f180c1e7470983ee07c40f9858d21820b1c8af458d83ee)) (q (ReplayFast.packedGroup 6 0x8b4226823d1cc6101c691433f8366157c001804d19c23bac9cf8da10f6106ee36086cf0cea143c22d804d0a3a06ec63c8343067e2dbc6328559009a1b4c0e1851d050630d4108844c8ab31b04367820f021a19b20ddc04d0a3a2a8c0ea851b191a0c4402786d30d92070c0dd83a90dda4bf429183710fee1f343f49459283630d4638828306d60934abd450f809a147428f8c8088bf0e0c97e43cb8366013c0cf81e908b233846cc83ca88b7013428e851b07c232320d9c1b30d821b3c33681b31dee0134a9a804a8367147428c845b1ce63704027819f036634e47018d85009a012c08680030a1d116e02686c10d9e363433a8bcc8367013c0cf845f0906361422d81b28a1f323c1e4445f8e1e146428e890b08b7012c001810d009a1b04367865b0cea0f247398dc0861b117c65d42a79b323c02114c74b0e0255c20f4c04f033e33840f48ef71b4a1164abf8f4283d33384027819f08de116c6c2957f1dbd070630182e904524c1cb0c41b3809a146428e8708809b070402641378e161122026c2a7061a0f940f481b3026e0134027819f031a00fcad781132b22115406b8e931b663a0473c86010ad6143a153c1e9026e0134027819f0ab2063401f9591054d15661f2830d836603cc0f486c10d9e19b428c851d041b122448541b3809e067c6cc820d0ab2012c08681b31ba2370423280390abe0c320d9ce7303651566086804b04721564027819f1b32170469c8edf0b8615bc7788ed326b631fc2a345c38b82013473c85591a72012c08682390ac2000c6e4865b0b2a205c3a994511c991706086804b047208346708b6c8b3715bca8045598ba604da106c137009e067cac383e4826f0134027819f041a04dc2ac82d907ca1c3c24186a501c6045c0c58d288ab30834086804b026e08e40e081e91d7e156422e8b6d1d6d04de0e0820d021a07a46e8804b1b82157c09b803908ba0c361e987b10dfe151c6e3420d838208346f4830d1d9914de22c8b6c861b0b640268e931b4a013c0cf870f0b823582106c30d009a39c40e08dbd05be35fc071804f033e1c3c1068d32861b0704026804f033e0b6c16e8db31ace038c3878d17041b062c99b41e9809e067c2188d992afe07a20e0d449036706cc0e08eb1041a3a5c16d82dd0a6d08360d9851b0a3e08341868db926ee34b42cd8ead28be3a841fd8e9a8b3706cc2038e9a861b06cc0e08eb10a36013c0cf851905be538c6bd420d8a76013c0cf820d0ae2166c0c781b30a36147c1f68762841b06cc0e08eb1009e067c6dc82df0b8635ea0e0c1b3009a39b40e086cf0a36147c308810d041e0c341598023041a14ec2b783f51d363ab41fc8ea0841b1b043678e7a809b013416282c3058204dc1064537934a36e2106cda5041a37a209bc04f033e146428d89a507ca1c3c24193091a2d013629b8137009606cc027819f05963ac46cc8ea3009a3a7c22e8552826f14dc16380f30542013c0cf9449026e36640868dd108ba154c6e34633902e16522fec9db13b2129c4ef45d3809e067c28c851b2bad14de15085370ba60f922f2c011291d174e027819f0b8706342cdc04f19e2067a29bc5590a6e26946de45599afe013c0cf84830a32146c38793091a6506ce2ac81b3089a070436793bb16b24cf20d9c3110d9e0704107830d0d8206cc33a95948ab3166c2e1804f033e174c6f482d11b7a06342bf85588ba7166c2e18559009e067c16a82cd1d9a06342bfc03f2b2115662ac857f1d25166e086859b0ba60b4c1f245d38b36359c2e183110d9e0704107830d057a36cc0d986c1009619d433292ed292a088c3908de28b87170c6f482d71acd170e16982d51b49166e18886cf0382083c186859b0d8219c418886cf0382083c18683110d8206ccaca45c18086062cac8459b8622013c0cf87c72b0e365c6d982b91b79163609c939e8aff0b546d94559857e0aec6f445538922151caa595288aa30c5c64c454f807e044a29bc5371d9a0b04749454d8006363a2a4c039020d151e24893388a6f0b2416d8e70897f2f1c5e484e1179d07a628d851d026e55e40f48d9288bf1804301845f1ba1118628e851b1d1e55e479e445fa78636ca1e5c70f1a910f2601b956a854f3a042488e7c83d33d0c16f8dd0826f04dc6d28d67059235d209bc1371d260b1c6f441638a961702038c28f1625013e0b1804f00e20ffc0f4835515ad07a60b1807107ee0ff47784163a8d2151a038c04f1db210141aa8d42809f1b4c36085fb00e2147c28d804f07da3b64038851f0a36013c1f684051a86012c2af851f0a360fb472a80030bd254446e582430076555a038d58d085a0ffc56b804b00060fdc1e585e92a2200f47268dc11bd607a42b082431c52164c2d08077101a205c38085370ebe1d4c2fe825b03fa0d3c1538f59056a39e2027c5490b4e14640278163097e3bec1e4807101e6062422f8ebd1e5a1a6461343c98a3613bc26f8c2083db004479c40718a920f942a585a7009e16a47188e5502c6012c2cd851d0a3610b47ac84531e2e118476c83c903da00e477580710f7218043a98f2d0fea566c6e544bf8a92169c0278f5d02c7137428c81b30376146c6a1870f01e6058c0c98b3d1611013e2a483ff15ae00f41fb85490b5238a40f68e4d03864f8c2a585e90a32147428d842d1eb20274229801b1dbe12fc0278ef7021a) (ReplayFast.packedGroup 6 0xfc3bf472b836a022c395415186da0544323836882cb059403a48b1874a1cac016804f01d60c3a457c2f9009d22b60a9960c915740b48a48cbb22a922462b78d19112122a61598e38914f2dfc18e8b7a910b22145c148a5973229c42548b9e912322443eb46e983861ba232bc0391ec90cd60138335064e0cbc5624335866a2f322c3c6570b0d1116095844482fb14240be8502866b0ce419a8a9e9147315c7c148a1a19a4734164919e913f0e8c027489d821203a4244489ba05244f457090ea9133063c9f94897a8de09e42fd4895a45a3f1c20392289127410416f91c2912316942e441338ca204ca446d4390461222e01c90169113159cacf400d9f5200348d3420783a2279a042c085040d221e0ef82228b5f16bc20f4445888a126a442ca6509522e02441ca95189e3162440c1890ef515a62b4856d157644f243fc07f083d1a1e1e583cd0911067e0cf868690fb1dac336487b84a201641288ef30da21b4a43cc68d2bbd15ce2b9867287cb06141f248778ade394a404c3cb26e917562ea88088f47006c3d1473981f21ce243ac10d02261794439c023017907760ee819290e31b141af830e90df135c076486d81a6032c027422f9e224e4a02dc05b045d1c7e00d871e90d743f486d82cb20351fc687d87f120e11dee3bd933690d329845b984a916dd219e0dd822e860f066c183455198f6154456048658d8a39bc431c5a50d0f1a1c2ab471f80221c7a430c1a30731217e90582c721152176026885b996a32dc2548a7e809b013425784a5197d216663b8c8b082e321a425c1d513a9210e1e5937a908301146f5483f81d24e32415d0b1213120767b88f7d07f23dd22feca450bf9033e0ba80ce84fb09b413e85e30bbe20260ab827887cb3d6404e813307c91fd62d781068fe30b1c8f747dd979a2a842598c868faf19a433581068fa7020413f47cf8b52155a3d1c02302651dde186818102ea1ba239fc73f0cca19849404747ab76540a39fd22f0cba48aa0d0c65f0aba068239ec4610b910bfe2c282fe867f083c115833f06061cb623085568e53092c99e4725845e1dfc395804e8e3f00743c4470f836e06bc0ca470b830e05ec02747078846171a374c133009d1b9e91782df20c91b6616b910c8da71bbc9c08555037608c2367c3e501391b2677986730ade1daa360c56f0b911aa6071802c82db050433f816c86af0d5c39e46a585a60b5c86c435785be0d5a342c56b006e55a2338cc7915460c7463246558b96126a092c26f0249192e3f384b48c8f0cfc15944d98d0a136231ed327280e55e231ac2d905b6413a30ac1510059184e338864d0565183637793c88c1338b41b4460191821f7480e45d3894e12cc56d415584ba0554a2193048b870d6c99345c18d7a14a2142c3bf0509168e2ae92f68b1f120c58e4559893a04ac08c454d807e043228fc1cd06521e0a28ec2df2b69135e1f883ef0b5e135a28dc04f0efe043228cc34312e9000e0019474887b000c21e450f80065462230c0030b450d8e0018362819f000c067445b8006375a226c0030c11112e00188a887cb000c5a843cd8006184a1e5c0030c190d5600195fe867f000c30a430d8006531a153c003299503a600180e883d3000c39f41c5800651da0e1c003274106ee00193908367000c79b419f80064d02086c00326210426001930a820f000c36c404f80060712026cac109422af2025c04b009a2e2c2548b88809b12bc9f7404b94ce29a42508a6a8007070c0dd81b3009e067c025804d020e3664abf81e907ca3bac3d987010005041e0268109038606ec248804f033e1b0428c851d0d9e034404f818b07ca3384086866d041901360e181bb0922013c0cf804d07ca1c3cabf8d48809b06cc0e181bb092204241e5810d0096013477587b51036041c1538de90cba0c32153c1b31dd61ee43a9804d28a24e2473481b303863bac3d987010f6a206c2af81bb09223abc2a68f2108c10436025804f033e3664086833f1ba1042602581c3037612440d9804f033e26946708eeb0f721ecc3948701021236640868e731dce3a8a084c1b3134a338401c804b009a1b04367866d054e3d0c9e18e9301b223d408442a7809a54d2083c04f033e35246cc93c31ac23abc69440038366338401c855f00060134027819f0a32146c1aa85090bd2056c2c784ab020d070e0d9804b0abe0f3415381c31a7a0cfc6e38355134a17a401c83d30f661c04773854d1d3e39cc78a42a780960f3404683cb067e0a9c6e3433f8366013411c87c4854f012c1e681b30abe00d404683cb07a61ecc3808ee71d3e013436086cf1ce619b4a9a8f14838706cc027819f03d2116415341bb8a1e116c0dd85190a3a1b04367804b03861c941e58ddd19ba0cfc336848919ea03cc32e870f1ac10cfe02581b3009e067c086848326720f9437f87b11dd5070e02581b3009e067c28c851d038636640868f1726721bfc3d884591dd6337424183e48387012c36085190a3a1b3c3368f2d0cba33d20ddc50f08b6146428e81bb15ba012c0e1844b17260cfc6aa8dca867f012c02689a505ca0cfa225c04b0366013411987c51b962694127833f02723a820e1c51d0a3206ec35386c10a36147ca3483ed0a76152c0e18069089610ba0e1c51f0a3606cc28e851903760fb42a183ef00361c94a348ac900961b4c0e18b93260a))) (q (q (ReplayFast.packedGroup 6 0x22941c0888492db432c5b691b8929f07142e348a391460a04ad988eb07f6253a4b5c46908e241224b4c47108b2411a4b3c2df0e1125564aa8295051630ca4aec5ab0b6625721fac591099211f40118e3d07e915ce2b9820892cb3304246496384f2191c0ac47f58b561fd24b0c3a100c6191a4afc4d3090d2576a00922292b707149804959944a3222352c6a5202e0b54827495785ba43624aacc7d050e30da249c4930ac235ca4a9ce3d25a5253e11c914c9127224c865494d81ca153a4a5c0e3298925260e283350972216a144c28916ea27bc1488b5a851325241448297186d2526513828b142916b62d885ad0fad251e13c86f10ce656fc1aa8344928b0cb453f432386462a6a4a1d5230fad250616f9534926f0e94329846086af19ac49b415986ae056249fc5431ea2506249ed2e51f9124d601d8934907b45b48b783ff1f410e7e675883d052a0e7a475cf83219a0fec86848678bfa0a5c43342359c322ce4203823490bb2174a2e8fb6918723ac5b084af14be578242ec3f910b90f3e1e788b3239a46e41849180879f435c1e791e48d132e941f883ef0d121f5a459c407070e3e0a453cba519ce041a42ec4011f5d0c8619088b286370c6c453485b80c61e24a27404d809a216a18dc85d0096310c199831b09422aba190c8c317a20c8453d404d88aa01340258295127724ec66f8ae89277129479f485b95aa216c14a804a8caf00d432b43cf9f4a0f3a49ac033006e3dc2470ca87182a1294605412b893e126409585909173448c222912490773e2414b883a914f229c4708c95064229fa0d4c91f0351155e00b806b1172155a478d0b9085d22ae4f8846f08d6471a140c281239121964558864916b25448d9865d236d22ae455828b052e2872455cc5b0512293a433ca4b05122a5a3acc2970eb121966d18ba08503452411c90cc816b543c02c950d016a0a0238fc4ab17110cd600a9394845f123424484fb08a5071621684b9038a08bc19a86f72c624f245a54335885a08bc21181c5261e10a425c83350dde4f245a585fa866b0d343b18845066a23c21e4c3c905b20b0482f43c9a3f60b1c83d42ffa39a475c1fd8fb8845f07142d485f70bf210b4211930f085212e400b85e92826530c6f695850e3e01ac00a802f007e08bc32d86c9116a0bfc219811d10ca06f43eb89f70c8e219c1e4835714b50f269aa95b3115616148a490cd0792410a455c5330afa22aa117c429282624d498d943f045e0d8249cd293225624e41c345858abe161249cd12b242a0b1c84b48978ac2090caa145859e120f4a2a2c5450b0a44541ff8f8a8b0b0fdc1fd8f928a8b3e3c8888405225107162c286ef038a504c44b41c58b0a1bbc2168423085212e400b81c527921514a7f85fb0e2a50645d285d52b1e20b4486849903363e5c17a800d2b66296c1638b4318ae08e42009152921b380441641c5838a161437786750ca64e040d983610dfa10a467141c58b0a10b42148423097236c42fb88b505fe0d141d084330dde005c0e2945528ae06ac0d689f719c620b438b89371436243423c49378cd211840ab490d8cda1b141b6850f0d263bf401f8c4502251c5e5e48bc50b4b12a453a41c58b0a10b42148423097236c42fb88b505fe0d141d086ef0cb622441db96170b4a071438b88679436338a38bd3550e2e56cc52d8357007224dc7cd83c91f0507164868175038916963238b4d002a000a17fc6ef2a1e016443382ff0b4a1b0433648b58dde0e947828653116a12f249bc3fb23ae2d7c8d04585a67a1614214893506c250fa49ac92d069524ce87a8f8707f643c2498d1af1f560fec8d6458580b2543c214892d27260a042c281bd125f127c891492d9c0210a4891492b95f22f3c1be8bbc924b46c47d58921880a46b20e0c2d703810c261628308801f247c00747938312326a2ebc91f0f2515e601585788bab175c2ea479b89ca1e6a11bc28d046d1e46a828790919718644654155816e055248fd537002d2466033806100d2005c01641bb841e06ea1b1c3a106c5244e2d38d0492231b6c724490fa07e46b4864851d236d0f262be83c8921b153c07081c492130b6416d9072920f46ac86491ad072e40fa482c03d1e7201aa481c335266923fe89195ad224923ee244848d09fe114a47bd1cd219a0b7c8214717a39a467c866871720851ce60e4873891eb0b6c16290e691e709047cb422d87da0fbc2a1801b045923c67008b9291df143428484cd09111d16ac1874491db2afc55b8ac1152209ec55c45518aa223b45528313156123b618e832918cd23a61fc924891cf03ac02748a7914e299a470c33306362ab246fc3810dc250f246dd46702dd199e36d86270ccd0c7e42c831f18ed0dce1b98ca891b3172c24e40198dbe006429148d7993e509a46aca85184a0cdc5f9429f84de0a7a469c0d5019a013a2a2c6ef0a890e0e5e78383177d0bae5f482ea86af03cc1ab48d1a9462f7245fc8bf14f5233e45b8e7517f1230653d8a85117e2302466c79914f1232e1af82b0812f021c1f74095812a025c01648c989d63022463c395235523162598a7291870ccc18d8a769183230497e438387062be2460c4ef151522fe545837714f122ee1bb8be29173016421948b787020dfc58748b588c21b02459cb4914ba0c745a241bb845606ea275c4eb2581066601581970332) (ReplayFast.packedGroup 6 0x51bc0588639170a37dc03588a307e902c622a88770d49021e0068029097210ac0e28e010296171c193406b927e4b4a012c8b50ce62f3499e82fe801b00a40118013038a01ac08c8025069a1c940064025805212e405880d5003601ac0678e0108563e04891400d805212e405880d5003601ac06780230026548c012854f0efe013c17c8425038a0d3499e802300260464adf865b08aa006c012877f0b8e0bd400680ab261e06341b7840f079d01ae01484b9085603540588023038a01ac1d0813d02960d2c2e3866906361ba404382f486370bd409580aa841b04d417a414b9f024c6a09ec06b074200a425c842b01aa02c4011813d06961bcc336864d0ca2202c3748851010e052c2298489063d04f6014806b074212e42158e011f024cf418d813d04190c6e17c8418827b03544289579083101ae01484b9084a10ac06a81c500d651bc09e831b0a1a11e62e380aa863f141477e431b869a19ac1a286531c020e9401280230036004c487885102a60be418780ab068a380417a930f099e0dbc1c78478861f1184969413d869a01ac33583450ca600a470084b9085620b401484b901aa004c00d83a5016200943bf804f0fd610940e284ff026a1cac2cd82f4826b1fd41f6406ba67a00a41a2801b26aa38041d283110972109421580d501620094011801300d604d409e848d063e02ac77e81590b4e22b4457413d868a0e944778cef009e0be40ac86a6826b0d149aa83a506221dfc2bc87eb009e0dc417c815910d2216445188fb09fe152c1f6406b874a0bf44698087029623bc77e4029826a00fc03580d5019a071402f842b061e033c014831b07422e14084854d027a00b218dc9030ce61c9408c80df13ee0c6a392c4830c7202ac6fb8efc805301ac06680d5026a017c18780cf007e38fc0848119005a115401488dc819f00fc1a5834507421bcc1e081090a9a033c08c8651299e58bc70795dc861f01ac215805f026a00fc06a80cd074a38040848119005a1154014888e826b0c3c4a7813500d61c945c2897a8e4b0c3c392894f026a01ac1a283a111610c3e035830f08562432458c4250d120bd2392c94f061e04d403580d5019a019402f842b084a09e4adf86730e4a0d141d086f3020e19444164725a6aa0e943298e0105ea02ac02583f119de00a42a187251161227e05a92608d4f228c43446218912123468284c915d90fd6475893114b60b4c310430f826a01ac06a80cd00ca017c2158425061e51bc4a782f501564c3c5d283f119ce0fd4a008543128658bca0c836119c50c3e22a84890ce6548c074802d03e207dc014815911c504d609a863f00d610ac09a935512163804183861a82c7565c4854135826a0714035842502c50a9e07580e7113e0ac20b1c87705ea332c1f84135826a0d2c03580d5019a019402f8489116a066c5e681590aae07c4481802d074203a209ac3a500d60354066848901d2019402f842b005a3804353406b802e0cd409a83a102c600fc9d8958f0a9e01ac0ef805700aa07a4153817502ee4e141e086bd0de60d2c187841107b34c9c2424163826a0e8419a894f07b2058c31f82f501561644b17882d08421a249ea43eb8fca4e4a0b1c3d928de0cd40b18b2f129e04d41d08017038a115435286f30c720bd445993d50ed219d49a6842f0ed6077c1f5890f8a122952459c6390c6e19a434487f50e82055c3eb84332a1a225685c879719ce257a3adc7f507e51a961a586a4862b0c5455a4709804e0c5c5be46a5801a4eac35282bd0576405a352cbcd0cca472445991e08c370d2c45a8bcd171e25142abd03f236e0b2c8cd43d982c604d419a83d9267a4d545e183a10aae1bcc4b143d9929e058c09a83a1066a1234244933d0aae1bcc13c95dd05ea1a1c1ec45afa6c657a22b9c2d912f1155e1a588b5179a0bfe352890e82c70bfc09a8f050c7e058c70081351e0a448c2108ad309f60fbc17a441982b21c2217fd35502c6380409a8f0507420bfc485842127aa1be456982f5114e4cf417d815917850bfe0b18e01026a0e8419a81c5091a0bfc37c822f09f61a1c3ce82f485ff10bc4bb82f482c704d478281c510ee504c70081351e0a0cd40e28163121610846d88a5b05fe23ac4a095b282c7244c0b18a5b05fe259c475416382c608ba09ad33d026902ae20c8faf0156471a20cc419080610147db4419a3ba101c7d94135838a253c4b884192b1e0cd42a794f9085e00fc03580572762155c9c095bb0ce60d8409a8973086618e431b87c7275222a4304832116862fa444a4557807e01ac02a8057066a153cac793b1002e0d14a9186532ba615cc31c86370e82155c2d787d68ae727dc2ba82790cda10cc20f92df090a186c22983eb0eb510664a78971083215cc4a78971083256ec9c089250de20d544bd4925929e1064492890d12f70c849d54925929e25c420c867327020cd422a863712e625ec15989071afa4c8cb10839509fe0c84492490791520c84483497b8832253c7008327a7561c5c671832d064e29ea23cc3450e2e338c46784792082432c17b8979858e467220cc94f12e20d143298e01074a0cd40e289730832121e1a283a508421a244a34419885e10644bc866b0fae1fd467383f309a6121c4164979905a25de68284890a960fac2294973929e0bd242ec4fd29ed0bd642e82f492e30d3448193aa92df)) (q (ReplayFast.packedGroup 6 0x329a0e2cbed10a630220d9d2a50592481a0d4c5d10b9e2c5a0a9c68f0fad04f617c835d009d04d609a82db0582483209ad11b058a437a084c8bf095e309c45d8bf281cf1a4c30040d5a03a11c487f40cf957a129c56240cd82a6136a017c02b03125822006c00d01a200ba05ac2d90ef902c60c28179009d01ae5e682cb179a2d9c1928a6080cb255c80b404d80724f32025c0e711cd00be482800c804b3a241ec400d805e0e84012803f009a003402580cd01aa017e0848118809b00bc0128f05001a033406a805f019e2e12025c025007e003402f842b00964cf498d80b48097009400680d5019a017c14480ce801b009401f8949001900be017842b016100be012803f001a0714017804b0232037c4fb804c809700bc05881c5001a009402f842500ca19cc9c084812c5e01ac025922280d7009424184810162035406681c5001a06a401f950f00d604242a6851b005a36a43d1813d045a03b2032c0b100be00bc06a80cd038a00340d48025007e0c44a9183450a36380417e804b05ca2d84032896f110a105c452406580ca0a1c14a93b318b90196aed828b1881012e13e8760805f00340e2839f267a0d34058931b00be009401f80b4804b0094215802f0096009409a81c5001a01941d08b850de619a4031882d0fae0f2cb17830f295e134c26580ec82c72f242578a74826b04d40258065005e00941a295bb28de00340e2804d2c5e183c320853927260d843b088c2809704d4032802f004a0354066800d038a19ccadf8279068a0e84379866d036619343288761107e2154025814b051629fc62684a9189504d6032802f004a00340e28f811c020132032d125005f0094215822f28de01940e2800d02c6009409a8b8503521154add82352a1a2d84172823b086653940ab802f095209842d485a712662db49189189243a4582130c95d0ec508d609a81632b760094212822f00ca07145c2889f0ec24c3c03583210ec508be0b181350ce501960e2800d02c6009409a80d5019a11345c281a900ca017c33995bb005a08bc3c89222845f2e140d4813d2445089e7cb82d3033104f6113826102ad04d699e8025084a08bc0b18f81001a071409e950d026a171c11a8ce2826b1bcc1d086512c5e5774a6785c708fa04d4076413d804a109411780d502c61bcc1e08f810752196c22a800d038a09b444f827d261e1d849c981b30b8e15dc4658f1b017e0bdc14d813d0eea18ca17bc13d04863e5a172c95511c90b8e2d68156845f4cf4012805f038a00341a2816308aa109470080630b8e488ca00822f0ec24c3c6978f97027a090c671411ba5ca046c49e83f71f990b2e19c832283df2f241728a7482c74cf416580250856017c0328163016b0714006943f22460d8422281f32a1a4e4c05a802d0a720974991950103dd0b2e012828988564c6a0f7c8f30ec5058e012842b296d0096012800d038a058c9c095bb01623c14379934d036606bc141944e82c7009405893d5001a0714a1f883b295502c64ad800c805f0cb45bc4025a67a02c40b181c5001a12e4012802f03de4dbc19a86f11e0a25844a782890cd20faca27806306c609fa144c65b0cda19349c6885512b209d46c48d710af600a431880350b0a17c465241ef83de28844a382e3090e03f44a98199903a20ac20084072105058e01780b11059052e49d8ad48163009425c800d038a380432889f7068a06b40de86f30782513c0318363260900be0128335097200340e284552a4602c430f946f0cd219ac98083a91e0a2cbc0cc842115a613ec344830f10b6513c0a5813d1f2e00bc1368243112e2db40b14199816200940e2800d09720662117c2270865066631b8639002e10bc3a08943112a513a058d523004a0cd413c848d091202c437884fb2bba1a1c22940b18912009424682792a46115419a84b9001a07140cc8f050de6191caee868708a6188421780b1099a107c14481af000601046b882750052021e31883fb010d066619a84b9001a07141ac83451c0202c631088f0804b009431f8455004a51bc30f800d069638041a683a907420cd425c81c510ee02c42108ad326de1be427d83ef03320bec17c82f7082221c4031810683333e5c0a5813d048600a4af181638be2217a09ec939027a0fe41fd901082973e5c49a8289070e09b409e889704862ddc5b8871b16d504f649c92a708023fba058c1c50696003470085fd0eb22e4a012c025001a0cd425c81c5267a0d2c700834d0742058c2108ad30df202c442a938d00c60f32058c34d07420d2c4ac8a7f05ce02c417d82f7114e286c38f8b8e816309d46b880290c620fec04384071b62226a043d023225e0b2c871402984862db2012c00d066a12e40e2834b1c021884246834d07420094292822f00c61a1a012c34b1c0210bc85c886510ce2e4a006c0290046004c0128119038a04f439280290036008c012854f097203540098119027a120c0cc8371001a07140588903010d04f60148023004a153c00684b9038a22d43398bcd0162240c9d5808728264b62058d625031a11e2043cfab235624840c691b0804b003401484b9085607140128087016218fc5c2895312f502c69aa86730c360c1c339890a804b003401484b9084a008c0e28455010e0094a378b2f01622e149c08637027a0bd49878906827b00a425c800d004a07140438023165e) (q (ReplayFast.packedGroup 6 0x2a2a094c4292af22d4c09488ff08a50da609a8147091210a42209122841b083424686f706c7027ca7a93c4841b04d437b83a108460d8c38a94ff04190d8e37b89650e2a0bd2108ca29042228721abc1a509d62b020a3d4ff028d0c8e20e832109660c8c5d94211842227e2191c28d11a10c865f8828d17610c1e85484071ef50a7681a84071ecd06ce20183f921290566a8a8368826b021c2e340b9886a43342b091c8810f02e4006824d002e17e42fb8587036645dc0438017017217e42fb800d049a161c0d98429049e019c1d088091ec604d4190823502b2133ca8a8654846b38041834135801a093c1d088090172380422284c303de18cc0ac81350a9e38cc0c68495080a468a043c017017217e42fb800d049a161c0d98e01010e0d220d9d61713ee19442b7860b037e1cb2043c00d08520d0c892800d085202e4700834303de17dc2fc83a1049a202421185e9049e019c119844509860c8c09a83b708aa0ea41d0808710ea38cc0c692ef090a0204220945f0a8a2db411a8101107a06cc1ff829d04de4642043c455091a122413a8d7129ea1104014945f010d04d69e2854f01cd043604f81870d9d02e62e38315105a108c2fb85f90bd200343e7834306820c54127806700c20934119801708aa02e41ab889107460f1c0868be91b76390c0148ec4821b0e9ca9287c51b5d02e622a865b002e547cadf84c301720e5471c83630b52043438b81591b1235c413a857b0052161401a8630821b1ddc3c095aa8173115400b80b90e2e039c09a810d0efe0ac41b587a317d20fd47de844d080a11fc21947cf862a448a3bec2c120791de60318e5d25c5191e3238a108987252c0f34135826a130a3bac06325c60e9c0834647a95a30a22b9cf23184913ae0ec884a84f73d6435440f1a08215cc8654099802e00b4078809883cf079c323423b940227ec5028a0b04f6283205cc283017208ea26bc4eb09ea309a1fac09f00860fd21c7c4d709a90d5e788835680b74f8c02d827e847708ec3e940af814e02bc5024325864a0e3a3b5c861109d1aa60218118837706ec1184427848a091c86541a38732068c21340df8232545406f45538ed619d2226c44d16da437485a91010aa6441223cc47920e903c63bf80f0800f08f400345a3847e168a343d53f0d0d07de0fb86a883eb07d43e7416d89d205b219fc1f7067d1636238858c8ec32fe49788c2a8c870a2cac88fe485670a2c3218fe4836b2ee450982911855022e0da81bd01150ac6088810f005903ae15980eb05611d6657b829116151d06aa98bca81bf037c24e457983c215e2395c06304fe4b8a38fca0d18460a645f9406b83aa01aa36ccee10fc10b1616290c68b7308742dc432186421f722d1c65f0b451a9e3538bcc85170a2c38f872b0db24072395c2d1059e40aa145c28b0e4b242487e82dd20351ba66ce86e885130a24877471f85a60b3416a907e8e131af459846e99fca085439f8bcc8dcf46ac8db82c523351a9e207833715191a969b9838e81ef10c407b46a18ef23ed21a3c3a5068d1a4e83a82df24d5041602881048d1f47245b690d483cf0e8c157410d83ce153c439810c8d13422416392088d0f005c799878c8c9701a40064637849a0032082c26f020918ce47b8643114108d65b682348c2b220c628861515311886899848c8c370f1c5b683908c33189c38d4617913a23ea30ac4a709662a4a300c48d090a03949c145ada7c235f485c459b858615cc863454da506037c070886c8a5b011ca38451b9f062db47d743bf836e06bc0c84373877e4c1204dc6490135085610a8b1b0d420dca116c853045a12cc476445b8096116a1cfcad1073d141690c83fb1f89134e16c82db2119133e0098df88117022c2e544cd9a9645c2261d0ff23e60b2493544ada966190c30c94c887630074697436987620da21e2d31d1b51094e98f8a3304a50da61e292a508b24b22129c36906ce185c1294487a54240341fd92be886710cc26144799ede0fec83c444da2ce497c8f9855324c5039e244819b01cd10ce47a913705824882153c2a7056510661fd840725850dde6018beb06ee2f7a207cc33188e0cc454843f582fe1b3a18cc319062e0cc45ed43eb941a024458443e5857214b21e7c8451c7d0e7e20d804e86c7027400d83e486c3294c18e8afa86bb5884281435980f221fa18cca7715120c6453a434589de006219dc1af0f02064a196c32d06761014203925486773f542018fd086732bfc0488a02866b3f7c7ec926908124992197c335065e100c4744335a47649541fb924c856b072c4ed406b83b2073c4e54027856a009c035432fa46e0ff4919432da47648dc2048fc8856b0ad40354327970e0a345b2432590f21422191c5db0f210c865e684ad09622a92100d4d316a904fe19d813f04010c7e1fb91d48637012c15943158852171a144cb6d245109f696c827d0512470a172c2e514190c3e2be955485f71ed432e864a85ef074ca8e42e594220b2e25989ce856b0ad4537831914c50ad6198870885370afc86340eb81d60db2145c6e721dd0a2616a90ca850f012c15a427da5b246aa130d4fd03365882013c027065e0c5211dc36906d6097430a4183858e47ca0a9c66b0796054a0bbc4071ef1000e01f818302ee000a11acfbf05923fca117c2c9241506ce0d99114845b32cc6238cc52946) (ReplayFast.packedGroup 6 0x17e42b780eb27aa4cfc1ca83690e7d03ae2b78571010e031c24484550ce603ac0cd81ef064a35c413a866516da27d2075ce010ade021c3399122818f021c2b780c1885202863399124810f10b404340838a7a14e41d88d0a80d310b404140538f02449200fc3550265006652980c1161a00640298b09003e2c2c03489e3095212bc7828b0516062bfca3f829906d22cf49fc40198032031c57f406980d20282063c36115fe2c3c0298b0906d2105a050c01f1616014c5848b0f0dbe075457a801915fe02843d587ff0fd9006600f8b0b00a62c24587801901822c34587805303c62c2200fc0c1161a007ca8180c1161a031c5828651085a04d477940c780a612a458440c180a65242050c29506660ed2029c11f01822c1414b8053085210845858b01018e0282029caff052610ac4f181d300a62bdc57c8b0f2a161ea441080ff0a8902864f58af480a7030458284ab01822c14586826700a62be41c5834115f6028421484eb15fe2c2c17b87a70f1629f457e949305421e944148b0f06d20e54b10879b160d014e58686f1014203045828a430ce63f049c0864d0c9e2bec57f81d3074e22f457c8509072a055c5878053024e097c57e405395f22bec00f80eb02a2014c57e438b81422bfc188833706c23f04586426788562bd40508aff0666151413389e315fe1bac302838a852f12ac58640a1852e02845864297852e0e2e2108b00852f0794a768af508522c2c08f80c783a20a5c05480c70e3a209458786dd0b7a57a2060c0a1161a10a4585842b0842278c58080a9161e1b741c581e529da2bd406085bd0b5e24021c5c4291616028458684cb161e1b7421589e308422c0405481d115fe13ac29f8af50e6a0d841c544cb88522c2c0508b0d0856278c2108b010ca22bdc3ac84cb15fe1bac52183110c09132e00f8421160210ac4f186510de20e845698107161e03fc41280210932132c58340a1814215162148b0a8143151457f8421160215742e780a1023d0e2e2e7838a8abb10a458584eb0a8b10845808af909622c0caf38b0f0c322c1a275cb0b15fe0a6408fc42b13c5007e529801f023e12c458140a181520744050411f823e2c3a050c3370142136e4d087ab0e3a1f54ae280c4823f294c26d8421160210ac4f1801f09d62c2c37180630b9a16f42fa8825104e00843d68b070142047a275ca530852136a00fca5309b610a45858b0d14a6007c58284eb0a13129458144eb89b610ac4f184211602074413c861f0d9a290c18880630b9a2c3c2de871b13422c1c08fd5e715fd007e52984db08422c0458682790c3e2c2c35f86cd003e1e54587871b160d007e5868a5309b610ac4f18421160202a458586cd14860c44031811f15ea0d0c00f8afe823f02a40e8831112021c642c189f7023e52fc09d44db961213ac58581d509b513ae5849491161a12bc58188bd0ba9136e03185cd0b322c3a149c32915f1006627786df13c6076429187f9105216f400c837109b6128c2758b0c8033278c27786df03b2148c3fe882101fe2bdc2de85e90ff61e2c14985992bd21acc58080190176187c2758b0d0de61a6c31495dd14a60c4457d8bd52bfa19b2275c62715f10a4e29080c114a60a4c379873685270ef41a1829289b716f42f484ef0dbe078c4f181d90a461fe44148371282a128c359861f11fa03041a184db14a5078e36f84ef0de610b40f194ef1616294c57a85bd03aa148c3fd87fd0f1620845c2934f07820c4457d83710242505435886b305e617d411e870289b71bccafd84a91609135e37286df185913462d392d280bb0174006425b8b3e096a261c9350cad12f65938c5f1a7d041601d85810209121e18c81ee828716040a14453a5d248dc22c924e84c30e24130437781d21642191c4fb08821e5429486c529e10c867ab8bf8847708ec19083770646137c2728c2685275284529426785262bd20b4c1cb02d1098e13382630b62511a226cfb9080e4732222c69321fd10d65e48bbf09da2f3a219c66317e910661bd8a7917c612cc5f343d9891a1c2c2e58616828709bc0288142868f0e8473983468203121c67b8100840b08142f88c72876f1d34a0b8bce870715a49ae431b89ae2322025c04b06350da646783828307060c87f431b8636179c0f34357a9be46d492c824321f5025e2688096869b10642009292864b0bfc6b88247048621aa17cc55d1b4d0ad644490d70ab64352106d2c7225a0b2490b4205a26a429c163921e834b17ac3484181834a13aa0bac1a506ae07445174147a39a46048cf8309239504a60e482b4810704d4192820d02520814abe894b069a051ca7f834905f20e540ba818d0302013c2428919093e020c31e4325825208144a5834d0a9e06341c483d8840b04a41a682050852108c1928621090a04d40a383491c660da470084530a960fb40764369826a0814ae08129069a10a4211832506d250449878e3886d32534242432588fe0634192930f0d4908161a683b70dee0e8409a812908460034b1893c91c66018c055801708fe063430e8875040a15d21a6c135028e0d344968348869b0d34242812928ae25321a6c34d025211fc2148135028e0d2498c9122869b04a423f81350dee0e84211842928ae5154ae094ff0a123b1c0d588a709b5083625e834c82530da409a8147091208341a4834d29fe52c409443ff8966))))) (q (q (q (ReplayFast.packedGroup 6 0x6c40dc83a70742397c71b826f17522e9c1a883751d0a0064abe8530827b08ac1d183a7027a0234a99826b1cbe38dc1328e84827b35441e3410b8d961b0c36883a10ee9020e03a80cd02160e4404182d51ab9020e115857d078e09ac085839100ea00ec41180cd0e923574692875505d2020a086c47b0381042e0b280cd00e9040e031963081a7061c03f84c9288203a4317854b07b1032e1c28018810731bc004821a809b01341fc84011fde01de01e804d07f20f1c0f880830ace0acc95480770206422401b82d9058e0b4c933920924720aac30891930216034c0658287027a0a9a085c611031e07e479984111a160d3c14083e28207062c1844077809a0fe404182b3255207c42b3810301a2027c8e4919300ee0f1c2b3859d0316063c8449267006e1d940868f59040648243a486110ebe096c764834f22e20c0415b410381a2005c1e3807d0f3e584c0ad817b030e42240e18037005a080c06b87490ea21bfc393810302164a2409c84a5267248e431b9170861315342c742b3809a0fe40f880830566034404f908905be063c9338697179d0ace02683f9078e07c40c5854d0a9d0aae03e932e83e301341fe83f92541020e02683f907fa4a84026840107f2445c7f7808305664222041c04d07f210047f7959b009a0fe42008fef01b6499c184808324720b3c95492390ce654aa041d2671082464c02281f1078e39cc12792a909720aac386920902f6061c04181c3239245c40168ec901de4a243b3929b0f86151a155c2dd01b2180c155430987f210040688fee81b70344a7a404d809a40042da834c809b034404f80d1002e4a4c20192bf0566425c01c85651e3a056c0bd8187031e49cc23883552256011442091950b3e013496282dd0d2e0c242339215257203bc21e81c3049600b4119917900da474c0a192ac809b49cc02692b908fa0d82026c47101b639cc92582cf00990d862388e73249604e453f435588e20e5a0e7c55f2ae106061a0800c82eb05d429081808253073c094433f89be029e14880a70f5d0cce2d5932085032ce4140422986e2166a10bc64f0ce905a6054814107c205a439987cd0fd210543598838841318e4339408381060822074d4410992152c31784511ba603a2096c03b0ac2090c1149588824f4234093902b2156192c09690ad026a41cc827802908aa19cc332912508524f545c6412d8c96101c1fc8f7f064e426a093d33d0496010409386d92732426c7bf83fb2119049e1259037049e413c03190ab207609fc137864b025a51b4827824b206e093c83990ab215a085c7bf832729ea049a096d073209e41fc1d58ba912ea2ed42e3812c864f00f4af24325857607d218fc6f50e290c2eab890f2860b35b42328e5685db100c18f427b9082027c021809d00fe03341fa8e072a22062ca29853d04f612141768ad329f24cfc35d93872aee04c41a48aa9065d0bb60c58e070086027403f80cd07ea54440c4937905da093c33942eda24604c414a82ed03dd0bde8ce91c3057e46aa176c0ad08325132116c6e705720b440fa417d82fa08b2066c0cd0d8606c429482b383161dea066cd6905da033415981bf0da20e9c1d082f7198e1274a8f8b2a85ef0bb40c583a30742085472142ed811a09ac1e380cd05660e9c1d08df11ad2034497183a3074e399471d8e5b1c36390c23a869906a20c246578a2b1962057461f421184660032066c2b30daa1b0c1d085fb04220334115820f2a620942108c6d50d8617ec15993590b76138c361842d04560e9436883a7074219b47538211064e0f3a159ce07001a35a401582330d8606c43688043011a380c1598529099e545446c882c8567115430d4297846a113a14ac14d095a0d9a149c7c70c25031e027836d018e041a019c033051708e4249426785162f3212ec023002609741424213848a3cc20fad1a9244a07d42f8821283eb48940fa90ed0ac246a4121920d0a0e1d2c38095712421084e2f485c7244d057e2b0822902bd07d60fa920d04263f140229511244e100c1fc922111324862109c08d241a101c28292270ae2084a0fad44923e247fc0fa83bb0d360ef49c281ab035a1af435d836b06160c6449541f5a3fe51248f881f52352018c1d58bbf059e418ca989303244a489c2f88bf529fe540ca4292ec83eb46a48ff944923e20eac5df82cf20c654c4a299225244e14ec2f88bf52b820bb417541e3899235f20eac64b02690196449863500c906ce43181f5067e0dba0c9c6a7081e0cac1948a9882fb137c2e9949b2a8d054687a83f921f504ce2698444803b005c00a801d1eb21faa042cacf0109049e3b981b3210e0ff4841411fa0b20fe482a4085810a064a07fc251001903ae4fa86650cc244ea066c3a52a3e0d22063c30508b503062e380870ade03042148571010e031c2b786730a8214f429c80cd021e221c21180eb26660634242853b11ae448c22083ed023503ae006867301d61e040ed82b303dd03ae006825100b219cc98d8230819b15c404380c7007e15bc33985f7085a14f406689750dd20da439f8bcd04fa3f9420e894b02aa1e22066c0c7007e15bc2a0839302261794763894d0c4205f4211868d1b620332063c571010e15bc33985f9085a16d4063848d01d62f345088c2d05160dc407f8c250dbe07647ab8c1f09fe1dac00c40ffa7aa571a075c0c7010e) (ReplayFast.packedGroup 6 0x11e69b8d3b03d2343c001804708aa11a422c8d4d1a8e183c3ab8d4107f202d2023c3050dfe1ec43e0870503d2343c00185130a2a095c68a80472a36351c21b84390a5e00141e94305aa76354a180c52b2c4e1f8a06ec60701ba10fa132c55f07a5080e2af96112c0d07a669b84711a6e34ec6a9810f860a3baa069c43b0a4a041a05aca9d1ab1000e32580d300060c0405a8d371dde3b8c1fe83271dad02d605a846f0406192c00b80d3060202d41328f4b0612365413d8dd507f23c6403f8497031205cc0bf8ec103d21a5c16d810f19150c2606980b500723c0c1848f4684cb0c0413284031eaa02d401c834c84cb192c1018301016a100c6cf827b1bc200ec13242fb9b3609ec6ed420381a6080a132c2fb1ea9080e00183011ab2100c6a640d384060344069809f0405094e03f807d068d034e05a830101a63bbc101818f1d6a1a5c0c58d8308e6094c2808c0e84a7144461340f38a2e145428884b70fc61f9c37f87b50619034e101803d01a6062c132811281a7034c05a846f1b0e37346cd40d3816a11bc10180d1002e00f418080f30072583c17d8f551e6a0fe478f80d30d0d080e00180b51a6e080c687803908f6094a101c0030406345400180b5007611bc129c2fb1aa5080e00182031a8e000c05a84631aa5080e001847f06c2080c1b38d408407000c698847f0a26144426481e304161d5c3ce8d1f04a6349c10183510a4a32b21b3c00306020fe46ac436181ca38121aac5170a2a0f0a001c35506023bbc1aa8ee9016a0d54768865d0ac61454288953b0af61f0437f87e7101a12d42ca845508e611ac119864b1b063b8c001939686ab02d401a834d0602101c7aa40d98b4e0ba406c434d88de0bea1a3ce272c363b5a186cd1b07ad0bee28a851105f50c2670a8305a65a54ea17dc2fb1c290c0617485c6816b02d4174c5170a2210a42118bfe816b02d42e38f60816b3c4c17486ff101a02d470b85811eb6399c17bc55b0422556205ac0b50e52379a174d53b1eb502d605a8d5f080e3bd205acef5007a034400b83f91e5601fc34384031e9e1ab4b0980d31d96049c7a080b508ca1d243ec9606854b0a9433d94a485c756c45e542b9a1e2101c87d42b7984e4bf45fc42b3829a0e240ca42ab89aa106c1c742a78cfe237a085ce3d02150a3e2388459213d0a1e37a85fa8503140431f416d839605b2139c431098909be36e941e84d721ac1358127058e07d2135c2c904e503a607c806c80e301c407440d380e2034a132c0710a99031e03880c680bf01c402f425b80e20dda025c0710095095603882e2847f01c41cf400380e2000a11ec0710eb502c603880b0847301c4421422d80e21f5a115c0710e79086e038850e843301c4230421580e2112a101c071079907c603883ca83db01c418641e980e207a20e1c0710385041e0388106809f01c4027416782ce1104a9e41d7981e2a2c2578c26839f46f48dc84032381070615d82d320a906fe16a81268373075c14c85cf0152136c2db41b1a63e396410a41a1a3823eb420391b8833f1b140cf4165895654e20b0c0c10b91054e279845e828b19440b3407580ea2f3209ec46f08e2049a086c2e70335042e03881530c7d01b683a806d1ede042c086824b26f101b6036840720f9043680e904120f601b483e85f1025a41da085d031208241ec0859076800f20343af8755000d042e036907d0be208f4028810b039e09bc40690390dfe203c1fc840d261e41e2085d243039d01b6085907b00e2075483286652082091c03190770c964f3c0d3809f03da0c9c0368dfb06b240e418a938520f210bc2d0841d149a050c369903082173dbc83a81d508f241ec83b80c1006a41942d3857b0b8a199436085e91dca161206cc0c10b89033616682b9059e406205fc15b065203e446d8218810732f42de8cb8810340a480b85f1204d01d611682f680e308ac1e3808100e201d471f823f017e09ac69080831c7603346b6810d2b36399205fc0bf00e2042c7328e0700e201d471f810b1cca553471d8081078e157c6b682bd01b21632085c3c7006a01c403a8e3f0102157c11581a10b4638ec40a8e112afa1edc18283d2817f0f1c01a8081045601c403a8e3f047e36bcac4874b0e023b9a049c65d006501d6038822b010215f41e3855f074a0e8409e8daf007608e4a97407180e2023406680750d961b5436186d10742024c3ba95110bf5024e0688071874e0e8c038955b078e37b425e407180e20204115823d017e36ac1378093101a1d543558dc2812708ac0498081047a15f41e383a5074255841a440bf81260e941d08349045602042be83c70c761d2c380823d2ac1024e0498071010208ac11e8e211a5636d413780be812701c41888092817f05140288e9c812708ac10780fe80e3042c216813d04560e941d08071154e2aa4a89954d1a32024c137828f1c460f9470f4093874a0e9c1d0809318662a3418e8c2e81270e941d383a1012630ec18b8a9081270e941d3831306522a3a038c10b085a02fc09e83c71c4234ac01a8d191a5601bc115826f07460e9c1d08e9500e255f4735825506a21d9c61e8c310e260dfc04940719d2a34ac1d181b103720e9c1d08d77032205845928b1500e22c42085c10b027a06fc36186d10852127c33a9122827b093c1a340819a323b141d186d50456083c09e80811a32)) (q (ReplayFast.packedGroup 6 0xb1e08b8126858b18b409342a598521be4a5e425b8dde17ec02d85a902ae21f204cc4470131094e16d82c4847b0c4444388d7085a005c11e82530a960c443644253847a0c4433980c10c820c444438ef30ca653e42a8865103d3094c0f48a7b04af0c4c53b41e989520ca40f442538b4a19c211ec3110e8d08c63ae91ca8407197401b82df0d0a55243a7853310363b720fdc24105a607ea0f4c317192d015e19982f480ab54fc02b8054839f07a43778005001a18342aa82030686540c0e78278845358bc30794ae839f287c0e74203800a1d1a0f4c0050e8e003428c8555000a1834377842d002e0c44214803d049e540cae095e504f217540e78e031ac60a5c38a80490869073e2168f59165e073a0eec96b08da410a0e7d5c10e2a17ec76186091c720bac0e741bf9f163dc41638fbe834b284c4fd8a0b082628120a8c11f20c1053e0a890f080ab0154058410f8db20bd2079c2d3037d03c607c837f00d90396843908b08123dc2067ccc9019e12a42598cc28007000c15240dd8006069206cc003100d035e001880481671da44164095847a0bd203dc07b1116433203dc03b006e410a024c0f104521df480b4047a08641141fc904c805f15ec8a5400b81220062004c343224900160069511085a3d642fb803d034e0dcc09a887a80070014005802f08e2000c6e280091e0d000e023959b0005002e005802f800a3b42005c00b009201ec023804300061204307938f005e005c0728e2b005901ee023800500fe331c78183f71df100be072804327a600bc0b9817f012a02cc097804e809300146c3400b800a361c06c8049008e010c00185170a26145479a84591c06095c03d87b10f761f6421c843701ba002c06b85351d0e4ccc99b83e91d120f143458f1e81b301240f48dda8093012400281e91b8901260028eff08b200260148e4e800b001402380030a2e145401e80f300123cd46cd860f01a212049c780e5002e380406c835507ae0f5470680490aee00b4118807d06e6018c73040d9808e002407980d105f6366c0028f3501b21bfc3d88257198e11a47a3400981b254ec37f87b101e60014023800301a200246c8827b1b9e095c2348e031e5d002606c953b0dfe1ec43e087e701e6000c28a8511001211542408257096a35943328e731af1002602380d101b254ec37f880d0f821f9c2bd80f30012043c0a78d790cca400c1238d6e829f011c28a851104f636dc66386651baa11a425a410f808e00f40018e732a2a3592004c0030c1e0364a9d86ff0f6203cc12b84690552002454e83f9008e58547a540f381b2000c28b85150a2211c4087814f1bb639cc7548139096e0c04079414f81b211c4087856d04ae03cc3d881390dfe3aa41aa86371c1903660238ee92a761efc3e48253279d02d632583268013011c6c580711b29001600280470006002422b845d1b06380c7714009800a00243ed87bd2a763ba2004c0050a261454b0380dd0872035c0048d83000639dc3e383051d11002602386a91b05001628b85130a2a116405a8439086e001400440b58a2e14543ed87050f7a1ed41ea83d70a56346a023c0d90406011c05a80350a2e144c28a8459029e10e421b8009801214bc24583d6829f02d410180d908b2011c01a85170a2a1f6c38287bd0f6a4b5c1ea40d98406000c0a781dd01b2149c12d82e1016a3644238810f1e69080e001814f03ba0364293825b05c2011c05a80351b0e3bfc23882031e0d096e264862f04b50776191814f808e02d41fd84071e4a0c5406cc5130a2203640a78b3b0a2e335c02384250611053e06c804703ba011c05a8407029e0b841a685c70992367c786961f021e3d520a7c0d9008e053c0eec42d0846145c2888b33012228da0a7c00306ce13441a340d9829e0d1c38380d8829f036438382e1016a011c0a784071b3e3c3428885130a2a33b426e80030c3e1ad4357850319f6115423e93192c5e1a740878ca119f220d4571414f81b2108c1a684ff01b2108c26e85110992536c17080b50006187c35b86b50d5e14446cf8f0d2c3e043c6728ce90be6207c34e40d985c202d402385170a26144466b8351080e053c26484ff199e0364b0f8d9e829f145c288851319ae053c17081dd05d10d4628985110a2e335c17080b5008e0fec1b38d8b09fe11c466742e1816a011c00185170a220b841b0836d07f6101c1b38f252a8a15bc73f850d031a0d7475d8375195636fc1a88e2e86db0b841b6800286eb0b84211834c86db120c1b3c0b5008e0fec2028f1886c30b84214834d816a011c1fd84070b8e3c92170c2e1064703641a3416786461af40b3430d89321c2424d42e1861a000c7128003016a011c20382e1008e02d401a8f3b1d1a3d5406e845927be0992186c0b5008e000c28a85110f8e3a24182830d1c4a5514a388013069a108498c8cdd080e116479d434d87e214ec400430d80061f1c7448305052e0c321a3c0b5008e101c2028f4a861b144c28a851129fa0c342108346860b000c28b85130a2a1444241848129fa4c641824347a63233b2186c5170a26145498c8cd28613024452341678d76059a174c2e9085d0c16676842119a502d605a804683d3381c00140b59da23ba4a9d87bf0f92000c05a8ed703d23bbc170c2e909a107a6774953b0dfe20342bd8ee905ee392a05ac0032c36100471382e11ddd) (q (ReplayFast.packedGroup 6 0x512445a848d181907ce12992dc834b192c17d419f8d76067a02ec1a50e49004e009821a8063130c018405580ba01520d9c481051105f6290817c820f07cc0d9401f803e041a06ec5ef01b9068e04881a284d3003c43d416989ce05a2104c2090aa507c656f82991579079e0f3830303e1098615f82d72031096609381f5057a09aa12ac00b142109262778cfe8473490432e924484430d64217421b804601f414242058b7a09ba0edcb6d032b11c416f40f58abe03d209dc13b0155054e22691e48293170c242413b847e0bd2097c3e7010e0a6c86c40e785060bf402740d9997e0a6467940d7853232d2065c41d08864b8c25985be8187039c97140a58c8e09dc7c4409984b2422c23992aa8113101c866408584f217742f08156806324d47c58031203d014e9f282c6802b192c5c640098112448c00a80090c96000c616808500a6515c0658bcc810b16d46128a1103b22a247ab8bcd183e12bc606809917ee515c0424099875251fc1a4408980123094001831100c658c45fb8c2d082e018c616963100a72fdc1c08bcc802b0034001864b00c6448c00a8349043a4c6439785c304fd0026006806300120d2410e827f0132309c5e48a8517e653343d3878501860a84acc869f00a603e400c405381322f24542800d00120d246138bf3299a1eac38e864b141a000c0ed81af036e02940ba891f0112014c0c84099862200241ff80d90032018c0068349043a09fc325800303b6030cacc809901ae1c3c50189fd09ba0e0497e40d982a64bd206bc00900c600341a4821d04fe000c0ed80c32b321b940d781b7014a026406b808d0e1e13741d740d783220e341ad80c38e5e448a04cc00d03b6247c0294089811a030a00ac1350205002600181d50205000e00680e7067a0d0c188864b001251347c4812f000628446128a89179a0054042cb470031005600683430c9628440ec8bcd067a2f6c0319091123e077c06b80d917ce0a8c044813b029204d400a877f005a06541dc821b03ea08e46658205010a13849828c1f037a026200ac015008a0abc27782048293052448c413b923e004c6fd87ea8113018c848864b123e1e04158930500fa04d404480ec81b3247c1c4815505620aca06bc4ff183e1c8433f83448007000c53b84b317ad000ea268f890dba1154325839d0c92035c48b891b179228342b98a85024204ec3e882210f0e20cc333858b0b1217c42f691230956036400186790cfa19fc3a18c1b0fbe11046f784370b8e0fac04f900884432a143258a0d04da003411994d7041e4cec5ff84ab2a722e4209dc12103a2160c3c593b9054224543c1801881af0b2c0ec81ef094e19241ce86dd0f3212cc53c8a8102761fec3fb88370cce17c42f6837901ae006433c867f169d04ee29194f3201e13745418261003104bea26864b025e28446128bdb15122f340ec824902762f34612864b1422171c39084ef168e4b3400c842f09fe16b209dc7fb0b06188c31581210c9628440ec892712461b7400682330be217b411086b109de505416e813a84931fb46124221873a1fec3fb878b01ae0bcc33e8e34825f189c0f74009801a0024073c64b05f6568438f830101ce192c1348b8d05f605d438f8bf50ec212bc50384a917de1944a678e5117e1039e3258269171a0becad0871f06e20c141b482eb095e05545038c11001a018c4fb8341123e06f40978283260a0ac4110824904aa039a182c64b2b420e043b043019d9e1d82134c65b0df6192c180864b001a018c1a48779043a1cbc32c80b704fe041c2d882688603196c38f80cf094e282414c8c1485f7569c54342d18c3e19ca167c3b72a8108fe98785b3047d099e39f867304cd0a9e036931305a60af486e42898c1e4d1a12ec2650cba387207ac0f528fa09920fbcd9d04ba07da0dfc369118d008601088490f35069616882cf024d034e21080d280ef01dc854414d829a0baa0ccd1bb23720fe48e04027854e1264366830d09061404b178289037a10ac70095ad0852059c210831508aa08d49bd8ccb07da006404f8f970332009c3b1834b049a08cc17a828316da06943a08091037d009e651802713a60b4cad8823301221f147f842a79c02059c210831508fa2b4caea825a8513126c24f847d0b81096e5548349065a4d5c197416789f6059a10acb35022e01b20f8c10706be08520f4c2d905b6049a043c2d50649016e6f5872a801f1bbc2ed93c9054e021c18085430a76152c2d48937001e016c0d794ed072a045c1b493e500d9021e37793c9010e07a417d86ef2792176c339822303e206bc2eb41e985f611542ed842d002e0c143398ef30c72194c12d82330dde4f2421680170d9216a499582a7072a0da477986510ca610a49d2828903d21542182c6ef010e4f2217dc6ef1c110a9e153842d002e1bbc17d93c8854f0c14a7c85db0dde4f2400285b5085a005c2a1853b0a9616a449b800f00b606bc174878129da137427f83bf02ea08f41b88309054e4bf41908bf0854f306c5f982a7184d0c265df8bc9082e2f3a182c6ef279210b409a86ef27920c0471e8672860310b400b82fb810e1b22174c1b706750b862d3816085bf0b7c170907085bf16d416f426986ca09a2170d067001a08cca36901b0ada141c3a5906f0e0241a4790957085bf419c3259071080e3db401e83f92bca41aa159c1df0565) (ReplayFast.packedGroup 6 0x5624866400581822b2c06085f90bee10b400b81d5018a08ac3628059034e027c9e5818729ea562c0bd83631e2201e40638005033e099a02cc2e10182075400680ff04d236fc2fb8059085a005c03383151172448c1b98e0101162232062c00d085a07541348251062a0314170811b020208f4332801915122844612813909ae068a062c31500ce016410780c10bf217dc216801703aa02340d3809f1bfe3d647b181611e220dcc443823d0efe086426c955f0cb2041c06580c4825f09f417f812f01c6079a0cfc37105d6067c1b540cd854e033416f82d90586436a042c56b0109053609e8d80812f00ac3bd404f829a0da2011cbf906522a2a00fc85317f1006e21d809707de1e74317804f0036008c00f4207809a57b2102c3890529077632595a083a70d0ca2641c980c6032c45c8790838704f480f8473223505fe7d78fef0be23fc20becf9f22ca101c8b0411b865a0b8408d4175898e43ea0b9c2d3057641820b3c0fd0589051e09e8274824f049c006414595524f5424340cf85723e1a062c1750bfa1854067817d189208dc062407188fa01c209ad3d502630d0c0064129868658b2093c343022903a61c280e880d704a40358206824303dc9a880aa822b000c0524053859e014a084c6f30aa503ee4b581dd238d03de08a82ed046103462ef866f0bc6055a008c011003608943a240bf807e51c2056c8b50e4102662f8809c80a34aac05f913d0132512492e91e50c9609ec809803525a2091ca6a80ad256e54b4125857b101a45f43aa80f500a203ec202955d25964b3c0f19198813302fc89e872922fa049c955809900720034127925d01ea4b4205fd2d12556034404c80be81a34aac96880bf08aa0aa496540bf80524792056d4d50ce62d5a042c5672ae901f6543808500fa1cc2042cc0b010a01f460a8a87021230ac05f8bcb085602b454380f902b60274507809f001605c45fa8ad309063da205fc00d015a30ac27c815b150e02742158673141e0d0c0058bcb06d202fc5fa40ad815a01f447040ad803202b461494f9010b021461140ad9dda01f654380f71f120484605807d0ed20c4461580f7184603440568bf481a30274276407d985603dc61180d10d761bcc6f78bf5183a13843b7807c8243448407bc0d101ee1be499f871102421944114866c824303dc15280d081ef034404e8bf503a603dca7c8c29066e2aac3d587a11856059c60e867f267e1af42108c0107c213942608431093103de5fa8c2b1816320c0688c2b0dc2074c04e83b30f4a20a407b84b118521bc4a128c1d262a40ba07bc4f51855034604e8019039230ac0688bf508663a2c3d5873b01ee2f6418e813118460484605842b141e13dc00c800b1e8904860988c230242051a098c4f300f9048604e8e8b0f561e8432284e91ebe1004a0640f79856006404e80d117ea3a2c3d587a1026203dc6148135028a048209ac0d108660e5410a40f7985600640688bf509660cdc2588c231816059c98c80f71839034609a80d1015a30a2068cbcb01a230ac00c84b10e72302c0a3c167183904d69ea80d082434c641398c1c81a3308c2598c290ca21bcc33a80ad868608445aa409d82423054006809d01a20cf45fa8a87179602b46148c2b299a0e0431387a5105212c4605947f183a13948174121950e02b4084c4ab185103460428c2327aa03440568c29013a00342dc8eec81a310ac97140ad810a308c006809d06823f0204ecbcb02122fd40688c2b013a02146118349150e02b450794f702e20062084c0d1010a2b4c61140d198562f640428c23001a03440848bf513d64dbc614838917961e645f241099856021461180d109fa307433f850118162a1c26e8bcb0c5a570a068ca87185600640688085184600344f58c29179612c439c8c0b09f63072068c01917b20274543812118560c445fa954f0f4e160c28f8bca813b2a1c5ec808518464f545fa831d013a02b450783950016027c2198fc6815b02145fe409d810a308c215808518464f545fa8bd9141e0a345e580ad185253e404e40ad810a308c9ea8bf518562a1c1c0831d03c20844255835309623054a9c8c0b004e08e204ec77111c102165438bcb013a2fd41948084813b027400c800d11f24d1204eca870a4200347c484a9182a194461586df09e6403c04e88030cea1eb43798bcb17ea0ca42ec409d86220d0c03e8bf4810b01f42778c2a80fb2f2c9ed92fc80b709ac12c82d504c1010e0e58091040900162e380052ae500ae006824d01a209ec00682330312062c0bf804302e600ac2948f530d76016c04e8deb25aa133c175845512d900ae0b980d1008604d400695e504f608cc0c4818b06224f3c03c807d2a0e00ac0e795c129fe108c891941125aa23047008499015a51cc11d8e0f1c1604245b681468057010c06895e5031200ac0bf842f010a06620b9c00d02e605fc0e180d100860624015818b15a6515c1a183c10d7a1afc11082b10f1e23644854199a6360d22042c41f010a017a058c42d013e087c022842d2bca073c10d92f92a2214f4ae082872c623d646f5809d00f2066445480b102621e4c4854199a5aa066210fc42d008a086c6f58f5906e6073ca889631019500b6016821f0f21086e363821b0bb63b0c7ae94c928ae018c022842d0bee57940ccc2eb0331086e2168063039e09ecacd94f508ee)))) (q (q (ReplayFast.packedGroup 6 0x4782004c00d046651245b690d6800f06540004005801a001400381cf08524492003c005000e025c002800700b61dea003c03708aa002400382330bd201ec007824d005e016201bc005039e040c0cc819f001f03c4002400981620016034805b006e003c2148009006e01a402d824d023a06f40d7932b000a04ea034c0370bb610a40c2800500ce01a4125932b0f221b6462280ec80d300dc0078429000a01a41268009021e4caa034c037085203540078007000a17a40c381271552002c00093ab019e04b47e5402f8afa00ba01bc0a9006e10a404f800500de0bd40559123224a04ac034406f8152108c01b8429013e016c047801900de088c0d6892e80df064c46a826100de02bc37683988153032c01bc0b90686093c1888005000e1bbc0c780370cb610a404f82330bd2019c12d8597102e1d4c05480df105902a6018831b2b120bd405581c5219a1e742648968811f00149d5406f97d608945f980a9292e2fe2003c06f028208cc002824d00ce02d49cc800680df108c0a0800500de40440268fef261e15947d38233049e09347ca8fa31f6a04147fb406f88460014037930f040d01be04784072512023c20381410466464c2cf806f049a45c40a191c8811f00148cb808f028208cc00285e9049a45ec8f0829f2569023e037814104660014047824f049a44e48bd91e1024a4ad20a0c233000a016c214807102be05040b58fef02e23e520a0c00500b601c41038423261e092c04f814126563bcc065c103019505c67988b6d0a6e3dec22a961d200d05ae0058269045212cc25482210dfa05ea0afcc1724b24fd40264141a3c24724026840727ea3ed2078c05b00e1001e02691e1256a465c96183dd22f5000600391ad21e248e41218079247617c43919239246215ecab8815f101a205c409881105be1bfc3a9881b10324d6cac48fc900020f6c2478491246a331c6ef9237247a11ac34a8d6b05f1001e078825900f248ec91c92310af646248d6872922c2001c17b40f180f248ec9188fc90e5203c43948079246248e48d69161247615ec17b8763023620340f186ff0a8e48d2078d1890b3e01bc8b091ad0422050a072c0e508d205dc85340a3875206c4378832902b622dc0e683a900f20e5405180f102b63b1c3418334814703e40ad88b709ba13ec0b8814102d6067405182310f4a16dc1d6818f00f905c6610817102f906de0ea80aa8363056c08b839501e1067e00480ca820700140814199800a0c7a0c7c0050e29061ea4480052791061600295c082f30dc40d8417581c60a4a0b9c1f102e5036606c81ba827f06dc155410784de0032080c47b0a91039e38d865d2b7101d633988b500e90356002929481a32b0414c817480431be4214933f15a613ec2108021042604040fd81e70e72067a010c021020e04fc06a82370e72061a010c371004205f202ac2c120a900760ea801d01a20c7c06881cf00aa0662068c00d00aa00741298055031e01c406886bf0d7a00740bc81850692039c10e838d037a572c13b418f81a2015400e86f10185034602a801d00e2063c9f680c280ab0074038818f03aa00341a1810315a6034200ec1d500e2063c01580f7003a0154123401d831e061400e40c58c960312093c64b05c90456325812681a3192c08a4017802e0342084c017021101ae325806a8187192c061402d802e00b213fc64b2b3909f63258646814b192c05240cb8c96032a12ac64b04a909ee325876084f3005c17442778c961caa139c64b04f50076325801c84df192c3bc426b8c961dd2057c64b015d082600b8208836b192c0da42698c960faa133c64b0671098632589d084b7005c2ea42598c962102129c64b25c5055e00b8156848f005c3c6423d802e1dfa11dc64b140d02f632580bc846f192c4ee42318c96284a116c64b13f908ae3258a0c8453192c4e742258c96280a110c64b1421087e32589fe8437192c50042198c9627ea10ac64b1431084e3258a3883f7192c51a41e78c96275a0e4c64b13c106ee3258a40834f192c51f41a38c9628ea0cfc64b1445061e3258a2682fb192c505417b8c9628220bac64b13b505ce32589d882c3192c528413f8c9627a2083c64b149d040632589e481ff192c21740d58c96292200bc64b002d031e3f8817302e903163238627036900de0029502805301140368029006e43bc06a90ff0cca157c01c83d30f661c042138d1d220100de0368029008a158401b80c7018a48a43328139048a0b4c09f83a9000a06948dc40c580da011410984710189031e9348213245900a602281d524d2442c23880292381031601491aa81831fdc3f940b9800a1d1a04fc00529fd01c6325809e808b030493384071fc2192c8df80c1080649e4026807f2c2601b401c8565011a02e49408071018a49dc915846507a61ee43a981fb008a442205cc0b90a3a4422062c64b0182100c93c804d00fe339c994822d0e1a18fc665839a808b192c02295e4818301e493f40b99fc202e4a88927e8173192c02295e50099016e443800d047a0014030805b0cb61bbc9c08673039e18342aa8d57037608cc002817d019e305c249803328f5016e214823d224608d4211892d00ce10a4002842d29fe12640f79125299e096c23f847d00b6155c9dd81c8811706040cd40798b8e0016211800480b302e43478593102a205c3db875307a6) (ReplayFast.packedGroup 6 0xe400380f30ce62f340038665029900e603c8085000e090407981fd0e961c043a7881b10ae00e402092a90cc2001a020c00701e631d201cc0150cbe4c34794401580f201cc0284007800e0054000821103b5001e00682330002005416f8039000e01e400290fb0aca0f4c3d98701219243e42f8830a802b0034000800704662db40008015000a01e4067814f0806580c87b4015800e0004002807921f600341198b6c800f000403c800708de11a400a925d05e2495c0008cc7080e3f5a00ac0070002116422a80792a42494422995210002045c0c584071f9d00166ab8079289219cc00a94d5267a08cc12588b50132001403480af11ae09b411c816522c50016a2488b5049619cc02093d500c622e43c88004802b0054a248673006e2f3200ad4490ce6017c03293d5002a4d54455852d2b5e01d2032d4490141017ea2486731819017609c8064807b00f444c40578146002200dc42100f202ec02b850101ee02ac090807f0a76006c08893248037140400d891c80af01e402b801b0172017402f8ac7039202fc566405d8176002405c80c309620172061c0b906620cdc5df4057803602e40b08057199a336405fd4e90371006e378942503c214a4210801b00f253e405c80bb017e030c56c8ae7159a11c49f540c3801204e402e847101fa32148e283e1192102fe378942503c214a4210801b00f202ec17a818b008d02ee05680b9a7aa1be4545800d068630b499f84b1181d02962de8008800b001405240b1800a030a04cc00501310276002809c80fb001403e40af800a0692001c005000502b6002827a8153001413b40a3800a0b8a025c005009502560028106811f00141354089800a0772041c0050eb101a60028252802b001400a4065800a2bba02fc00515e1015e0028d00803f18dc00281d5015613740048311042201f42de805700ca0064280820126be074c00f4057800a0754004805f00fa16f410880ab0076015c0d080050402018403381d70af24dbc0bc850a80af00140ea800900fa16f410880ab09ba0bd418883710c7e08043f286690686015c06982b680cb00140ea800900fa16f473984550a360244118405f83aa043a01dc097005700ac08b8481090600ac2a78ec701c206dc0ea886f084200d2015c1d500560194034803b00bd01a6032848329f22b4c1a4800515a600ac0db810704f2094a032c02b03aa133c31f866b0cd2019403494f709fa0252034c82d00d2075401580650156389417a40698c7e19a424c40658c7e19a4006803f11f2546c2ac8065031a53dc03480050296001404180d9094a0342041c005095e12840b94069800a01f46048a7f0952035c0d1406580ca18fc031803b10ba042a032c005007e546c31f86690ab238ac11e800d11f202fc30f836b03ba19e401d81a504f608eca7b84dd2b8612945f7405f890602aa02ec00500fa334404181b9034d01661228202805b00b400c838500b2019401b811680b3001402c803526de09ea02cc643007e0172016c00501120164006806300be4e1496d805d04a60bac071803f02aa00b202fc005011201641c0803b26de078472c8253009e0bac0c8819702aa00fc28080690f2e51c402f820d017624a201dc00500760032044c005011206d413d936f00064e12044c00902a60b6c0448f8280b3002434b8152806f001401b807900fa003402c936f27aa1be41a18371003a01bc569933f011e13ec00c85bd0842028a047c6f915a64cfc27d80190842023c051c2311516308460180f902d1023e37c933f0042189c005901280df001437c807d0e4230b454482210dba0744569933f09f6006412a8e47183d0166002805900fa00dc03c81a504f616f4037801529f20da4038839500323f8c051826680df189c0284059800a01f401b807900120164034808f01521c8419591b70c4e01ba054c08f00f2002402c8069006e53eca7c8653037e027e6868256811f016401b8005062201e4004806900fa16f4037c231037210846014059800a01e4004803726de4f5402c801d0e4201bc1188ad30a02002c350406f800a01e400485bd00f900de0028079006e00d4004807d00de16f4002800900b21c841ff94da80df001403c80350012536c188806910a613742468097000a01e400494db00d2214c26e80aa80d30014a18405b880e125202cc00506860844100403b8186000c47c80a4806f19cc01b803b1fca08d4891403b807600dc03c8059077a0eec9c286bd035a18047ff912280b3001404e801504f616f4a6a403b800a00ea01bc005006e00ee03c80090ce602b201bc0370076036c246403b806e19cc01d800d06e20e5400c805b10620c6402c811a80b7001404e827f018a37940da405980f233bc3b1403b800a00dc04e8079091a13fc01d80ff0b5a031493881b48077001404e800d028a235c418827d04fe0cc45418a73067e08a201bc673110200dc0c6811b2636051201bc03f1172044a01ac005022a030a017c00501fd003e0fc81f307a20b040fa4009a39600bc8f2800f21ae00240069521046614dc8ec402f801e435c01d846f005e454c006823323c215f412e402f88de003c86b8637236a0d5c785400f8e52454c00482731f6e472c01a9449236a003c8e5800908b211bc8ec81b323c9002682691cb08e2413401c800d046600248da8f3121ae092c8a9800f81ea)) (q (ReplayFast.packedGroup 6 0x7600a803f28e200dc00840158002004410881e900ae3b945b640018422000401f8025007600545b684552b5e056200ac079002a0004012802b03f200ec1c186370066007400882110062133401c82c91fe64aa478785f1061d00e60fa865d241100ce008822f00a100c6008806f05923fcc954803322e900ae01d801103f2002404b805b11410096000803f002a00441088007010e00945b6845500560624649402baa4200fc03c8b950232045c2678e3d01da07b409f83f2804b000444080150022001c15d807904e10006000801d001a084403c80150002011c012802b16da1154126867704222db40fc803100f211c4183828b053900ae008885f01321a22012c01104220152000c01500f200440fc8007018e000415d82d3080e047c2018f6b007a417200ac075007200fca3880e32666005431b802b2b2200940c681490151005601c80e3266600fca38807503f2001c00a87c7001a00948748068802b01e40fc838300220b54108845516da3fcc787874b0e020054954403980ea08440358b6d08aa00e409e807f0c7d00e6108806b0a0e1d2c3808b6d08aa01d403c801103f2001c01c82d30c7e196c00680610102020c2cb828f00ee03bc123408380220b4c1088b6d08aa01e429b8297214217c4147408188aa089c07283070416165c2f881ea80d701ac00e80790022001c169908b00ea0264844406b80ea01e410881f9006201ac78d81ff0e921d7c37f87550c6e020404e807902fe17c48b892891652151c8c985c32535020603c91732516151c224810d253901fe0c081310cd619a4465808e80d701d403c80110422001c169908b1ee2159c787874b0e0242240358df480eb004410881f9008e00fca38845516da01d48e682d5000e18dc04b91490d1e024c7d740758422011c01f947108aa2db4071807900123a24684834f230201d49998fae80eb159c1088f0f26ca3512023c047003a07e400880790012159c108807b03fe1d443db807f003e011e03c800900220844003807505a62db420380fb1ed200f4023407f80f623dc9aa83d2800300440e0800080eb004400082d32085012e0fc804a80ab07e402a40718a6e47da012c03f0afe51c40c68389004901be9048fbf00664562035c665211101960088001059a0aec8f9405783f204ca02ac14716da09d2005c2cd0015010603180408027004c9e7404b80960b640c1404b80aa01b2021c003177208445a0806b00ca010c00881e50df204d402b8bad0c7e059c08b84cf1c560e240918421067a02f4102804b04c5015e035806500221be499f8ad309ba13ec037807100fa086402b801880df01ac0328135176d01ae0358ba914e601bc1088b41176604a42548bae80e703a400c406f80e62eca035c3a900cb2ee403e80790b7a01ba021ca73177201940218bb303be08445a094ed00e5010e5d3806500fa1a041088b4100d6010c58c80730d720dc41244043974e019403e80750086085203ac37d0d020922032c07d026a2edc2de86dd174e019437c84b1175a2b4c99f84dd0d46211c41082190842010c04181a90be901ce4628bb680e30cc4008406f80d20022032c37b002100be36b8a7a80170b4c036400380fa000c005802f150a29ec09a8a8880170194005802f805e08a400c94211515002e0018a7b150a2b4c03786e3045200bc00584fb26de00645458a8306e2072c723406f951629fc03c865b045200bc00580710c4a18fc809402f80062a1403c8a8b0b7a00245458229052202bc006936f11f229cc4188389151200444668a7680071484017806f00e602bc001800d11f220c4243800680e701e40528a8a80df08a40ec8a730ba20a442cc8a8a805f01942908229001600bc0ae801914e613c43f987f90f96102c1ef90b880cb16f4545402782b6009c09a80538c7e014a013cad3004e13ec26e806500220c4403e80578db6189c048838502da015c0e3816f01f22a0a032c011004e0e1409a806e804f13ec09a8011004e2bcc67e80f902d2108466c402789f63084008802701f22a2a013c16903ca108456684ab19aa009c01b4057870a1fbc2de88491221004603e801108422f040398bcf00ca004402b8bbf15a613ec9b783712bd501ce032801100ae2efc56984fb0df24cfc2108135179a2f3c58f80e7164501965e1801100ae2efc09a8bcd096229d202bc0790752022402b405f852217443b6884d041e013e0028250802307bc5e780a3179208b403e804f274e00445df87f91052003435c834306e20b4425140118022013e0f78a7502c62f0c5e484a9178a017c25f4011875201f4116829903de29d4006816317862f2474c885300ca0da41888d0d17460bac3298011043a336c156804f022256ec0fb404f979229d41d4807d045a0a640f7800d00ca2e8c4298d0d0ca60c4495181ad1d320da40278371032202340644065979201f4053822c80bf1944a67405da11614dc850405980fa2f4c5fd8c0d17c2026c6034041850601a201cc007000a01e401c895105fe002415a935500820e1c8e691c900b2410a020c07b202e36b486a90d9219a04e465d8e15105e040429985ff0f6a1a542c287e701ba030425d40398ce6001c0028079007203ac020808102722a22020c041000a00e40758673000e01e402e901f204e40a481083f90af6408c2c280b50061010600281c30073) (q (ReplayFast.packedGroup 5 0x240038011067a005456984dd0006108400b801900161c4499f92ef031a059c02c4017800a003c0138000802b001400780010036009c00c4013800a1be4000400f800a4f540004009800a4dbc0004007800a04d40004005800a049c0068001000a08a41a186f304561da4254817a800b00340018007001200142598c2c801300145458001000e0d0c379800509521da460c4007984e001603e8079000a00d4052400580020044002800900720c64003400980fa00141778011150a30941988006800b000403e88f90de61a6ca768019072606bc004900f0ffe017c0028063002a00c408486730c7202ca002c00100fa002447c8019201e1ffc02f80110d360e4c002800129da06bc37982170166005c01b8015025e00c40ab4009800223e4008869b07264e04a7681ab0de6002401c800f02ea045c1b7803104110026000807d11f20022007c001150a2f5c18b82df01f200648ef9385071215ca004d44b003100060068009007a00740098349012a00cc007806300f200ec00040138012007403c824d0162018c01e80a9008206bc0de95d5047e0006002801300010076004803d0022013c007802f000d0026002802303aa002401580250056008c01f834905ce00b401484710466093400f8137003900fe01182330cb60754004802d0ab600ac01f8025812e101c012403f805600b4014807b08e209943d987011a3a0072011c007002201e4004807d0b7a008a017c09f005d004e0098042802f005c021403d84da01a2000c0011f2d00ee5598042807320c402140378506010a019c0b7008500c612f8042805b000486a402b80024332014c001202d00960008f82803f0004857401d8002433a00ad3050085003e10e804280172b4c09a8280800300040058015001e00ec0328015001e548401d800b000200441088007059a0aec038400f802a003c0058001002207e404b8fe4802b00040fc800b0022005406683c903aa01240078211009600a45b6853700da115423482c120ba054482d8e3d2881003e005800100220844007801d0076548400382cd057647dc29b91f2803b007c007c00b000200440fc8fe5001e075401680450132014416491fc801700040088211003a002c01f9471007601e422a800716da0b348dc926901320112005c0110002007400f8025008a0b6400580b50099009601280290132002e00e80110002002c00380790422422c02e8b6d033611540c0863e805307e4000801105b202640144025803a0044000800b000e08440128b6d08aa18fc0458968803f0044000800b000e007c006803500ce01849b78579015a01cc05740258002004482182d92371) (ReplayFast.packedGroup 1 0x3c0048005000e00040098011000608c4110800d067a087c010879900a64bbc10d4003801a003c00280010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34149 : (runProg 6 (evenMask 217) (s34149,get4 s34149 0) p34149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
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
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h68 h76 h86 h88 h90 h100 h102 h104 h108 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u68 Z1851 68) 100) 104)
  have u98 := (R u104 (R u100 (R u68 Z1857 68) 100) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R Z7013 u116 116),(R u1 Z3 1)⟩,⟨Z888,(R (R Z4787 u22 22) u86 86),(R (R Z7588 u98 98) u99 99),Z888⟩,⟨(R u38 Z1934 38),(R (R Z5394 u22 22) u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2920 49),Z6264,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4036,(R (R Z7128 u98 98) u99 99),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z7731 u116 116),(R Z1179 u88 88)⟩,⟨Z2172,(R Z5560 u90 90),Z2172,Z2172⟩,⟨(R u63 Z3128 63),Z6428,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z478,(R (R Z4268 u22 22) u86 86),(R Z7239 u99 99),Z478⟩,⟨Z1381,(R (R Z5080 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2387,(R Z5872 u126 126),Z2387,Z2387⟩,⟨Z3320,(R Z6580 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z709,Z4636,(R (R Z7401 u88 88) u98 98),Z709⟩,⟨Z1513,Z5262,Z1513,Z1513⟩,⟨(R u49 Z2610 49),(R Z6130 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3563,Z6901,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R Z7044 u99 99),(R u65 Z27 65)⟩,⟨Z950,(R Z4815 u90 90),Z7629,Z950⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R (R Z5411 u22 22) u86 86) u126 126),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2968,Z6302,Z2968,Z2968⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4080 u76 76),Z7161,(R (R Z298 u86 86) u102 102)⟩,⟨Z1235,(R (R Z4972 u76 76) u90 90),(R (R Z7763 u98 98) u116 116),Z1235⟩,⟨(R u44 Z2243 44),Z5643,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3200,Z6464,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4304 u22 22) u86 86),(R (R Z7262 u99 99) u116 116),(R u15 Z518 15)⟩,⟨Z1402,(R Z5108 u90 90),Z1402,Z1402⟩,⟨Z2454,(R Z6046 u88 88),Z2454,Z2454⟩,⟨Z3412,(R Z6620 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),Z4682,(R Z7493 u88 88),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5310,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),Z6164,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z6922 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R Z7084 u88 88),(R u68 (R u65 Z64 65) 68)⟩,⟨Z981,Z4890,(R (R Z7657 u99 99) u116 116),Z981⟩,⟨Z2110,Z5458,Z2110,Z2110⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z6356 u88 88),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨Z356,(R Z4136 u90 90),Z7187,Z356⟩,⟨Z1293,(R Z5008 u76 76),Z7813,Z1293⟩,⟨Z2316,Z5740,Z2316,Z2316⟩,⟨(R u127 Z3251 127),Z6519,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4398 u90 90),Z7296,(R u15 Z622 15)⟩,⟨Z1429,(R (R Z5193 u22 22) u86 86),Z1429,Z1429⟩,⟨(R u113 Z2529 113),Z6071,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,Z6671,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z753 79),(R Z4720 u126 126),(R Z7520 u88 88),(R u79 Z753 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z5332 u22 22) u86 86) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6196 u98 98),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3647,(R Z6962 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),(R (R Z3986 u22 22) u86 86),Z7105,(R u100 (R u68 Z177 68) 100)⟩,⟨Z1065,(R (R Z4923 u76 76) u90 90),(R Z7689 u98 98),Z1065⟩,⟨Z2143,(R Z5510 u90 90),Z2143,Z2143⟩,⟨(R u44 Z3087 44),(R (R Z6391 u88 88) u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4194,(R Z7218 u99 99),(R u65 Z437 65)⟩,⟨Z1310,(R Z5045 u76 76),Z1310,Z1310⟩,⟨Z2351,Z5841,Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R Z6554 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z688,Z4464,(R Z7333 u98 98),Z688⟩,⟨Z1481,Z5218,Z1481,Z1481⟩,⟨(R u49 Z2545 49),Z6100,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,Z6711,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4750 u76 76) u126 126),(R (R Z7564 u88 88) u116 116),(R u79 Z788 79)⟩,⟨(R u38 Z1873 38),(R (R Z5356 u22 22) u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2849 127),Z6227,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3706,(R Z6989 u116 116),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,Z7025,(R u1 Z9 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z4793 u22 22) u86 86),(R (R Z7594 u98 98) u116 116),(R (R Z912 u86 86) u90 90)⟩,⟨(R u38 Z1944 38),(R (R Z5399 u22 22) u86 86),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2935,Z6280,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z239 65),(R Z4046 u126 126),(R (R Z7134 u98 98) u116 116),(R u65 Z239 65)⟩,⟨Z1188,(R (R (R Z4950 u22 22) u76 76) u86 86),(R (R (R Z7738 u98 98) u99 99) u116 116),Z1188⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5569 u90 90),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u127 Z3164 127),(R Z6440 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z483,(R (R Z4284 u22 22) u86 86),(R Z7245 u116 116),Z483⟩,⟨Z1389,(R (R Z5084 u22 22) u86 86),Z1389,Z1389⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z5942 u116 116),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3327,(R (R Z6592 u99 99) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z714,(R Z4648 u126 126),(R Z7424 u98 98),Z714⟩,⟨Z1529,Z5292,Z1529,Z1529⟩,⟨Z2652,(R Z6136 u99 99),Z2652,Z2652⟩,⟨Z3574,Z6906,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,Z7051,(R u65 Z31 65)⟩,⟨Z964,Z4836,(R Z7633 u98 98),Z964⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5415 u22 22) u86 86),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2981,(R Z6312 u98 98),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z309 15),(R Z4100 u76 76),(R Z7170 u116 116),(R u15 Z309 15)⟩,⟨Z1259,(R (R Z4977 u76 76) u90 90),(R (R Z7767 u98 98) u116 116),Z1259⟩,⟨(R u44 Z2249 44),(R Z5662 u126 126),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3232 63),(R Z6483 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4308 u22 22) u86 86),Z7268,(R u79 Z550 79)⟩,⟨Z1406,Z5127,Z1406,Z1406⟩,⟨(R Z2503 u108 108),Z6052,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3420,Z6626,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),Z4688,(R Z7500 u88 88),(R u15 Z741 15)⟩,⟨Z1606,(R (R Z5316 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2733 113),Z6172,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,(R Z6946 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7091 u88 88),Z88⟩,⟨Z998,Z4895,Z7663,Z998⟩,⟨Z2121,Z5484,Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R (R Z6362 u88 88) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z379 u4 4) u40 40),Z4164,(R Z7203 u88 88),(R (R Z379 u4 4) u40 40)⟩,⟨Z1297,(R Z5032 u76 76),Z7839,Z1297⟩,⟨Z2326,Z5748,Z2326,Z2326⟩,⟨(R u127 Z3255 127),Z6528,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4406 u90 90),(R (R Z7310 u88 88) u98 98),(R u79 Z645 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5197 u22 22) u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2533 113),Z6080,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,(R Z6692 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z759 15),(R Z4732 u126 126),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z6202,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,⟨Z3665,(R Z6972 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z4000,(R Z7109 u99 99),(R u100 (R u68 Z186 68) 100)⟩,⟨(R Z1074 u86 86),(R Z4931 u76 76),(R Z7695 u98 98),(R Z1074 u86 86)⟩,⟨(R u44 Z2147 44),(R Z5518 u90 90),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3101,(R Z6400 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z447 65),Z4232,(R Z7224 u116 116),(R u65 Z447 65)⟩,⟨Z1343,(R Z5051 u76 76),Z1343,Z1343⟩,⟨Z2358,(R Z5849 u126 126),Z2358,Z2358⟩,⟨(R u63 Z3272 63),(R (R Z6559 u98 98) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z693,Z4492,Z7352,Z693⟩,⟨Z1495,(R Z5224 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2549 49),Z6106,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R Z6887 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4765,(R Z7568 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R (R (R Z5362 u22 22) u86 86) u126 126),Z1897,Z1897⟩,⟨Z2859,Z6232,Z2859,Z2859⟩,⟨Z3733,(R Z6993 u98 98),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R Z7034 u116 116),(R u65 Z19 65)⟩,⟨Z922,(R (R Z4797 u22 22) u86 86),(R Z7604 u99 99),Z922⟩,⟨Z1990,(R (R Z5403 u22 22) u86 86),Z1990,Z1990⟩,⟨(R u113 Z2947 113),Z6286,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7144 u99 99),(R u38 Z262 38)⟩,⟨Z1192,(R Z4955 u76 76),(R Z7744 u98 98),Z1192⟩,⟨(R u44 Z2191 44),(R (R Z5580 u90 90) u126 126),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3182,Z6446,Z3182,Z3182⟩⟩,⟨⟨Z503,(R (R Z4292 u22 22) u86 86),(R Z7249 u98 98),Z503⟩,⟨Z1394,(R Z5088 u90 90),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6032,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3375,(R Z6598 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z718,Z4660,(R Z7445 u98 98),Z718⟩,⟨(R (R Z1550 u86 86) u126 126),Z5298,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2669,Z6147,Z2669,Z2669⟩,⟨Z3579,Z6911,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,Z7057,(R u1 Z40 1)⟩,⟨Z969,Z4856,(R (R Z7643 u98 98) u99 99),Z969⟩,⟨Z2083,(R Z5419 u90 90),Z2083,Z2083⟩,⟨Z2989,Z6320,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z328 79),(R Z4110 u76 76),Z7175,(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R Z4987 u76 76),(R Z7775 u99 99),(R Z1283 u90 90)⟩,⟨(R u44 Z2258 44),(R Z5706 u126 126),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3237 63),Z6492,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4340,Z7281,(R u79 Z557 79)⟩,⟨Z1410,(R Z5147 u126 126),Z1410,Z1410⟩,⟨(R u49 Z2514 49),Z6059,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3436,Z6660,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z745 79),Z4700,(R Z7508 u88 88),(R u79 Z745 79)⟩,⟨Z1629,(R (R Z5322 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2744 113),Z6182,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,(R Z6951 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,Z7095,(R u1 Z104 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4903 u126 126),Z7676,(R (R Z1018 u88 88) u116 116)⟩,⟨Z2134,Z5497,Z2134,Z2134⟩,⟨(R u127 Z3050 127),(R (R Z6368 u88 88) u99 99),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u68 Z392 68) 104),Z4178,(R Z7207 u88 88),(R u104 (R u68 Z392 68) 104)⟩,⟨Z1301,(R Z5037 u76 76),(R Z7852 u116 116),Z1301⟩,⟨Z2330,(R Z5822 u126 126),Z2330,Z2330⟩,⟨(R u127 Z3259 127),(R (R Z6535 u98 98) u99 99),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4428,(R (R Z7317 u88 88) u116 116),(R u79 Z656 79)⟩,⟨Z1452,(R (R Z5203 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u113 Z2537 113),(R Z6090 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,Z6700,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4737 u76 76) u90 90),(R Z7542 u88 88),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5341 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),Z6212,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3683,Z6978,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4020,Z7116,(R u1 Z201 1)⟩,⟨Z1141,(R (R Z4936 u76 76) u126 126),Z7708,Z1141⟩,⟨(R u44 Z2151 44),(R Z5526 u90 90),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3120 u108 108),Z6408,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z455,(R Z4250 u126 126),(R Z7228 u98 98),Z455⟩,⟨Z1364,(R (R Z5055 u76 76) u126 126),Z1364,Z1364⟩,⟨(R u38 Z2363 38),Z5855,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3296 127),(R Z6564 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z697,Z4538,(R (R Z7359 u98 98) u116 116),Z697⟩,⟨Z1500,(R Z5230 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2574 113),(R Z6116 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3546,(R Z6891 u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4773,Z7577,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1920 u102 102),(R (R Z5368 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2872,Z6242,Z2872,Z2872⟩,⟨Z3739,(R Z6999 u98 98),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,Z7040,(R u65 Z23 65)⟩,⟨Z940,Z4809,Z7611,Z940⟩,⟨(R u104 Z2006 104),(R (R (R Z5407 u22 22) u86 86) u126 126),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2956 113),Z6292,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4068 u76 76) u90 90),Z7150,(R Z294 u86 86)⟩,⟨Z1202,(R Z4964 u76 76),(R Z7755 u98 98),Z1202⟩,⟨(R (R Z2236 u99 99) u108 108),Z5604,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3196,(R Z6454 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4298 u22 22) u86 86),(R Z7255 u98 98),(R (R Z509 u76 76) u90 90)⟩,⟨Z1398,Z5098,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6038,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3394,Z6615,Z3394,Z3394⟩⟩,⟨⟨Z722,(R Z4672 u126 126),Z7488,Z722⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5302 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2673 u36 36),(R Z6158 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3593,Z6916,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,Z7071,(R u1 Z44 1)⟩,⟨Z974,Z4881,(R (R Z7649 u98 98) u116 116),Z974⟩,⟨Z2105,(R (R Z5430 u90 90) u126 126),Z2105,Z2105⟩,⟨Z3005,Z6346,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4118 u76 76) u126 126),Z7180,(R u79 Z343 79)⟩,⟨Z1289,(R Z5004 u76 76),(R Z7805 u116 116),Z1289⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5735,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3247 63),(R Z6500 u99 99),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4356,(R Z7290 u116 116),(R u44 Z581 44)⟩,⟨Z1414,Z5180,Z1414,Z1414⟩,⟨(R u113 Z2525 113),(R Z6064 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,Z6666,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z749 79),Z4712,(R (R Z7512 u88 88) u98 98),(R u79 Z749 79)⟩,⟨Z1645,(R (R (R Z5326 u22 22) u86 86) u126 126),Z1645,Z1645⟩,⟨(R u38 Z2756 38),Z6188,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3641,(R Z6958 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3911 u22 22) u86 86),Z7099,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1046 u22 22),(R Z4917 u76 76),(R Z7685 u116 116),(R Z1046 u22 22)⟩,⟨(R u44 Z2138 44),Z5504,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3063 127),(R Z6380 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4186 u126 126),(R Z7214 u88 88),(R u1 Z414 1)⟩,⟨Z1305,(R (R Z5041 u76 76) u126 126),Z1305,Z1305⟩,⟨Z2345,(R Z5837 u126 126),Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R Z6540 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4456,(R Z7322 u98 98),(R u79 Z660 79)⟩,⟨Z1471,(R (R (R Z5207 u22 22) u86 86) u126 126),Z1471,Z1471⟩,⟨Z2541,Z6095,Z2541,Z2541⟩,⟨Z3501,(R Z6706 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z767 15),(R Z4745 u76 76),(R Z7555 u88 88),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),(R (R Z5349 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2840 127),(R Z6222 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3697,(R Z6982 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4028,Z7120,(R u65 Z221 65)⟩,⟨Z1171,(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z7727 u116 116),Z1171⟩,⟨Z2155,(R Z5536 u90 90),Z2155,Z2155⟩,⟨Z3124,(R Z6412 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z471,(R (R (R Z4260 u22 22) u86 86) u90 90),(R Z7235 u116 116),Z471⟩,⟨Z1370,(R (R (R Z5074 u22 22) u86 86) u90 90),Z1370,Z1370⟩,⟨(R u38 Z2368 38),Z5864,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3300 127),(R Z6571 u99 99),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z705,Z4548,(R Z7374 u116 116),Z705⟩,⟨Z1506,Z5236,Z1506,Z1506⟩,⟨(R u49 Z2595 49),Z6123,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3555,Z6897,Z3555,Z3555⟩⟩,⟨⟨Z864,Z4782,Z7584,Z864⟩,⟨(R u38 Z1930 38),(R (R (R Z5372 u22 22) u86 86) u126 126),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u104 Z2899 104),(R Z6254 u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3759,(R Z7007 u99 99),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,Z7014,(R u1 Z4 1)⟩,⟨(R Z889 u22 22),(R (R Z4788 u22 22) u86 86),(R Z7589 u98 98),(R Z889 u22 22)⟩,⟨(R u38 Z1941 38),(R (R (R Z5396 u22 22) u86 86) u126 126),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2921 49),Z6270,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4038,(R Z7129 u98 98),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z4947 u22 22) u76 76) u86 86),Z7732,(R Z1180 u88 88)⟩,⟨Z2181,(R Z5561 u90 90),Z2181,Z2181⟩,⟨(R u63 Z3140 63),Z6436,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z480,(R (R Z4270 u22 22) u86 86),Z7240,Z480⟩,⟨Z1382,(R (R Z5081 u22 22) u86 86),Z1382,Z1382⟩,⟨(R (R Z2395 u102 102) u126 126),Z5886,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3323,(R Z6587 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z710,Z4640,(R (R Z7408 u88 88) u116 116),Z710⟩,⟨Z1516,Z5264,Z1516,Z1516⟩,⟨(R u113 Z2633 113),(R Z6131 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3564,(R Z6903 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7045,(R u65 Z28 65)⟩,⟨Z951,(R Z4818 u90 90),(R Z7630 u116 116),Z951⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5412 u22 22) u86 86),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2972,Z6306,Z2972,Z2972⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4092 u76 76),Z7162,(R (R Z299 u86 86) u102 102)⟩,⟨Z1236,(R (R Z4973 u76 76) u90 90),(R Z7764 u98 98),Z1236⟩,⟨(R u44 Z2245 44),Z5650,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3201,Z6472,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4305 u22 22) u86 86),(R Z7263 u99 99),(R u15 Z519 15)⟩,⟨Z1403,(R Z5110 u90 90),Z1403,Z1403⟩,⟨(R Z2478 u40 40),(R Z6048 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3413,Z6622,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z732 15),Z4684,(R Z7497 u88 88),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),Z6166,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,(R Z6929 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R Z7085 u88 88) u98 98),(R u65 Z66 65)⟩,⟨Z983,Z4891,(R Z7658 u99 99),Z983⟩,⟨Z2112,Z5460,Z2112,Z2112⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z6358 u88 88),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z4140,Z7191,(R (R Z375 u4 4) u40 40)⟩,⟨Z1294,(R Z5009 u76 76),(R Z7815 u116 116),Z1294⟩,⟨Z2317,Z5741,Z2317,Z2317⟩,⟨(R u127 Z3252 127),Z6520,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4400 u90 90),(R Z7307 u88 88),(R u15 Z630 15)⟩,⟨Z1438,(R (R (R Z5194 u22 22) u86 86) u90 90),Z1438,Z1438⟩,⟨(R u113 Z2530 113),Z6072,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,Z6672,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z755 79),Z4722,(R Z7521 u88 88),(R u79 Z755 79)⟩,⟨(R Z1657 u88 88),(R (R (R Z5333 u22 22) u86 86) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6198 u99 99),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3649,Z6965,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z3988 u22 22) u86 86),Z7106,(R u68 Z179 68)⟩,⟨(R Z1070 u86 86),(R Z4924 u76 76),(R Z7691 u98 98),(R Z1070 u86 86)⟩,⟨Z2144,(R Z5514 u90 90),Z2144,Z2144⟩,⟨(R u44 Z3088 44),(R Z6396 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4198 u90 90),Z7219,(R u65 Z440 65)⟩,⟨Z1311,(R Z5047 u76 76),Z1311,Z1311⟩,⟨Z2352,(R Z5842 u126 126),Z2352,Z2352⟩,⟨(R u63 Z3269 63),(R Z6555 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,(R Z4466 u126 126),(R Z7340 u116 116),Z689⟩,⟨Z1482,Z5219,Z1482,Z1482⟩,⟨(R u49 Z2546 49),Z6102,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,Z6712,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4752 u22 22) u86 86),(R (R Z7565 u88 88) u116 116),(R u79 Z792 79)⟩,⟨(R u38 Z1874 38),(R (R Z5359 u22 22) u86 86),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2850 127),Z6228,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3725,Z6990,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,Z7026,(R u1 Z12 1)⟩,⟨(R Z914 u90 90),(R (R Z4794 u22 22) u86 86),(R Z7595 u98 98),(R Z914 u90 90)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z5400 u22 22) u86 86),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u113 Z2940 113),(R Z6282 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z244,(R Z4048 u126 126),(R Z7135 u98 98),Z244⟩,⟨Z1189,(R (R (R (R Z4951 u22 22) u76 76) u86 86) u126 126),(R (R Z7739 u98 98) u99 99),Z1189⟩,⟨(R Z2187 u98 98),(R (R Z5571 u90 90) u126 126),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3165 127),Z6442,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z484,(R (R Z4286 u22 22) u86 86),Z7246,Z484⟩,⟨Z1390,(R (R Z5085 u22 22) u86 86),Z1390,Z1390⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z5943 u116 116),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3328,(R Z6594 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z715,Z4652,Z7432,Z715⟩,⟨(R (R Z1547 u86 86) u90 90),Z5294,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2658,Z6139,Z2658,Z2658⟩,⟨Z3575,(R Z6907 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,Z7052,(R u65 Z32 65)⟩,⟨Z965,(R Z4848 u126 126),(R Z7640 u116 116),Z965⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R (R Z5416 u22 22) u86 86) u126 126),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2983,(R Z6314 u99 99),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z315 15),(R Z4104 u76 76),(R Z7171 u116 116),(R u15 Z315 15)⟩,⟨Z1260,(R Z4980 u76 76),(R Z7768 u98 98),Z1260⟩,⟨(R u44 Z2252 44),Z5683,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3233 63),Z6486,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4310 u22 22) u86 86) u126 126),(R Z7269 u116 116),(R u79 Z551 79)⟩,⟨Z1407,Z5135,Z1407,Z1407⟩,⟨(R u49 Z2509 49),Z6054,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,Z6627,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),(R Z4692 u126 126),(R Z7501 u88 88),(R u79 Z742 79)⟩,⟨Z1617,(R (R Z5319 u22 22) u86 86),Z1617,Z1617⟩,⟨(R u113 Z2738 113),Z6174,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R Z6947 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R (R Z7092 u88 88) u116 116),(R u1 Z100 1)⟩,⟨(R u68 Z999 68),Z4898,(R Z7664 u116 116),(R u68 Z999 68)⟩,⟨Z2130,Z5488,Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R (R Z6363 u88 88) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4168,(R Z7204 u88 88),(R u104 Z383 104)⟩,⟨Z1298,(R Z5034 u76 76),Z7842,Z1298⟩,⟨Z2327,Z5750,Z2327,Z2327⟩,⟨(R u127 Z3256 127),Z6531,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4408 u90 90),(R (R Z7311 u88 88) u99 99),(R u79 Z646 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5200 u22 22) u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2534 113),Z6086,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,Z6695,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z760 15),(R Z4733 u76 76),(R (R Z7529 u88 88) u98 98),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z6204,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,⟨Z3672,(R Z6973 u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z4002,Z7110,(R (R u68 Z188 68) u76 76)⟩,⟨Z1075,(R Z4933 u76 76),(R Z7696 u98 98),Z1075⟩,⟨(R u44 Z2148 44),(R Z5519 u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3110,Z6402,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z449 65),Z4238,Z7225,(R u65 Z449 65)⟩,⟨Z1355,(R Z5052 u76 76),Z1355,Z1355⟩,⟨(R u38 Z2359 38),Z5850,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3273 63),(R (R Z6560 u98 98) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,Z4500,(R (R Z7353 u98 98) u99 99),Z694⟩,⟨Z1496,(R Z5227 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2550 49),Z6110,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,Z6888,Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4768 u22 22) u86 86),Z7570,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R (R Z5365 u22 22) u86 86),Z1911,Z1911⟩,⟨Z2860,Z6234,Z2860,Z2860⟩,⟨Z3735,(R Z6995 u98 98),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,Z7036,(R u65 Z20 65)⟩,⟨Z934,(R (R (R Z4798 u22 22) u86 86) u126 126),Z7606,Z934⟩,⟨(R Z1998 u40 40),(R (R Z5404 u22 22) u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2952 113),Z6288,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4060 u22 22) u76 76) u86 86),Z7146,(R Z268 u22 22)⟩,⟨Z1199,(R Z4960 u76 76),(R (R Z7745 u98 98) u116 116),Z1199⟩,⟨(R u44 Z2193 44),Z5591,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3184,Z6448,Z3184,Z3184⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4294 u22 22) u86 86),(R Z7251 u98 98),(R (R Z506 u76 76) u90 90)⟩,⟨Z1395,Z5090,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6034,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R Z6599 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z719,Z4664,(R (R Z7450 u98 98) u116 116),Z719⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),Z5299,(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R Z2670 u36 36),Z6148,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3582,Z6913,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R Z7065 u116 116),(R u1 Z41 1)⟩,⟨Z970,Z4857,(R Z7644 u98 98),Z970⟩,⟨Z2084,(R Z5420 u90 90),Z2084,Z2084⟩,⟨Z2990,Z6326,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z331 79),(R Z4112 u76 76),Z7176,(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z4988 u76 76),(R Z7786 u99 99),(R Z1285 u90 90)⟩,⟨(R u44 Z2261 44),Z5730,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3238 63),(R Z6494 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4344,(R Z7287 u116 116),(R Z562 u76 76)⟩,⟨Z1411,Z5168,Z1411,Z1411⟩,⟨(R u49 Z2515 49),Z6060,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,(R Z6662 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z746 79),Z4704,(R (R Z7509 u88 88) u116 116),(R u79 Z746 79)⟩,⟨Z1630,(R (R Z5323 u22 22) u86 86),Z1630,Z1630⟩,⟨(R u113 Z2745 113),Z6184,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,(R Z6955 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3883,Z7096,(R Z113 u4 4)⟩,⟨Z1023,(R (R (R Z4905 u22 22) u76 76) u86 86),Z7677,Z1023⟩,⟨Z2135,Z5499,Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R Z6370 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4180,(R Z7211 u88 88),(R u104 Z394 104)⟩,⟨Z1302,(R Z5038 u76 76),Z1302,Z1302⟩,⟨Z2338,Z5823,Z2338,Z2338⟩,⟨(R u127 Z3260 127),(R (R Z6536 u98 98) u99 99),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4444,(R Z7318 u88 88),(R u79 Z657 79)⟩,⟨Z1464,(R (R Z5204 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u113 Z2538 113),(R Z6091 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R Z6702 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z764 15),(R Z4738 u76 76),(R (R Z7543 u88 88) u116 116),(R u15 Z764 15)⟩,⟨(R Z1736 u36 36),(R (R Z5345 u22 22) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2826 63),Z6218,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R Z6979 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4022,Z7117,(R u1 Z206 1)⟩,⟨Z1142,(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z7709 u116 116),Z1142⟩,⟨(R u44 Z2152 44),(R Z5529 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6409 u98 98),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z459,(R (R Z4254 u22 22) u86 86),(R Z7229 u99 99),Z459⟩,⟨Z1366,(R (R Z5056 u76 76) u126 126),Z1366,Z1366⟩,⟨Z2364,Z5857,Z2364,Z2364⟩,⟨(R u127 Z3297 127),(R Z6566 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z702,Z4542,(R Z7360 u98 98),Z702⟩,⟨Z1501,(R Z5231 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2576 113),Z6118,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3547,(R Z6892 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4777,(R Z7578 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),(R (R Z5369 u22 22) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2880 u40 40),Z6244,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3741,(R Z7000 u98 98),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7041,(R u65 Z24 65)⟩,⟨Z941,Z4810,Z7622,Z941⟩,⟨(R u104 Z2007 104),(R (R Z5408 u22 22) u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),(R Z6294 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4072 u76 76),Z7151,(R Z295 u102 102)⟩,⟨(R Z1203 u22 22),(R (R Z4966 u76 76) u90 90),(R (R Z7756 u98 98) u116 116),(R Z1203 u22 22)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5605,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3197,(R Z6456 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4299 u22 22) u86 86),(R Z7256 u98 98),(R Z510 u90 90)⟩,⟨Z1399,(R Z5103 u90 90),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6040,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,Z6616,Z3395,Z3395⟩⟩,⟨⟨Z723,Z4676,(R Z7489 u88 88),Z723⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5307,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,(R Z6159 u116 116),Z2700,Z2700⟩,⟨Z3595,(R Z6918 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7081,(R u1 Z45 1)⟩,⟨Z975,Z4883,(R Z7650 u98 98),Z975⟩,⟨Z2107,Z5432,Z2107,Z2107⟩,⟨(R Z3012 u126 126),(R Z6350 u88 88),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4120 u76 76) u126 126),Z7184,(R u79 Z346 79)⟩,⟨Z1290,(R Z5005 u76 76),Z7806,Z1290⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5736,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3248 127),Z6503,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z586 u4 4),Z4364,(R Z7291 u116 116),(R Z586 u4 4)⟩,⟨Z1420,Z5183,Z1420,Z1420⟩,⟨(R u113 Z2526 113),(R Z6067 u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,Z6667,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z750 79),Z4714,(R Z7514 u88 88),(R u79 Z750 79)⟩,⟨(R Z1653 u88 88),(R (R (R Z5327 u22 22) u86 86) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u38 Z2761 38),Z6190,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3642,Z6959,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u76 76),Z7101,(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R (R Z4920 u76 76) u126 126),(R Z7686 u116 116),(R Z1048 u22 22)⟩,⟨(R u44 Z2139 44),Z5506,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3071,(R Z6386 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4188 u126 126),Z7215,(R u1 Z415 1)⟩,⟨Z1306,(R Z5042 u76 76),Z1306,Z1306⟩,⟨Z2347,Z5838,Z2347,Z2347⟩,⟨(R u63 Z3265 63),(R Z6545 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4458,Z7324,Z671⟩,⟨Z1478,(R Z5208 u90 90),Z1478,Z1478⟩,⟨(R u49 Z2542 49),Z6096,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,(R Z6707 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z768 15),(R Z4747 u76 76),(R Z7556 u88 88),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),(R (R Z5350 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2841 127),(R Z6223 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3699,(R Z6983 u99 99),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4030,(R Z7125 u116 116),(R u65 Z225 65)⟩,⟨Z1174,(R (R (R Z4941 u22 22) u76 76) u86 86),Z7728,Z1174⟩,⟨Z2156,(R Z5538 u90 90),Z2156,Z2156⟩,⟨(R u63 Z3125 63),(R Z6414 u99 99),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z472,(R (R Z4262 u22 22) u86 86),Z7236,Z472⟩,⟨Z1371,(R (R Z5075 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2375,(R Z5865 u126 126),Z2375,Z2375⟩,⟨(R Z3316 u126 126),(R Z6572 u99 99),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z706,(R Z4550 u126 126),(R Z7395 u116 116),Z706⟩,⟨Z1507,Z5240,Z1507,Z1507⟩,⟨(R u49 Z2597 49),Z6124,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3557,(R Z6898 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4784 u22 22) u86 86),(R Z7585 u116 116),(R Z885 u22 22)⟩,⟨(R u38 Z1931 38),(R (R Z5390 u22 22) u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6256 u98 98),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3760,(R Z7008 u99 99),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,Z7015,(R u1 Z5 1)⟩,⟨Z906,(R (R Z4791 u22 22) u86 86),(R Z7591 u98 98),Z906⟩,⟨(R u38 Z1942 38),(R (R Z5397 u22 22) u86 86),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2930 49),Z6272,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4042,(R Z7131 u98 98),(R u65 Z237 65)⟩,⟨Z1181,(R (R (R Z4948 u22 22) u76 76) u86 86),(R (R Z7733 u98 98) u99 99),Z1181⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z5565 u90 90) u126 126),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 Z3162 127),(R Z6438 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z481,(R (R Z4272 u22 22) u86 86),Z7242,Z481⟩,⟨Z1383,(R (R Z5082 u22 22) u86 86),Z1383,Z1383⟩,⟨(R Z2396 u102 102),(R Z5898 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3324,(R Z6588 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z711,Z4644,Z7412,Z711⟩,⟨Z1519,Z5265,Z1519,Z1519⟩,⟨(R u113 Z2635 113),(R Z6132 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3566,Z6904,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,Z7047,(R u65 Z29 65)⟩,⟨Z960,(R Z4819 u90 90),(R Z7631 u116 116),Z960⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5413 u22 22) u86 86),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2977,(R Z6310 u98 98),Z2977,Z2977⟩⟩,⟨⟨Z300,(R Z4096 u76 76),(R Z7167 u116 116),Z300⟩,⟨Z1239,(R (R Z4975 u76 76) u90 90),(R Z7765 u98 98),Z1239⟩,⟨(R u44 Z2246 44),Z5660,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3202,Z6480,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4306 u22 22) u86 86),(R Z7264 u99 99),(R u15 Z524 15)⟩,⟨Z1404,(R Z5112 u90 90),Z1404,Z1404⟩,⟨(R u104 Z2494 104),Z6050,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3417,Z6623,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),Z4685,(R (R Z7498 u88 88) u116 116),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5314 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),Z6168,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,Z6930,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7087 u88 88),(R u65 Z67 65)⟩,⟨Z985,Z4892,(R Z7659 u99 99),Z985⟩,⟨Z2113,Z5461,Z2113,Z2113⟩,⟨Z3018,(R Z6359 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z377 u40 40),Z4146,Z7200,(R Z377 u40 40)⟩,⟨Z1295,(R Z5010 u76 76),(R Z7816 u116 116),Z1295⟩,⟨Z2318,Z5745,Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R Z6522 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4402 u90 90),(R Z7308 u88 88),(R u15 Z632 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5195 u22 22) u86 86),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),Z6078,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z6690 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z757 79),Z4724,(R (R Z7523 u88 88) u98 98),(R u79 Z757 79)⟩,⟨Z1659,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1659,Z1659⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6199 u99 99),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3651,Z6970,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z3992,Z7107,(R u100 (R u68 Z180 68) 100)⟩,⟨(R Z1071 u86 86),(R Z4926 u76 76),(R Z7693 u98 98),(R Z1071 u86 86)⟩,⟨Z2145,(R Z5515 u90 90),Z2145,Z2145⟩,⟨(R u44 Z3091 44),(R Z6398 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4210,Z7221,(R u65 Z441 65)⟩,⟨Z1314,(R Z5049 u76 76),Z1314,Z1314⟩,⟨(R u38 Z2356 38),Z5847,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3270 63),(R Z6556 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z690,(R Z4468 u126 126),Z7341,Z690⟩,⟨Z1491,Z5220,Z1491,Z1491⟩,⟨(R u49 Z2547 49),Z6103,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3522,Z6884,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z794 79),Z4760,(R Z7566 u88 88),(R u79 Z794 79)⟩,⟨(R u38 Z1879 38),(R (R Z5360 u22 22) u86 86),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2852 127),Z6230,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3726,Z6991,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3793,(R Z7031 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4795 u22 22) u86 86),(R Z7596 u98 98),(R (R Z915 u86 86) u90 90)⟩,⟨Z1977,(R (R Z5401 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6283 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,(R Z4052 u76 76),(R Z7136 u98 98),Z247⟩,⟨Z1190,(R (R Z4952 u76 76) u90 90),(R (R Z7740 u98 98) u99 99),Z1190⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5572 u90 90),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u127 Z3166 127),Z6443,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z485,(R (R Z4288 u22 22) u86 86),Z7247,Z485⟩,⟨Z1392,(R (R Z5086 u22 22) u86 86),Z1392,Z1392⟩,⟨(R (R Z2400 u102 102) u126 126),Z6030,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3345,(R Z6595 u99 99),Z3345,Z3345⟩⟩,⟨⟨Z716,Z4654,Z7443,Z716⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),Z5295,(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨Z2665,Z6140,Z2665,Z2665⟩,⟨Z3577,(R Z6908 u99 99),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R Z7054 u88 88),(R u65 Z34 65)⟩,⟨Z966,Z4852,Z7641,Z966⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R (R Z5417 u22 22) u86 86) u126 126),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2984,(R Z6316 u99 99),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z318 15),(R Z4106 u76 76),Z7172,(R u15 Z318 15)⟩,⟨Z1274,(R Z4984 u76 76),(R (R Z7773 u99 99) u116 116),Z1274⟩,⟨(R u44 Z2254 44),Z5698,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3234 63),Z6488,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4312 u22 22) u86 86) u126 126),Z7270,(R u79 Z555 79)⟩,⟨Z1408,(R Z5137 u126 126),Z1408,Z1408⟩,⟨(R u49 Z2510 49),Z6056,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3433,Z6628,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z743 79),Z4696,(R (R Z7502 u88 88) u98 98),(R u79 Z743 79)⟩,⟨Z1627,(R (R Z5320 u22 22) u86 86),Z1627,Z1627⟩,⟨(R u113 Z2739 113),(R Z6177 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,(R Z6948 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R Z7093 u88 88),(R u1 Z101 1)⟩,⟨(R u68 Z1004 68),Z4899,Z7665,(R u68 Z1004 68)⟩,⟨Z2131,Z5490,Z2131,Z2131⟩,⟨(R u127 Z3045 127),(R (R Z6364 u88 88) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),Z4172,(R (R Z7205 u88 88) u98 98),(R u104 (R u68 Z386 68) 104)⟩,⟨Z1299,(R (R Z5035 u76 76) u126 126),(R Z7849 u116 116),Z1299⟩,⟨Z2328,(R Z5752 u126 126),Z2328,Z2328⟩,⟨(R u127 Z3257 127),Z6532,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4418 u90 90) u126 126),(R Z7312 u88 88),(R u79 Z647 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5201 u22 22) u86 86),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2535 113),Z6087,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,Z6696,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z761 15),(R Z4734 u76 76),(R (R Z7530 u88 88) u98 98),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,Z6210,Z2806,Z2806⟩,⟨Z3680,Z6974,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z194,Z4006,Z7112,Z194⟩,⟨Z1129,(R Z4934 u76 76),(R Z7697 u99 99),Z1129⟩,⟨(R u44 Z2149 44),(R Z5521 u90 90),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6404,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4240,Z7226,(R u65 Z450 65)⟩,⟨Z1362,(R (R Z5053 u76 76) u126 126),Z1362,Z1362⟩,⟨Z2360,Z5853,Z2360,Z2360⟩,⟨(R u63 Z3274 63),(R Z6562 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z695,Z4502,(R Z7354 u98 98),Z695⟩,⟨Z1497,(R Z5228 u90 90),Z1497,Z1497⟩,⟨(R u49 Z2551 49),(R Z6114 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,Z6889,Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4769,(R Z7575 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z5366 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2866,(R Z6238 u88 88),Z2866,Z2866⟩,⟨Z3737,(R Z6997 u98 98),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7037,(R u65 Z21 65)⟩,⟨Z935,(R Z4799 u90 90),(R Z7609 u116 116),Z935⟩,⟨(R Z2001 u40 40),(R (R Z5405 u22 22) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6290,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,(R Z4064 u76 76),Z7148,Z275⟩,⟨Z1200,(R Z4962 u76 76),(R Z7746 u98 98),Z1200⟩,⟨(R u44 Z2197 44),Z5601,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3194,Z6450,Z3194,Z3194⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4296 u22 22) u86 86),(R Z7253 u98 98),(R Z507 u76 76)⟩,⟨Z1396,Z5091,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6035,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,(R Z6600 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z720,Z4668,(R Z7465 u116 116),Z720⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),Z5300,(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R Z2671 u36 36),Z6155,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3589,(R Z6914 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,Z7066,(R u1 Z42 1)⟩,⟨Z971,Z4878,(R Z7646 u98 98),Z971⟩,⟨Z2096,(R Z5425 u90 90),Z2096,Z2096⟩,⟨Z2991,Z6336,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z334 79),(R Z4114 u76 76),Z7177,(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),(R Z4989 u76 76),(R (R Z7794 u99 99) u116 116),(R Z1286 u90 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5732,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3239 63),(R Z6495 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u44 Z569 44),Z4348,Z7288,(R u44 Z569 44)⟩,⟨Z1412,Z5175,Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R Z6062 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,(R Z6663 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z747 79),(R Z4708 u126 126),(R Z7510 u88 88),(R u79 Z747 79)⟩,⟨Z1631,(R (R Z5324 u22 22) u86 86),Z1631,Z1631⟩,⟨Z2753,Z6186,Z2753,Z2753⟩,⟨Z3637,(R (R Z6956 u88 88) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,(R Z7097 u98 98),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1044 u22 22),(R Z4914 u76 76),Z7683,(R Z1044 u22 22)⟩,⟨Z2136,(R Z5502 u126 126),Z2136,Z2136⟩,⟨(R u127 Z3056 127),(R Z6372 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u68 Z397 68) 104),Z4182,(R (R Z7212 u88 88) u116 116),(R u104 (R u68 Z397 68) 104)⟩,⟨Z1303,(R Z5039 u76 76),Z1303,Z1303⟩,⟨Z2343,(R Z5827 u126 126),Z2343,Z2343⟩,⟨(R u127 Z3261 127),(R Z6538 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4448,(R Z7319 u88 88),(R u79 Z658 79)⟩,⟨Z1469,(R (R Z5205 u22 22) u86 86),Z1469,Z1469⟩,⟨(R u113 Z2539 113),(R Z6092 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3498,(R Z6703 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z765 15),(R Z4740 u76 76),(R Z7544 u88 88),(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),(R (R Z5346 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2834 127),Z6219,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,Z6980,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4024,(R Z7118 u98 98),(R u1 Z211 1)⟩,⟨Z1154,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z7710,Z1154⟩,⟨Z2153,(R (R Z5531 u90 90) u126 126),Z2153,Z2153⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6410 u98 98),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z460,(R (R Z4256 u22 22) u86 86),Z7230,Z460⟩,⟨Z1367,(R (R Z5057 u22 22) u86 86),Z1367,Z1367⟩,⟨(R u38 Z2365 38),Z5858,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3298 127),(R Z6567 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z703,Z4543,(R Z7361 u98 98),Z703⟩,⟨Z1503,(R Z5232 u90 90),Z1503,Z1503⟩,⟨(R (R Z2593 u98 98) u116 116),Z6120,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3551,Z6893,Z3551,Z3551⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4780,Z7580,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R (R Z5370 u22 22) u86 86),Z1923,Z1923⟩,⟨(R Z2883 u40 40),Z6246,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3756,(R Z7001 u99 99),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,Z7042,(R u65 Z25 65)⟩,⟨Z948,Z4811,(R Z7627 u116 116),Z948⟩,⟨(R u104 Z2013 104),(R (R Z5409 u22 22) u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2961,(R Z6296 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4076 u76 76),Z7159,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1204 u22 22),(R (R Z4967 u76 76) u90 90),(R Z7757 u98 98),(R Z1204 u22 22)⟩,⟨(R Z2238 u108 108),Z5606,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3198,(R Z6458 u99 99),Z3198,Z3198⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4300 u22 22) u86 86),(R Z7257 u99 99),(R (R Z511 u76 76) u90 90)⟩,⟨Z1400,(R Z5104 u90 90),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6042,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,(R Z6618 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z726 15),Z4678,(R Z7490 u88 88),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5308,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6160 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,Z6919,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,(R Z7082 u88 88),(R u68 (R u65 Z62 65) 68)⟩,⟨Z977,Z4886,(R Z7651 u98 98),Z977⟩,⟨Z2108,Z5443,Z2108,Z2108⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z6352 u88 88),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z349,(R (R Z4126 u22 22) u86 86),(R Z7185 u116 116),Z349⟩,⟨Z1291,(R Z5006 u76 76),Z7807,Z1291⟩,⟨Z2295,(R Z5737 u126 126),Z2295,Z2295⟩,⟨(R u127 Z3249 127),Z6504,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R Z4368 u126 126),Z7292,Z618⟩,⟨Z1425,(R Z5186 u126 126),Z1425,Z1425⟩,⟨(R u113 Z2527 113),(R Z6068 u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,Z6668,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),Z4716,(R Z7518 u88 88),(R u79 Z751 79)⟩,⟨(R Z1654 u88 88),(R (R (R Z5328 u22 22) u86 86) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u38 Z2767 38),Z6192,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3644,Z6960,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3978,Z7103,(R u68 Z173 68)⟩,⟨Z1063,(R (R (R Z4921 u22 22) u76 76) u86 86),Z7687,Z1063⟩,⟨(R u44 Z2140 44),(R Z5507 u126 126),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3085 44),(R Z6388 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4190 u22 22) u86 86),Z7216,(R u1 Z426 1)⟩,⟨Z1307,(R Z5043 u76 76),Z1307,Z1307⟩,⟨Z2348,Z5839,Z2348,Z2348⟩,⟨(R u63 Z3266 63),(R Z6546 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z679,Z4460,(R Z7329 u116 116),Z679⟩,⟨Z1479,Z5211,Z1479,Z1479⟩,⟨(R u49 Z2543 49),Z6098,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3506,(R Z6708 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z786 79),(R Z4748 u76 76),(R Z7562 u88 88),(R u79 Z786 79)⟩,⟨Z1791,(R (R Z5352 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u127 Z2846 127),(R Z6224 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3703,Z6986,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,Z7126,(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z4944 u22 22) u76 76) u86 86),Z7729,(R Z1176 u88 88)⟩,⟨Z2168,(R Z5539 u90 90),Z2168,Z2168⟩,⟨(R u63 Z3126 63),(R Z6416 u99 99),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z475,(R (R Z4264 u22 22) u86 86),Z7237,Z475⟩,⟨Z1375,(R (R Z5076 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2378,(R Z5868 u126 126),Z2378,Z2378⟩,⟨Z3317,(R Z6578 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z707,Z4622,Z7397,Z707⟩,⟨Z1510,Z5245,Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6126,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3559,Z6899,Z3559,Z3559⟩⟩,⟨⟨(R Z886 u22 22),(R (R (R Z4785 u22 22) u86 86) u90 90),Z7586,(R Z886 u22 22)⟩,⟨(R u38 Z1932 38),(R (R Z5391 u22 22) u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2912,(R Z6260 u99 99),Z2912,Z2912⟩,⟨Z3761,Z7010,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R Z7024 u116 116),(R u1 Z8 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4792 u22 22) u86 86),(R Z7593 u98 98),(R (R Z911 u86 86) u90 90)⟩,⟨(R u38 Z1943 38),(R (R Z5398 u22 22) u86 86),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2932 49),Z6278,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4044,(R Z7133 u98 98),(R u65 Z238 65)⟩,⟨Z1187,(R (R (R Z4949 u22 22) u76 76) u86 86),(R (R Z7735 u98 98) u99 99),Z1187⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5568 u90 90),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u127 Z3163 127),(R Z6439 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z482,(R (R Z4282 u22 22) u86 86),Z7244,Z482⟩,⟨Z1388,(R (R Z5083 u22 22) u86 86),Z1388,Z1388⟩,⟨(R Z2397 u126 126),Z5906,(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3325,(R (R Z6591 u99 99) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z712,(R Z4646 u126 126),(R Z7413 u98 98),Z712⟩,⟨(R Z1525 u22 22),Z5266,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6135 u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3572,Z6905,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R Z7050 u116 116),(R u65 Z30 65)⟩,⟨Z961,(R Z4823 u90 90),Z7632,Z961⟩,⟨(R u104 Z2065 104),(R (R (R Z5414 u22 22) u86 86) u126 126),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2978,(R Z6311 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),(R Z4098 u76 76),Z7168,(R u15 Z308 15)⟩,⟨Z1242,(R (R Z4976 u76 76) u90 90),(R (R Z7766 u98 98) u116 116),Z1242⟩,⟨(R u44 Z2248 44),Z5661,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3203,(R Z6482 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4307 u22 22) u86 86),Z7266,(R u15 Z531 15)⟩,⟨Z1405,(R (R Z5114 u90 90) u126 126),Z1405,Z1405⟩,⟨(R u104 Z2495 104),Z6051,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3418,Z6624,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z737 15),Z4686,(R Z7499 u88 88),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5315 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2732 113),Z6170,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R Z6943 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R Z7089 u88 88),(R u65 Z69 65)⟩,⟨Z988,Z4894,Z7661,Z988⟩,⟨Z2116,Z5462,Z2116,Z2116⟩,⟨(R u63 Z3024 63),(R Z6360 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z378 u4 4) u40 40),Z4160,(R Z7202 u88 88),(R (R Z378 u4 4) u40 40)⟩,⟨Z1296,(R (R Z5011 u76 76) u126 126),Z7817,Z1296⟩,⟨Z2319,Z5747,Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R Z6524 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4404 u90 90),(R Z7309 u88 88),(R u15 Z634 15)⟩,⟨(R Z1442 u90 90),(R (R Z5196 u22 22) u86 86),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2532 113),Z6079,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,(R Z6691 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z758,(R Z4730 u126 126),(R (R Z7527 u88 88) u98 98),Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z6200 u99 99),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,⟨Z3661,Z6971,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),(R Z3994 u90 90),(R Z7108 u98 98),(R u100 (R u68 Z183 68) 100)⟩,⟨(R Z1072 u86 86),(R Z4930 u76 76),(R (R Z7694 u98 98) u116 116),(R Z1072 u86 86)⟩,⟨Z2146,(R Z5517 u90 90),Z2146,Z2146⟩,⟨Z3093,(R Z6399 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),Z4230,Z7223,(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5050 u76 76) u126 126),Z1341,Z1341⟩,⟨(R u38 Z2357 38),Z5848,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3271 63),(R (R Z6558 u98 98) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z692,Z4488,(R Z7343 u98 98),Z692⟩,⟨Z1494,(R Z5222 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2548 49),Z6104,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3524,Z6885,Z3524,Z3524⟩⟩,⟨⟨(R Z810 u76 76),Z4764,Z7567,(R Z810 u76 76)⟩,⟨Z1886,(R (R Z5361 u22 22) u86 86),Z1886,Z1886⟩,⟨Z2855,Z6231,Z2855,Z2855⟩,⟨Z3729,(R (R Z6992 u98 98) u99 99),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,Z7032,(R u1 Z18 1)⟩,⟨Z917,(R (R Z4796 u22 22) u86 86),(R Z7597 u99 99),Z917⟩,⟨Z1989,(R (R (R Z5402 u22 22) u86 86) u126 126),Z1989,Z1989⟩,⟨(R u113 Z2946 113),(R Z6284 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4054 u76 76),(R Z7137 u99 99),(R u38 Z260 38)⟩,⟨Z1191,(R Z4953 u76 76),(R Z7742 u98 98),Z1191⟩,⟨Z2189,(R Z5573 u90 90),Z2189,Z2189⟩,⟨(R Z3175 u126 126),Z6444,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z492,(R (R Z4290 u22 22) u86 86),(R (R Z7248 u98 98) u99 99),Z492⟩,⟨Z1393,(R (R (R Z5087 u22 22) u86 86) u126 126),Z1393,Z1393⟩,⟨Z2401,Z6031,Z2401,Z2401⟩,⟨Z3372,(R Z6596 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z717,Z4656,(R (R Z7444 u98 98) u99 99),Z717⟩,⟨(R (R Z1549 u90 90) u126 126),Z5296,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R Z2668 u36 36),Z6146,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3578,Z6909,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z7055,Z35⟩,⟨Z967,Z4855,Z7642,Z967⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5418 u90 90),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2986,Z6319,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z320 15),(R Z4108 u76 76),(R Z7174 u88 88),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z4985 u76 76),(R Z7774 u99 99),(R Z1282 u90 90)⟩,⟨(R u44 Z2255 44),(R Z5704 u126 126),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3235 63),Z6490,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4320,Z7271,(R u79 Z556 79)⟩,⟨Z1409,Z5145,Z1409,Z1409⟩,⟨(R u49 Z2511 49),Z6058,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,Z6659,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z744 79),Z4698,(R Z7504 u88 88),(R u79 Z744 79)⟩,⟨Z1628,(R (R Z5321 u22 22) u86 86),Z1628,Z1628⟩,⟨(R u113 Z2743 113),(R Z6178 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R (R Z6949 u88 88) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R Z7094 u88 88),(R u1 Z103 1)⟩,⟨(R u68 Z1010 68),Z4901,Z7674,(R u68 Z1010 68)⟩,⟨Z2133,Z5495,Z2133,Z2133⟩,⟨(R u127 Z3049 127),(R (R Z6367 u88 88) u99 99),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u68 Z390 68),Z4176,(R (R Z7206 u88 88) u99 99),(R u68 Z390 68)⟩,⟨Z1300,(R Z5036 u76 76),Z7851,Z1300⟩,⟨Z2329,Z5819,Z2329,Z2329⟩,⟨(R u127 Z3258 127),(R (R Z6534 u98 98) u99 99),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4420 u90 90) u126 126),(R Z7316 u88 88),(R u79 Z648 79)⟩,⟨Z1447,(R (R Z5202 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u113 Z2536 113),Z6088,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,Z6699,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4735 u22 22) u76 76) u86 86),(R (R (R Z7536 u88 88) u99 99) u116 116),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z5339 u22 22) u86 86) u90 90) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),Z6211,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3682,Z6976,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4018,(R Z7115 u116 116),(R u1 Z200 1)⟩,⟨Z1130,(R Z4935 u76 76),Z7706,Z1130⟩,⟨(R u44 Z2150 44),(R Z5525 u90 90),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3119 u116 116),Z6406,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4242,Z7227,(R u65 Z452 65)⟩,⟨Z1363,(R Z5054 u76 76),Z1363,Z1363⟩,⟨(R u38 Z2362 38),Z5854,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3295 127),(R Z6563 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z696,Z4506,(R Z7358 u98 98),Z696⟩,⟨Z1499,(R Z5229 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2572 113),(R Z6115 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3545,Z6890,Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4770 u90 90),Z7576,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z5367 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2870,(R Z6240 u88 88),Z2870,Z2870⟩,⟨Z3738,(R (R Z6998 u98 98) u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R Z7039 u88 88),(R u65 Z22 65)⟩,⟨Z939,Z4802,Z7610,Z939⟩,⟨(R Z2002 u40 40),(R (R Z5406 u22 22) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6291,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z284,(R (R Z4066 u76 76) u90 90),(R Z7149 u116 116),Z284⟩,⟨Z1201,(R Z4963 u76 76),(R Z7747 u98 98),Z1201⟩,⟨(R u44 Z2198 44),Z5602,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3195,Z6452,Z3195,Z3195⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4297 u22 22) u86 86),(R (R Z7254 u98 98) u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1397,Z5094,Z1397,Z1397⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6036,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,Z6608,Z3392,Z3392⟩⟩,⟨⟨Z721,(R Z4670 u126 126),(R Z7486 u116 116),Z721⟩,⟨Z1553,Z5301,Z1553,Z1553⟩,⟨(R Z2672 u36 36),Z6156,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3591,Z6915,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,Z7067,(R u1 Z43 1)⟩,⟨Z972,Z4879,(R Z7648 u98 98),Z972⟩,⟨Z2104,(R Z5428 u90 90),Z2104,Z2104⟩,⟨Z2994,(R Z6338 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z340 79),(R Z4116 u76 76),(R Z7178 u98 98),(R u79 Z340 79)⟩,⟨Z1287,(R Z4991 u76 76),(R Z7796 u99 99),Z1287⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5734,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3244 63),(R Z6496 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u44 Z578 44),Z4352,Z7289,(R u44 Z578 44)⟩,⟨Z1413,(R Z5177 u126 126),Z1413,Z1413⟩,⟨(R u49 Z2524 49),(R Z6063 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z6664 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z748 79),Z4710,(R Z7511 u88 88),(R u79 Z748 79)⟩,⟨Z1644,(R (R Z5325 u22 22) u86 86),Z1644,Z1644⟩,⟨Z2755,Z6187,Z2755,Z2755⟩,⟨Z3639,(R Z6957 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3886,(R Z7098 u99 99),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1045 u22 22),(R Z4916 u76 76),Z7684,(R Z1045 u22 22)⟩,⟨(R u44 Z2137 44),Z5503,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3061 127),(R Z6378 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4184,(R Z7213 u88 88),Z406⟩,⟨Z1304,(R Z5040 u76 76),Z1304,Z1304⟩,⟨Z2344,Z5828,Z2344,Z2344⟩,⟨(R u127 Z3262 127),(R Z6539 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,Z7321,(R u79 Z659 79)⟩,⟨Z1470,(R (R Z5206 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u113 Z2540 113),Z6094,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3500,(R Z6704 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z766 15),(R Z4743 u76 76),(R Z7545 u88 88),(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),(R (R Z5348 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2837 127),Z6220,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3688,Z6981,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4026,(R Z7119 u99 99),(R u1 Z213 1)⟩,⟨Z1168,(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z7720 u116 116),Z1168⟩,⟨Z2154,(R Z5535 u90 90),Z2154,Z2154⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6411 u98 98),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z465,(R (R (R Z4258 u22 22) u86 86) u90 90),Z7234,Z465⟩,⟨Z1369,(R (R Z5073 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2367,Z5860,Z2367,Z2367⟩,⟨(R u127 Z3299 127),(R Z6568 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z704,Z4546,(R Z7368 u99 99),Z704⟩,⟨Z1504,(R (R Z5234 u90 90) u126 126),Z1504,Z1504⟩,⟨Z2594,Z6122,Z2594,Z2594⟩,⟨Z3553,Z6895,Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4781,Z7582,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1929 38),(R (R Z5371 u22 22) u86 86),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u104 Z2888 104),Z6250,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3758,(R (R Z7006 u99 99) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7043 u98 98),(R u65 Z26 65)⟩,⟨Z949,(R Z4813 u90 90),Z7628,Z949⟩,⟨(R Z2029 u99 99),(R (R Z5410 u22 22) u86 86),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2965,Z6298,Z2965,Z2965⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4078 u76 76),(R Z7160 u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1205 u22 22),(R (R Z4968 u76 76) u90 90),(R Z7758 u98 98),(R Z1205 u22 22)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5607 u126 126),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3199,(R Z6460 u99 99),Z3199,Z3199⟩⟩,⟨⟨Z512,(R (R Z4302 u22 22) u86 86),(R Z7259 u99 99),Z512⟩,⟨Z1401,(R Z5107 u90 90),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6043,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3399,(R Z6619 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z727 15),Z4680,(R (R Z7491 u88 88) u98 98),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5309 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),Z6163,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,Z6920,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R Z7083 u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨Z979,(R Z4888 u126 126),(R Z7652 u99 99),Z979⟩,⟨Z2109,(R Z5453 u126 126),Z2109,Z2109⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z6354 u88 88),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨Z353,(R Z4134 u90 90),Z7186,Z353⟩,⟨Z1292,(R Z5007 u76 76),(R Z7812 u116 116),Z1292⟩,⟨Z2300,Z5739,Z2300,Z2300⟩,⟨(R u127 Z3250 127),Z6512,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4396 u90 90),(R Z7293 u88 88),(R u15 Z621 15)⟩,⟨Z1427,Z5188,Z1427,Z1427⟩,⟨(R u113 Z2528 113),Z6070,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,Z6670,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z752 79),(R Z4718 u126 126),(R (R Z7519 u88 88) u116 116),(R u79 Z752 79)⟩,⟨Z1655,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1655,Z1655⟩,⟨(R Z2775 u22 22),(R Z6194 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3645,(R Z6961 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z3980,(R Z7104 u116 116),(R u100 (R u68 Z174 68) 100)⟩,⟨Z1064,(R Z4922 u76 76),(R (R Z7688 u98 98) u99 99),Z1064⟩,⟨Z2141,(R Z5509 u90 90),Z2141,Z2141⟩,⟨Z3086,(R (R Z6390 u88 88) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4192 u22 22) u86 86),(R Z7217 u98 98),(R u65 Z434 65)⟩,⟨Z1308,(R Z5044 u76 76),Z1308,Z1308⟩,⟨(R u38 Z2350 38),Z5840,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3267 63),(R Z6548 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z680,Z4462,Z7331,Z680⟩,⟨Z1480,Z5215,Z1480,Z1480⟩,⟨(R u49 Z2544 49),Z6099,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,Z6710,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z787 79),(R Z4749 u76 76),(R Z7563 u88 88),(R u79 Z787 79)⟩,⟨Z1871,(R (R Z5355 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6226,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3704,Z6988,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,Z7127,(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z4945 u22 22) u76 76) u86 86),(R Z7730 u116 116),(R Z1177 u88 88)⟩,⟨Z2169,(R Z5540 u90 90),Z2169,Z2169⟩,⟨(R u63 Z3127 63),Z6419,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z476,(R (R Z4266 u22 22) u86 86),(R Z7238 u98 98),Z476⟩,⟨Z1376,(R (R Z5077 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2381,Z5869,Z2381,Z2381⟩,⟨Z3318,(R Z6579 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z708,Z4624,(R Z7400 u88 88),Z708⟩,⟨Z1512,Z5261,Z1512,Z1512⟩,⟨(R u49 Z2608 49),Z6128,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3560,Z6900,Z3560,Z3560⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4786 u22 22) u86 86),Z7587,(R Z887 u22 22)⟩,⟨(R u38 Z1933 38),(R (R Z5393 u22 22) u86 86),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2914 49),Z6262,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3762,Z7012,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34149 ok34149)
