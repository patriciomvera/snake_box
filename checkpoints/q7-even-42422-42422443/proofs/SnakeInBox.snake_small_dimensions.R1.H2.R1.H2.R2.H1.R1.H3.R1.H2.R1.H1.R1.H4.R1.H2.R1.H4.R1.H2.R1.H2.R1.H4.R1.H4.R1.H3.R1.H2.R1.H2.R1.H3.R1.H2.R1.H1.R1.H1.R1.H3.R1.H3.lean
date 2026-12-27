import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s32206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 111055640952868) (lf 57349)) (node (lf 30239724216359) (lf 6198808649475800924176) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503909063) (lf 1008923970718318676) (lf 15503909063) (lf 15503909063)) (node (lf 15638257833) (lf 7748299118475156291592) (lf 15638257833) (lf 15638257833))) (node (node (lf 11342520455) (lf 3375481) (lf 93462515286058) (lf 11342520455)) (node (lf 3288637453) (lf 85767544340504) (lf 3288637453) (lf 3288637453)) (node (lf 1513262256791076880) (lf 1004393986301149204) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8389599349) (lf 828739301008506892) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094675) (lf 837759151358033948) (lf 1098987168514752560) (lf 10403094675)) (node (lf 7852236837) (lf 7084369465202851627036) (lf 7852236837) (lf 7852236837)) (node (lf 15101272279) (lf 122606687060006) (lf 15101272279) (lf 15101272279)) (node (lf 16980598971) (lf 882786895388770324) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 981886984287633466) (lf 1099008059235991612) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 7600923345159537033262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 1004421477313478724) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105569) (lf 8117513229723985657876) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335435) (lf 3244363) (lf 129749620490276) (lf 1335435)) (node (lf 31338833174565) (lf 8043537100045640073232) (lf 31338833174565) (lf 31338833174565)) (node (lf 127556637982856) (lf 127556167467103) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906726091) (lf 1044909887320260616) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3383707) (lf 93463857561642) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 1008901980485435416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 1004413777510744084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 8560036924712169029644) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771907383428) (lf 878297596123529256) (lf 1098997064119550000) (lf 85771907383428)) (node (lf 101717107859607) (lf 9150512887853136592924) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 12818284592) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852565098911132447113276) (lf 765693304540315668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 270363) (lf 1135012670153392192) (lf 1098987168514834502) (lf 270363)) (node (lf 68723839311901) (lf 9298167915131978907694) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 945866978798223434) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 91264834125860) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 909818389160394790) (lf 9463472261)) (node (lf 57728186064937) (lf 8264979093723850162192) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634058124478159274122) (lf 990866691188293640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958123) (lf 990866690986606600) (lf 1958123) (lf 1958123))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 1098976173398310960) (lf 5301985295)) (node (lf 4362477585) (lf 1135012667535654936) (lf 4362477585) (lf 4362477585)) (node (lf 64327403610133) (lf 122607492284452) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950812216) (lf 990868890009862156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 963870385950048390) (lf 837765199141748782) (lf 972875381953134642) (lf 963870385950048390)) (node (lf 66524279136297) (lf 7084369471799921393704) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839366271999406669852) (lf 972882534818578482) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007711) (lf 1098959680723877908) (lf 1007711) (lf 1007711))) (node (node (lf 1237135) (lf 136350381572180) (lf 9003002015344788996178) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 8265069188806141919290) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906709733) (lf 990907373118521426) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 972870983906312228) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 1044926379994873894) (lf 13355786375)) (node (lf 837765199679471754) (lf 1116971880478834704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1004410478438940684) (lf 1695823) (lf 1695823)) (node (lf 17181802728) (lf 7748515291257270468616) (lf 17181802728) (lf 17181802728))) (node (node (lf 44533509398537) (lf 10939432984) (lf 118753161871408) (lf 44533509398537)) (node (lf 3825623077) (lf 1117015860944044056) (lf 3825623077) (lf 3825623077)) (node (lf 8191327264458147414166) (lf 118760074313764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 1044912086343712780) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361547) (lf 878307492667850806) (lf 108857020432444) (lf 10537361547)) (node (lf 105565532897448) (lf 9150512894450206359592) (lf 105565532897448) (lf 105565532897448)) (node (lf 778327) (lf 14965932092) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 7748515297854340235284) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 1135030264486920288) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 9298167925027583557696) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1099008059235991647) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 129749620228132) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 120952453562404) (lf 90119)) (node (lf 127005338443943) (lf 7084252365015470014480) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564253893) (lf 1117015860944044116) (lf 14564253893) (lf 14564253893)) (node (lf 2040041) (lf 747672307484622856) (lf 2040041) (lf 2040041))) (node (node (lf 11342585993) (lf 3506553) (lf 93463857463338) (lf 11342585993)) (node (lf 7315267597) (lf 837761893560287256) (lf 7315267597) (lf 7315267597)) (node (lf 1728595) (lf 1004400583371014164) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 909804095509135372) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 927831143905607708) (lf 1098989367538040880) (lf 14161207443)) (node (lf 11363716799950966112276) (lf 8264979100320919928860) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 136354476007638) (lf 105014769451050) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846250171) (lf 990873288056274964) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 1116999922454822970) (lf 9002920942854914785348) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 9150449847353957941294) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 1098986069003329604) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 9002983966861419020308) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 1044953867785797668) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 7084333429808762830864) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328519692063694914) (lf 74773166325768) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 6789149491433807593480) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 1062942977796046890) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 927841584031383576) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369429) (lf 972882532805312532) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 7231889365801174908940) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 927848736896958504) (lf 1099005860212703280) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 1134992876326518812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 120952655151152) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 9002776801278559600660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778267) (lf 963883583041880142) (lf 8117513259410799607882) (lf 778267)) (node (lf 8389107741) (lf 8265006136212335362102) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 990902975072010314) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 1044926379994693668) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 1044926379994775590) (lf 13221601413)) (node (lf 128105521160359) (lf 7896071233846752313360) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906611403) (lf 860268902083624972) (lf 15906611403) (lf 15906611403)) (node (lf 16040943823) (lf 6789203534629336137736) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 1116982327450206224) (lf 909828284765110320) (lf 11745222795)) (node (lf 3959873587) (lf 1008919572671741976) (lf 3959873587) (lf 3959873587)) (node (lf 64327135043605) (lf 12818284580) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554793) (lf 801717703512834060) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 48932092846089) (lf 95663149309998) (lf 9003056040948131495986) (lf 48932092846089)) (node (lf 8120705081) (lf 837761895305265192) (lf 8120705081) (lf 8120705081)) (node (lf 123709890977949) (lf 882806688410271800) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 7969795161945964691476) (lf 2105591) (lf 2105591))) (node (node (lf 1826959) (lf 1008923975214694486) (lf 1826959) (lf 1826959)) (node (lf 140750441922744) (lf 8043708263219759530048) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 1098993765584617535) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 1098971775351734308) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 8560172046994641551398) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 9150548910053085855760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028197556295) (lf 1004418175020449804) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 1044909887320621064) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849055752) (lf 119859854393368) (lf 134148203708464) (lf 82209907429036952849055752)) (node (lf 4094058517) (lf 7084306414808068325404) (lf 4094058517) (lf 4094058517)) (node (lf 1777753) (lf 120952655151140) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 972854491232206860) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698111123) (lf 981891933365026870) (lf 1098987168514752572) (lf 14698111123)) (node (lf 1116998273120780456) (lf 1134999473396285480) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827031) (lf 120952655151164) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 8707745989688981749780) (lf 8658067553) (lf 8658067553))) (node (node (lf 12953329809) (lf 756683904919994384) (lf 12953329809) (lf 12953329809)) (node (lf 11953940565910645915652) (lf 1117005965339295822) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 6789032397843495747592) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 891810587452260388) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1044942872669356068) (lf 1138821)) (node (lf 127005338427527) (lf 9150287701274697891856) (lf 127005338427527) (lf 127005338427527)) (node (lf 14564253833) (lf 9298140915524447191126) (lf 14564253833) (lf 14564253833)) (node (lf 1925227) (lf 828737101985251336) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3375485) (lf 1062942977795948586) (lf 5033271307)) (node (lf 7315365901) (lf 963862685005709336) (lf 7315365901) (lf 7315365901)) (node (lf 133605361377491) (lf 105013293056020) (lf 133605361377491) (lf 133605361377491)) (node (lf 138555110105330) (lf 990868890009763852) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 7748434236364146507923) (lf 981874339434151964) (lf 127550328799280) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 8043645193033766928412) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 909820589593149482) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 6567788569145960087572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682645) (lf 927848738507571264) (lf 8117513256112264724548) (lf 121506840682645)) (node (lf 4094124061) (lf 9150512897748741242926) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 1004418178912763974) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 9003074038853966594068) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 1062970465587003428) (lf 2483101701)) (node (lf 57727112241161) (lf 9150368766067990708240) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 122604673794056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 765686707470549000) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321394720901) (lf 878287698908119056) (lf 9003001993354556440618) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 864793387331960856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 1044916484390510612) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 9002776796880513089548) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 1008898686447255592) (lf 9002839868166017318962) (lf 5838675991)) (node (lf 4362543159) (lf 9298140883638609985564) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605909) (lf 129749620613168) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975708) (lf 882786895388868628) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319063) (lf 1117005970372755534) (lf 972892974139195472) (lf 1319063)) (node (lf 516143) (lf 8265105215404137693238) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1098989367538040895) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 801734195516096548) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 828753594928267302) (lf 1006706695)) (node (lf 127555698237606) (lf 9298023783451228373008) (lf 127555698237606) (lf 127555698237606)) (node (lf 14832672909) (lf 122604942032908) (lf 14832672909) (lf 14832672909)) (node (lf 16040714415) (lf 9002839845076273135624) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 107212852920344) (lf 1044936275599491120) (lf 13892968591)) (node (lf 133602945163411) (lf 123151745450008) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215151174) (lf 107758515421220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456441) (lf 8560117989505461846028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84628054252200188107210760) (lf 981891932828155950) (lf 972878680488017976) (lf 84628054252200188107210760)) (node (lf 35737953443865) (lf 864783493069537320) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980386013) (lf 1044936275599810616) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 909808493555843092) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 1008926174237950042) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 1008911876090396736) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1062968266563772504) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 107756703318052) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 1044926379995037734) (lf 22541666230281)) (node (lf 7315267627) (lf 9150593946049359642640) (lf 7315267627) (lf 7315267627)) (node (lf 131405532684431) (lf 1044912086343999500) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 666609714691473420) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 138549404860440) (lf 972885277557686320) (lf 720655664502898824)) (node (lf 7852154901) (lf 9297915703657241051164) (lf 7852154901) (lf 7852154901)) (node (lf 66526963769431) (lf 129755190755364) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854496202495295672) (lf 8117540246923703418892) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8043618171440365453450) (lf 1135014320695902262) (lf 129749620490300) (lf 8043618171440365453450)) (node (lf 94905178124558541550665770) (lf 9150566937645734903848) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106390194929471084095537232) (lf 134155384815676) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657838145) (lf 7748542319452104507412) (lf 8657838145) (lf 8657838145))) (node (node (lf 319523) (lf 864770297587499024) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 9150548944137946316878) (lf 1630279) (lf 1630279)) (node (lf 1621353597059760168) (lf 8559919828922833928200) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3473723) (lf 1098976173398310948) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1044946171204288548) (lf 1138823)) (node (lf 8486322021408760414342) (lf 7084306408210998558736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15637979273) (lf 9298167939321234718810) (lf 15637979273) (lf 15637979273)) (node (lf 8255266891) (lf 74772159692808) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403029131) (lf 3473789) (lf 7969822195638356869162) (lf 10403029131)) (node (lf 26941189349415) (lf 837765192095219736) (lf 26941189349415) (lf 26941189349415)) (node (lf 1089990970954113218) (lf 1004410478975811604) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 6272640659568023879692) (lf 2023543) (lf 2023543))) (node (node (lf 1677893637) (lf 1116999920441557020) (lf 1098993765584617520) (lf 1677893637)) (node (lf 93696104730989123407855638) (lf 927827290783072284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 1062942977796333610) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 7969741118750436147220) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084564) (lf 981891934036115520) (lf 8707908145663846449220) (lf 990879889489084564)) (node (lf 4362575901) (lf 1135002771931168814) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 1044943972181205062) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 828753594659684388) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 765703200144965670) (lf 4630618117)) (node (lf 31338833158153) (lf 8264961079325340647440) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772377291) (lf 945830694914506760) (lf 15772377291) (lf 15772377291)) (node (lf 1941733) (lf 891787497708060680) (lf 1941733) (lf 1941733))) (node (node (lf 702640716170477700) (lf 837759150552727568) (lf 97861903990832) (lf 702640716170477700)) (node (lf 3288719377) (lf 105558753935384) (lf 3288719377) (lf 3288719377)) (node (lf 64327672078421) (lf 122606686879780) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528305946681) (lf 891789696731316236) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642899) (lf 1134999476013858856) (lf 1098976173398392882) (lf 14429642899)) (node (lf 35737953558569) (lf 783718699776720936) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767837) (lf 1004403883919212594) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 972858889278455828) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 119857706909780) (lf 1098997064119550032) (lf 1269911)) (node (lf 1564847) (lf 864793388674187322) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 122610042732624) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 891806189405683748) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 909818389160493094) (lf 4765048839)) (node (lf 1400875) (lf 9150512881256066826256) (lf 1400875) (lf 1400875)) (node (lf 120959836651660) (lf 1004403881369075724) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753462198504) (lf 990866690986704904) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 26939175854089) (lf 107214597963800) (lf 108856349261872) (lf 26939175854089)) (node (lf 1089971177395601554) (lf 1008923970718318616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441649815) (lf 111057050353700) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283577) (lf 909804095509331980) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107144219) (lf 1135002774548742190) (lf 1044942872669356092) (lf 6107144219)) (node (lf 106115288719529) (lf 9298023796645367906344) (lf 106115288719529) (lf 106115288719529)) (node (lf 1135030266232520860) (lf 122608700391484) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 1062930883168141332) (lf 2023663) (lf 2023663))) (node (node (lf 4362346521) (lf 1135026965952036954) (lf 4362346521) (lf 4362346521)) (node (lf 1614019) (lf 8265105220901695832128) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1044956066809110620) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 115454224236580) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061028098951421958) (lf 3195245) (lf 8560280133385698639910) (lf 9740061028098951421958)) (node (lf 4093992973) (lf 783712100156669976) (lf 4093992973) (lf 4093992973)) (node (lf 1071978770998018190) (lf 105013292859412) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 747674506507878412) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662154376) (lf 783715955829489692) (lf 1098986069003108400) (lf 87970662154376)) (node (lf 3825508373) (lf 8043564128240474112028) (lf 3825508373) (lf 3825508373)) (node (lf 53332287332377) (lf 134148203995172) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255135803) (lf 81367081975828) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 927848738104918074) (lf 1098997064119550012) (lf 51129237020685)) (node (lf 855786745484361882) (lf 819750795330633774) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 106390194929471083827036192) (lf 1004413780731969604) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050817) (lf 972858889278717972) (lf 17249050817) (lf 17249050817))) (node (node (lf 1400995) (lf 981863889643962384) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 9298140911126400680014) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016103) (lf 6567707497755597504520) (lf 16712016103) (lf 16712016103)) (node (lf 3375425) (lf 1062950674377408548) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 5369200676) (lf 90117)) (node (lf 88858040197222780681601030) (lf 6420169578360718196752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430036103) (lf 1117010363385823316) (lf 14430036103) (lf 14430036103)) (node (lf 16712016101) (lf 8117233999950018412552) (lf 16712016101) (lf 16712016101))) (node (node (lf 92918464454789) (lf 3408249) (lf 882798990016774186) (lf 92918464454789)) (node (lf 7315267621) (lf 1116978477548142616) (lf 7315267621) (lf 7315267621)) (node (lf 184723389923344) (lf 860280997248581652) (lf 184723389923344) (lf 184723389923344)) (node (lf 8121131093) (lf 76969840771084) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013707411) (lf 878304192388087836) (lf 111056043720752) (lf 12013707411)) (node (lf 7852236821) (lf 9150404801462079504412) (lf 7852236821) (lf 7852236821)) (node (lf 136904298930391) (lf 1044926379995160614) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315739) (lf 891794094777729044) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 981891933633462330) (lf 8117459212916736180292) (lf 85837127663781805736280084)) (node (lf 4362575931) (lf 864786791604420654) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564909216) (lf 990899676537126980) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105537) (lf 8560235087493820203028) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597579) (lf 3260747) (lf 972892974139195428) (lf 1597579)) (node (lf 22542605918217) (lf 8264898028930557345808) (lf 22542605918217) (lf 22542605918217)) (node (lf 127557845958792) (lf 630578720997998600) (lf 127557845958792) (lf 127557845958792)) (node (lf 15906726059) (lf 1062924286098178056) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3408255) (lf 972870983906459690) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 1116988373152940056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133264076883) (lf 122605479264276) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130791) (lf 765688905688498188) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 878301994170105896) (lf 1044956066809086000) (lf 85771907383428)) (node (lf 135802102669479) (lf 981870486714220572) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 14965768240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 7231889370199221420052) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270359) (lf 1135014321366990912) (lf 9002956972751445442630) (lf 270359)) (node (lf 499741) (lf 9298276001523035996206) (lf 499741) (lf 499741)) (node (lf 1990851) (lf 1004418179181199434) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 945847186716147748) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 91264834207782) (lf 10000343173)) (node (lf 57727649128457) (lf 9150422809263519252496) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832722117) (lf 1044909887320743944) (lf 14832722117) (lf 14832722117)) (node (lf 1958119) (lf 1044909887320358920) (lf 1958119) (lf 1958119))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 101159096746032) (lf 9731956871)) (node (lf 35737416572945) (lf 113255335444504) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672045637) (lf 105015708942372) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643491687329514818043960) (lf 1044912086343614476) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31337759285257) (lf 864786796906020910) (lf 8560262125584258891826) (lf 31337759285257)) (node (lf 66524279136281) (lf 819747496795750440) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441811996) (lf 1004421476105519154) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974943) (lf 6789203541226405904404) (lf 974943) (lf 974943))) (node (node (lf 1564823) (lf 136352529055828) (lf 9003056058540317540434) (lf 1564823)) (node (lf 96718788228421268288176160) (lf 8265105217603160948794) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16443580645) (lf 1044950569250971730) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 990885382684229668) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 1062940778772791334) (lf 11208351879)) (node (lf 1053944579064422562) (lf 1134986279256752144) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523139655) (lf 891789698409218060) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 9002893888271801679880) (lf 1990771) (lf 1990771))) (node (node (lf 82208726765350394861289480) (lf 13086916632) (lf 120952453562416) (lf 82208726765350394861289480)) (node (lf 3825623061) (lf 1135043453861691416) (lf 3825623061) (lf 3825623061)) (node (lf 9076798002144061571222) (lf 118753631862820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185273) (lf 1062926485121630220) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550643867) (lf 927848737836482614) (lf 990900775847247932) (lf 12550643867)) (node (lf 1116998273120780456) (lf 963862685006069800) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778319) (lf 122609640030268) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 7969876226739257507860) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813393) (lf 1135043456478969976) (lf 10805813393) (lf 10805813393)) (node (lf 1459221260487139394) (lf 963883575726997582) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040911015) (lf 1099008066416705644) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 134148203610148) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 127550328635428) (lf 155655)) (node (lf 100616656707719) (lf 702640712344371216) (lf 100616656707719) (lf 100616656707719)) (node (lf 15637995717) (lf 1135030259721961556) (lf 15637995717) (lf 15637995717)) (node (lf 16712016041) (lf 765686706262540296) (lf 16712016041) (lf 16712016041))) (node (node (lf 756683911430455428) (lf 3539321) (lf 972870983906361386) (lf 756683911430455428)) (node (lf 4093943821) (lf 864783491727163416) (lf 4093943821) (lf 4093943821)) (node (lf 50033618231379) (lf 860288693830090772) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 76971182948364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 927848736091652124) (lf 115454224498736) (lf 12013756563)) (node (lf 11363716799950965997588) (lf 9297996768450533867548) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1794139) (lf 93464864194602) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1062930883167944724) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 1135009371618508858) (lf 972885277557784644) (lf 86322065875085)) (node (lf 499771) (lf 9298023799943902789678) (lf 499771) (lf 499771)) (node (lf 106994141370981130044981282) (lf 1099000917779185732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 8707854076080038838292) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1062968266563715108) (lf 1089541)) (node (lf 57727649128487) (lf 7600842263873569800208) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175256455500754599946) (lf 122604673597448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 747672308961034248) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 89619861536784) (lf 1098971775351881770) (lf 86321394720907)) (node (lf 855780147877691534) (lf 100061195714584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995625029) (lf 972858889748545556) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 765688907835981836) (lf 16577880247) (lf 16577880247))) (node (node (lf 10470203524) (lf 107213658685480) (lf 1099008059235991600) (lf 10470203524)) (node (lf 9076653869361651826838) (lf 8043744272225569259548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 122610311200816) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527069) (lf 801722100888240148) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778263) (lf 981897981551394894) (lf 9002956974950468698186) (lf 778263)) (node (lf 532543) (lf 9150449851752004452406) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 1044946171204460618) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 1062940778772611108) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 1062940778772693030) (lf 13221666949)) (node (lf 128104447402121) (lf 8043645186436697161744) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832722061) (lf 666609717040283660) (lf 14832722061) (lf 14832722061)) (node (lf 16040943791) (lf 9002812823478508863496) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 1116999919636250640) (lf 101160438923312) (lf 13892706443)) (node (lf 92487031319406406267060242) (lf 1117005965339246616) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102762974726248130400632852) (lf 6375833636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554777) (lf 828739301277106188) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84626873552489231146975240) (lf 107214061338670) (lf 1062950674377441336) (lf 84626873552489231146975240)) (node (lf 3825541145) (lf 8264979106917989695528) (lf 3825541145) (lf 3825541145)) (node (lf 16980353243) (lf 909828286174543928) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 9002812830075578630164) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 1008923977362178134) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231119008) (lf 8265069192104676802624) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008067021611204) (lf 1099000918718709842) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3391789) (lf 97859890708516) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 9002893904764476096550) (lf 7305658333200028598407)) (node (lf 3288686629) (lf 8265123208911926280208) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929465358) (lf 972854491702034444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 9002956938666584981512) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724190736521) (lf 123158389325848) (lf 891820483057057840) (lf 79724190736521)) (node (lf 7852236851) (lf 756690504942682140) (lf 7852236851) (lf 7852236851)) (node (lf 53332287348821) (lf 122610311200804) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 990868890010124300) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 1008913531129298998) (lf 1044946171204288572) (lf 12550627467)) (node (lf 136352328261800) (lf 8043744278822639026216) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827023) (lf 122610311200828) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 9002893894868871446548) (lf 8658067521) (lf 8658067521))) (node (node (lf 15100813457) (lf 783705503086870544) (lf 15100813457) (lf 15100813457)) (node (lf 11953940565910645915652) (lf 1135020364117213262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 630578718649188360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 972875381952888868) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1062957271447273508) (lf 1204357)) (node (lf 6715398561535624495238) (lf 9297861653864642740240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15637995657) (lf 9150593984532266614870) (lf 15637995657) (lf 15637995657)) (node (lf 7315742795) (lf 74770817515528) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033385995) (lf 3391869) (lf 1098971775351783466) (lf 5033385995)) (node (lf 11068532865974057385996) (lf 1008898681950502936) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 120410953375891) (lf 81370236289044) (lf 120410953375891) (lf 120410953375891)) (node (lf 136355885498596) (lf 1044912086343516172) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1220629) (lf 981891931620196380) (lf 129749620490288) (lf 1220629)) (node (lf 65424633258023) (lf 8265006121918684200988) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694859) (lf 1004418177033715754) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 747678906030800916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682637) (lf 107215269298240) (lf 9002956971651933814852) (lf 121506840682637)) (node (lf 8389107771) (lf 981880382318870574) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 972886377539240006) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 765703198936973348) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 1099005860212703268) (lf 4630585349)) (node (lf 31339370061861) (lf 9297942718657935556624) (lf 31339370061861) (lf 31339370061861)) (node (lf 14698537163) (lf 882780300131205128) (lf 14698537163) (lf 14698537163)) (node (lf 1941739) (lf 828737101985349640) (lf 1941739) (lf 1941739))) (node (node (lf 9731940485) (lf 783715955024183312) (lf 828760191729549360) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 102260219002904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1062930883168428052) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 828739301008605196) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 1008913530189774888) (lf 972875381952970802) (lf 3691175955)) (node (lf 3825655849) (lf 9298167905236374257692) (lf 3825655849) (lf 3825655849)) (node (lf 51133398294557) (lf 134153237332016) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606910172) (lf 891794094777827348) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319055) (lf 1135020368882270286) (lf 1098993765584617552) (lf 1319055)) (node (lf 1581247) (lf 8265123229802647207990) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 1098989367538212938) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 828755793682972708) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 7969822193439333613606) (lf 1543577607)) (node (lf 127554691580040) (lf 7896134284241535614992) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906414733) (lf 105012756086796) (lf 15906414733) (lf 15906414733)) (node (lf 16040960233) (lf 882780298319200264) (lf 16040960233) (lf 16040960233))) (node (node (lf 7600842263877932630150) (lf 107213658325016) (lf 1062950674377408560) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 136347495596056) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151126) (lf 122608700391460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 8707691942095406694412) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054252200188107194376) (lf 1008901984982138926) (lf 8560262128882793775160) (lf 84628054252200188107194376)) (node (lf 66524816023593) (lf 7896071247040891846696) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304989) (lf 1062972119954849848) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 945837291111677972) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 1008926176385433690) (lf 4362346525) (lf 4362346525)) (node (lf 581699) (lf 1116998268757901376) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1062972122102333528) (lf 7047274567) (lf 7047274567)) (node (lf 3440943) (lf 108856349163556) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9739988966106397196292) (lf 3228009) (lf 8560235097389424853030) (lf 9739988966106397196292)) (node (lf 4093992997) (lf 9298167898639304491024) (lf 4093992997) (lf 4093992997)) (node (lf 1071978770998051014) (lf 1062926485121916940) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 7231790286609372577804) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 138551552344088) (lf 990899676335603760) (lf 79724123619464)) (node (lf 4094107685) (lf 6715398554930970476572) (lf 4094107685) (lf 4094107685)) (node (lf 53332287348761) (lf 129749620613156) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056315) (lf 8560262104693537964044) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 864793393975787578) (lf 1098993765584617532) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 9150593959243499175976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106389051217826615441096736) (lf 891820484734795844) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050873) (lf 8560199058696801173524) (lf 17249050873) (lf 17249050873))) (node (node (lf 352291) (lf 927820693310210064) (lf 352291) (lf 352291)) (node (lf 12027736550504854511682) (lf 9298122896727891165262) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196222757368004648) (lf 9002641686692668473352) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506491) (lf 101159096746020) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1062960569982205988) (lf 1204359)) (node (lf 8486322024707295297670) (lf 7600815242275805528080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638143113) (lf 9298276025712291807322) (lf 15638143113) (lf 15638143113)) (node (lf 7181262891) (lf 945830694041714696) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3506557) (lf 882798990016872490) (lf 11476770955)) (node (lf 26941189316623) (lf 864786790262095896) (lf 26941189316623) (lf 26941189316623)) (node (lf 981902380672499858) (lf 891794096455729172) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 6789149493632830849036) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704458261) (lf 1134996726765027356) (lf 990910671452045360) (lf 5704458261)) (node (lf 93696104730989123407757334) (lf 7896134290838605381660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 1098983323848310826) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419772) (lf 9002758786880050085908) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990879889489084556) (lf 1008911880586788928) (lf 9003056050843736145988) (lf 990879889489084556)) (node (lf 8389140541) (lf 8265123225404600696878) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 1062958370959122502) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 91263491948580) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 828753594659766310) (lf 2483200005)) (node (lf 57728185999397) (lf 9150404794865009737744) (lf 57728185999397) (lf 57728185999397)) (node (lf 14698504331) (lf 1004418174752014344) (lf 14698504331) (lf 14698504331)) (node (lf 2072813) (lf 909801896485978120) (lf 2072813) (lf 2072813))) (node (node (lf 1171471) (lf 864780748316999696) (lf 972875381952888880) (lf 1171471)) (node (lf 35737416622121) (lf 963875879145439256) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076821) (lf 93464864047140) (lf 51133264076821) (lf 51133264076821)) (node (lf 66527500640313) (lf 909804095509233676) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159239) (lf 1135014319756378152) (lf 7969876243231931924530) (lf 12282159239)) (node (lf 35737953558553) (lf 8264925063722461151272) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 105015306321970) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 990873288056373268) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 119859854393428) (lf 1098999263142838352) (lf 1269903)) (node (lf 1581121) (lf 8043645209526441345082) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 134155384815696) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 909820588183601188) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3277149) (lf 91264834306086) (lf 9597689991)) (node (lf 3959808043) (lf 963849490866536464) (lf 3959808043) (lf 3959808043)) (node (lf 129755929673868) (lf 76972189777932) (lf 129755929673868) (lf 129755929673868)) (node (lf 15973843176) (lf 1044909887320457224) (lf 15973843176) (lf 15973843176))) (node (node (lf 26939175837705) (lf 107214866432024) (lf 111055640952880) (lf 26939175837705)) (node (lf 1089973376418857106) (lf 1117010363385823256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116164807) (lf 115461539381284) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238745) (lf 76971183144972) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6107389979) (lf 1135014320159031342) (lf 1062957271447273532) (lf 6107389979)) (node (lf 136902151184567) (lf 927833887852838952) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 108856349286460) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 1098959680723976212) (lf 2023647) (lf 2023647))) (node (node (lf 6509830169) (lf 1117015863829921888) (lf 6509830169) (lf 6509830169)) (node (lf 1630403) (lf 8265123235300205346880) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1062970465587028060) (lf 16577798375) (lf 16577798375)) (node (lf 3375413) (lf 118753161773092) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061028098951421956) (lf 3285391) (lf 9003056034351061729318) (lf 9740061028098951421956)) (node (lf 7315365931) (lf 819740897712504856) (lf 7315365931) (lf 7315365931)) (node (lf 8781650092016033906830) (lf 81370236092436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 765688905285795852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812111379) (lf 878297595318222876) (lf 108857020432432) (lf 1812111379)) (node (lf 7852204069) (lf 8264925057125391384604) (lf 7852204069) (lf 7852204069)) (node (lf 66526426865689) (lf 134155384815652) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599027) (lf 801722100888141844) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 102265520816186) (lf 1062970465587003452) (lf 51131384569877)) (node (lf 1126004372998078634) (lf 8264961095818015064110) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564942040) (lf 945863680263340100) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105593) (lf 990873288056635412) (lf 2105593) (lf 2105593))) (node (node (lf 1466531) (lf 1008885487810838544) (lf 1466531) (lf 1466531)) (node (lf 14430101703) (lf 9150593980134220103758) (lf 14430101703) (lf 14430101703)) (node (lf 1908967) (lf 6789068426640514777096) (lf 1908967) (lf 1908967)) (node (lf 3408193) (lf 1098979471933243428) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 115454224334884) (lf 286725)) (node (lf 88859811084653856798556166) (lf 6715317483540607893520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 1008926169741606996) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908965) (lf 8559955857719852957704) (lf 1908965) (lf 1908965))) (node (node (lf 9731907717) (lf 3424633) (lf 891806189405732906) (lf 9731907717)) (node (lf 4094042125) (lf 783718697226534936) (lf 4094042125) (lf 4094042125)) (node (lf 1513262256791076880) (lf 105013292957716) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 68727329300565) (lf 882782497342259212) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 972888576092618800) (lf 14161191059)) (node (lf 7852040213) (lf 7084387479601361141788) (lf 7852040213) (lf 7852040213)) (node (lf 16711885015) (lf 1098983323579875366) (lf 16711885015) (lf 16711885015)) (node (lf 16846315707) (lf 945837291111481364) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 1008908582051905594) (lf 9002902928456405270596) (lf 85837127663781805736280076)) (node (lf 4362575931) (lf 8043645202929371578414) (lf 4362575931) (lf 4362575931)) (node (lf 843877) (lf 1044942872669577284) (lf 843877) (lf 843877)) (node (lf 17248821441) (lf 9002956945263654748180) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3490127) (lf 1044950569250865188) (lf 1335443)) (node (lf 57727112241189) (lf 9150341744470226436112) (lf 57727112241189) (lf 57727112241189)) (node (lf 127557845942408) (lf 666607518017028104) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040943787) (lf 1098953083654012936) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3441023) (lf 990885382684377130) (lf 1155085)) (node (lf 96218744414351) (lf 1135002771930857496) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 945837291984273428) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 6789167508031340363788) (lf 16712130775) (lf 16712130775))) (node (node (lf 10470203538) (lf 837761900606865448) (lf 1062970465587003440) (lf 10470203538)) (node (lf 7010591510958326464662) (lf 1008892084881096732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 107758515421232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 8117333085738890510356) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778273) (lf 113260637093966) (lf 9003002008747719229510) (lf 778273)) (node (lf 1024061) (lf 7600923349557583544374) (lf 1024061) (lf 1024061)) (node (lf 1990819) (lf 972888576562495562) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 972868784883023908) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 945847186716229670) (lf 13221568645)) (node (lf 57728185999369) (lf 7600923328666862616592) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906463941) (lf 1062924286098661384) (lf 15906463941) (lf 15906463941)) (node (lf 1958095) (lf 1062924286098276360) (lf 1958095) (lf 1958095))) (node (node (lf 11745239183) (lf 1008895936393117712) (lf 882806686598234160) (lf 11745239183)) (node (lf 11215908654132681310224) (lf 963883575726948376) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995510293) (lf 122607894986788) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445145505848) (lf 1062926485121531916) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48929945329673) (lf 878307492130979886) (lf 9002983983354093436978) (lf 48929945329673)) (node (lf 4362543145) (lf 9150404808059149271080) (lf 4362543145) (lf 4362543145)) (node (lf 15101305051) (lf 1099000916571226162) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 801722101559345172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826967) (lf 138551552344148) (lf 9003002018643323879512) (lf 1826967)) (node (lf 96718788228421268019740704) (lf 9298167921729048674362) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443613413) (lf 1062964968028889170) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 1044928579017981988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 7748515307749944885286) (lf 13355835527)) (node (lf 1053937981793255562) (lf 8043744265628499492880) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028331806795) (lf 909804096918732812) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852679251) (lf 972852292208951304) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849072140) (lf 117658683621400) (lf 127550328635440) (lf 82209907429036952849072140)) (node (lf 7852204083) (lf 6420223628153316507676) (lf 7852204083) (lf 7852204083)) (node (lf 9076798002144061472918) (lf 122610042732580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 1098955282677465100) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698127515) (lf 107214598209590) (lf 1044943972181000252) (lf 14698127515)) (node (lf 136352328261814) (lf 1008898681950863400) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 118760074313788) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 8117450179329202356244) (lf 2105473) (lf 2105473))) (node (node (lf 12953329821) (lf 1135043458626453624) (lf 12953329821) (lf 12953329821)) (node (lf 1459212463387459588) (lf 981897974504915022) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16577781959) (lf 630578717038575624) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 828760191729549348) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 129749620326436) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 8043483056850111528976) (lf 100617059360903) (lf 100617059360903)) (node (lf 13356277897) (lf 8265123247394833252438) (lf 13356277897) (lf 13356277897)) (node (lf 1908905) (lf 74770012209160) (lf 1908905) (lf 1908905))) (node (node (lf 1138699) (lf 3187075) (lf 990885382684278826) (lf 1138699)) (node (lf 7315365925) (lf 927833887449874456) (lf 7315365925) (lf 7315365925)) (node (lf 102158438020456222141603906) (lf 828743701672427540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863588) (lf 945832893064970252) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 107212853379100) (lf 118753162035248) (lf 14161240211)) (node (lf 1499191) (lf 7600923335263932383260) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 882798991828877354) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 1098959680723779604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230797) (lf 1135014320964337722) (lf 1098986069003206724) (lf 121506572230797)) (node (lf 4094124061) (lf 927837186387722286) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 909835982755938374) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 9003001981259928535060) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3260753) (lf 1098997064119549988) (lf 872488965)) (node (lf 31338833174537) (lf 783705505637187600) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328513094792527882) (lf 1004400582565707784) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941613) (lf 8560036922513145774088) (lf 1941613) (lf 1941613))) (node (node (lf 9731940491) (lf 107212047581200) (lf 1062942977796210730) (lf 9731940491)) (node (lf 1071961176664260774) (lf 1008906378532012056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 1004421474092253204) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 7748398199865981878284) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 963877533915988008) (lf 828760191998033970) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8265105201110486532124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 127550328922160) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 828743699055116308) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86441664369572614215221262) (lf 1008919577168183374) (lf 9002983996548232970314) (lf 86441664369572614215221262)) (node (lf 516155) (lf 8265069186607118663734) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 1062960569982378058) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 1098969576328445988) (lf 3490073) (lf 3490073)))) (node (node (node (lf 882786900221427845) (lf 3227993) (lf 1098969576328527910) (lf 882786900221427845)) (node (lf 128105521160329) (lf 8265006115321614434320) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906463885) (lf 105012755988492) (lf 15906463885) (lf 15906463885)) (node (lf 16040911055) (lf 828737102253850632) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 1135014318145765392) (lf 972878680487821360) (lf 11745222791)) (node (lf 102816619585683) (lf 117653516222488) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 14965768228) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 7231952416195958210572) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107210772) (lf 963865988708352046) (lf 1098979471933276216) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 9150422822457658785832) (lf 8120639529) (lf 8120639529)) (node (lf 14832853149) (lf 972882535221231672) (lf 14832853149) (lf 14832853149)) (node (lf 2105567) (lf 828743699323617300) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 1117010368419266646) (lf 1318945) (lf 1318945)) (node (lf 140750441922720) (lf 9150512907644345892928) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892455) (lf 990910671653404760) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 101158828245028) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3162467) (lf 8560199068592405823526) (lf 1122313)) (node (lf 4094042155) (lf 9150566924451595370512) (lf 4094042155) (lf 4094042155)) (node (lf 113813078204559) (lf 1004421473555382284) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 666609713080860684) (lf 16443662547) (lf 16443662547))) (node (node (lf 88520417976457) (lf 136350381572120) (lf 107757508788272) (lf 88520417976457)) (node (lf 3422855189) (lf 8264898035527627112476) (lf 3422855189) (lf 3422855189)) (node (lf 66526426882133) (lf 127556167467044) (lf 66526426882133) (lf 66526426882133)) (node (lf 9187586568371679461560) (lf 1062926485121794060) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14698111115) (lf 1116999922186387510) (lf 1062960569982206012) (lf 14698111115)) (node (lf 1531963) (lf 8265105207707556298792) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 129755190755388) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 7748524305053594992660) (lf 8658034785) (lf 8658034785))) (node (node (lf 15101075617) (lf 819734300642705424) (lf 15101075617) (lf 15101075617)) (node (lf 1876165) (lf 8043744299713359953998) (lf 1876165) (lf 1876165)) (node (lf 1908841) (lf 7969624018563054534664) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 1044932977064558628) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1062958370958917668) (lf 1335429)) (node (lf 8486322024707362447522) (lf 6420223621556246741008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638143173) (lf 9298167937122211463254) (lf 15638143173) (lf 15638143173)) (node (lf 7315742763) (lf 891787497707962376) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3416479) (lf 801734196187250730) (lf 5033517067)) (node (lf 11068532865973654683660) (lf 1116985074618007576) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 133605092909203) (lf 122605479100436) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908754148) (lf 1062926485121433612) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1946361877) (lf 1008895937198424092) (lf 134148203872304) (lf 1946361877)) (node (lf 93694038668630720082395158) (lf 9150449837458353291292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104575551798932480008470554) (lf 972870984376451114) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329235005) (lf 7231871355800711905300) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 963877535526600768) (lf 9002983993249698086980) (lf 121506572181645)) (node (lf 68723570860061) (lf 1008901980485746734) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 1004421477447696454) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 91262686642212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3195219) (lf 1099008059235991588) (lf 1409392645)) (node (lf 26940786647049) (lf 7084369458605781860368) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 891787499385962504) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 74770817613832) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537279629) (lf 878297594512916496) (lf 97860561813552) (lf 10537279629)) (node (lf 3288719401) (lf 1116994970222805016) (lf 3288719401) (lf 3288719401)) (node (lf 64327135158293) (lf 1099000914557960212) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077785) (lf 76969840869388) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838921751) (lf 1116985077504344104) (lf 990889780730888242) (lf 5838921751)) (node (lf 3825655833) (lf 7084333443002902364200) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605853) (lf 134155384815664) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703836) (lf 81369229557780) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1564833) (lf 117658683621460) (lf 1044953867785797712) (lf 1564833)) (node (lf 1564859) (lf 9150593966940080570422) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1099000918181838922) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 93462515236900) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 8560118003799113007142) (lf 2617319431)) (node (lf 1044936279962468488) (lf 8043708236831480463376) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906611341) (lf 76972189679628) (lf 15906611341) (lf 15906611341)) (node (lf 17248919785) (lf 891787497708158984) (lf 17248919785) (lf 17248919785))) (node (node (lf 1187857) (lf 95668450738200) (lf 1098979471933243440) (lf 1187857)) (node (lf 837769598262853778) (lf 138546787287064) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215052822) (lf 108858027065380) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283625) (lf 882782497342455820) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 891820483057057852) (lf 1269787)) (node (lf 66524816023577) (lf 8265006128515753967656) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218653) (lf 1099000916973879352) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 972858889278554132) (lf 2056415) (lf 2056415))) (node (node (lf 6509830173) (lf 1117012567442522202) (lf 6509830173) (lf 6509830173)) (node (lf 614467) (lf 1135012667535818816) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1098997069152944216) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 111055640854564) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 9002956955159259398182) (lf 9740061023700435124228)) (node (lf 2885984269) (lf 9298275985030361579536) (lf 2885984269) (lf 2885984269)) (node (lf 999912930287337614) (lf 1098983321835044876) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 8117234002149041668108) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662170764) (lf 756694358065217564) (lf 1044942872669356080) (lf 87970662170764)) (node (lf 4094107669) (lf 7084333436405832597532) (lf 4094107669) (lf 4094107669)) (node (lf 66526426882073) (lf 129757338239012) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615707) (lf 9002983962463372509196) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069837) (lf 878307492936286266) (lf 1044953867785797692) (lf 51129237069837)) (node (lf 94905178124558541550600218) (lf 9298167911833444024360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095537184) (lf 1004411581708681284) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105597) (lf 9002920916466635718676) (lf 2105597) (lf 2105597))) (node (node (lf 417827) (lf 79170474541072) (lf 417827) (lf 417827)) (node (lf 12027664488512300269574) (lf 8265123242996786741326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311464) (lf 666607514057605128) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3522875) (lf 972878680487821348) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 118753162035236) (lf 1597575)) (node (lf 1384489) (lf 756683907872915472) (lf 1384489) (lf 1384489)) (node (lf 127557845958852) (lf 9298276029010826690656) (lf 127557845958852) (lf 127557845958852)) (node (lf 16040960235) (lf 972852292208590856) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3539325) (lf 891806189405831210) (lf 13624254603)) (node (lf 25841409253391) (lf 927837185984806936) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 1004411578487455764) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 747674507984289804) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704491029) (lf 1135014318951071772) (lf 1044953867785797680) (lf 5704491029)) (node (lf 93696104730988573316399126) (lf 8043708243428550230044) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410684874907) (lf 122607492284464) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 765693303735009300) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990878240020267148) (lf 1008913531800387648) (lf 9003074065242245660740) (lf 990878240020267148)) (node (lf 4362575901) (lf 9298140893534214635566) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 1098987168514752575) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 882796790993436708) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 91263492030502) (lf 4630683653)) (node (lf 57727112224777) (lf 9297978747454954586128) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 972852292678778888) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 74772159791112) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 878307490117713936) (lf 1044932977064558640) (lf 3154255887)) (node (lf 4362477609) (lf 1008911876090232856) (lf 4362477609) (lf 4362477609)) (node (lf 64327403610181) (lf 12818186276) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950943320) (lf 76971183046668) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642887) (lf 819750800632234030) (lf 7969885250431186681906) (lf 14429642887)) (node (lf 66524816023607) (lf 9150368779262130241576) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 122607492366386) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 1044916484390125588) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 123156241842260) (lf 8117540285406610391122) (lf 1564827)) (node (lf 35738222010417) (lf 8265006138411358617658) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 972892974609006674) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 93463857414180) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 945847186716327974) (lf 10134560903)) (node (lf 102816082649227) (lf 981863889644453904) (lf 102816082649227) (lf 102816082649227)) (node (lf 1062970471896088716) (lf 122604942229516) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 17181819116) (lf 1062924286098374664) (lf 17181819116) (lf 17181819116))) (node (node (lf 44531361882121) (lf 107215269134360) (lf 5369200688) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 1008926169741606936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 115455096930340) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 972854491232043020) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85232590957988797898440714) (lf 878304194132918326) (lf 1098986069003108412) (lf 85232590957988797898440714)) (node (lf 136901614297257) (lf 7896134297435675148328) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 122608834625596) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 7305793440084505690132) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 1117015865977405536) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 9298140903429819285568) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1099000919389798492) (lf 15638257863) (lf 15638257863)) (node (lf 3391797) (lf 120952453464100) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92918464454791) (lf 3482023) (lf 801734195516145706) (lf 92918464454791)) (node (lf 7315218445) (lf 864776894657298456) (lf 7315218445) (lf 7315218445)) (node (lf 53331750412305) (lf 122605478903828) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 76969035464716) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 819744752848519196) (lf 972886377069330480) (lf 5570453523)) (node (lf 7852204053) (lf 9150368772665060474908) (lf 7852204053) (lf 7852204053)) (node (lf 66526963769369) (lf 860285396503117862) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 828743699055018004) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 107214866645050) (lf 1098999263142838332) (lf 51131384569869)) (node (lf 1126004372998078618) (lf 7084387489496965791790) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714764448) (lf 1004418178778546244) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249018081) (lf 1098959680724140052) (lf 17249018081) (lf 17249018081))) (node (node (lf 335909) (lf 1116971880478343184) (lf 335909) (lf 335909)) (node (lf 15503843527) (lf 9298167932724164952142) (lf 15503843527) (lf 15503843527)) (node (lf 15638257833) (lf 7231790284410349322248) (lf 15638257833) (lf 15638257833)) (node (lf 3440961) (lf 107756703416356) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 118753161871396) (lf 548869)) (node (lf 100617059377319) (lf 6862891436130552741904) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 1135026961187029076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241449) (lf 9002677715489687502856) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520453) (lf 3449251) (lf 909820588183650346) (lf 11342520453)) (node (lf 7315365937) (lf 819747494782369816) (lf 7315365937) (lf 7315365937)) (node (lf 184724396580880) (lf 860285395295158292) (lf 184724396580880) (lf 184724396580880)) (node (lf 8389566549) (lf 891789696731217932) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013723795) (lf 878307490923020316) (lf 1062960569982206000) (lf 12013723795)) (node (lf 11363716799950966112292) (lf 8043618171436002656284) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 16711950553) (lf 105014769352746) (lf 16711950553) (lf 16711950553)) (node (lf 16846250203) (lf 972858889278357524) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 1008913531397734458) (lf 8117477227315245695044) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 8265006131814288850990) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 1062957271447494724) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 8117540251321749930004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3178833) (lf 990910671452045348) (lf 1597587)) (node (lf 31339370061863) (lf 9297915697060171284496) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 1004384089891045384) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 747672308155727880) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946296333) (lf 3506559) (lf 1044928579018129450) (lf 1946296333)) (node (lf 131403384971431) (lf 864791188308672536) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610195) (lf 1004418175557320724) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130743) (lf 765688906493804556) (lf 16712130743) (lf 16712130743))) (node (node (lf 10000416900) (lf 878304193193394216) (lf 1098999263142838320) (lf 10000416900)) (node (lf 9076653869361651925158) (lf 1116978477548601372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 118753631862832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 8560054943508725055508) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221207) (lf 113262784577614) (lf 1098989367538090058) (lf 221207)) (node (lf 8389107741) (lf 864791189650931766) (lf 8389107741) (lf 8389107741)) (node (lf 1597603) (lf 1004421477716131914) (lf 1597603) (lf 1597603)) (node (lf 3408153) (lf 990883183660941348) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 972868784883105830) (lf 10000375941)) (node (lf 101716168335497) (lf 864770298930003984) (lf 101716168335497) (lf 101716168335497)) (node (lf 13624713357) (lf 1099000913752653832) (lf 13624713357) (lf 13624713357)) (node (lf 1958063) (lf 1098953083654111240) (lf 1958063) (lf 1958063))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 891813885987192880) (lf 13892722831)) (node (lf 1466419) (lf 981897974504865816) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 4228349988) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955257345633878072) (lf 1098955282677366796) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48932092846101) (lf 95663149137955) (lf 9003001997752602951730) (lf 48932092846101)) (node (lf 4362543129) (lf 7084387486198430908456) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218715) (lf 122607895019576) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 7305712375291212873748) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 981902379597906006) (lf 9003074085033454960744) (lf 1564815)) (node (lf 106115624272032) (lf 7896134310629814681664) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906676933) (lf 1062972121699680338) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 1062942977795899428) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 7969876236634862157862) (lf 11208417415)) (node (lf 1053944578863022218) (lf 8265105194513416765456) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028331806791) (lf 945832893937762316) (lf 61028331806791) (lf 61028331806791)) (node (lf 7718199347) (lf 990866690986868744) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429036952849072136) (lf 117660831105048) (lf 129749620326448) (lf 82209907429036952849072136)) (node (lf 4094058533) (lf 6715371533333206204444) (lf 4094058533) (lf 4094058533)) (node (lf 9076798001593970114710) (lf 120959097602084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 7969876222341210996748) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550627475) (lf 963877534855512118) (lf 1062958370958917692) (lf 12550627475)) (node (lf 136351858475176) (lf 1116985074618368040) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 122610042732604) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 8560172037099036901396) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813469) (lf 702640708586242064) (lf 15100813469) (lf 15100813469)) (node (lf 1459221259480481796) (lf 1008919572671791182) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 630578717843881992) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 97860561813540) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 134148203708452) (lf 1106053)) (node (lf 127005875364007) (lf 8264843985735028801552) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143175) (lf 9150566962934502342742) (lf 15638143175) (lf 15638143175)) (node (lf 16712016041) (lf 801715503818375176) (lf 16712016041) (lf 16712016041))) (node (node (lf 2885787659) (lf 3219847) (lf 1044928579018031146) (lf 2885787659)) (node (lf 7315169293) (lf 92364614205464) (lf 7315169293) (lf 7315169293)) (node (lf 102158438020455122562727954) (lf 1004403881905946644) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 972854491231846412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 120952453726256) (lf 14161436819)) (node (lf 31339772796967) (lf 864776895999770652) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 1004410480452206634) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 747678905225494548) (lf 2072701) (lf 2072701))) (node (node (lf 88521223348365) (lf 927847087293972544) (lf 7969939303522319876164) (lf 88521223348365)) (node (lf 8389107771) (lf 8265069182209072152622) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 945864779774967878) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 9003056024455457079316) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3293521) (lf 1044956066809085988) (lf 1409359877)) (node (lf 57728185999399) (lf 8264925050528321617936) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328519691862294538) (lf 1004403881100640264) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441399517284) (lf 765686706665242632) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537246859) (lf 734172510832263184) (lf 8707836073776157229098) (lf 10537246859)) (node (lf 1071961176664260750) (lf 1116992771199516696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 990873288258060308) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 8707628891700623392780) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 981891932425502760) (lf 7969822200036403380274) (lf 3691192343)) (node (lf 1515577) (lf 8265123215508996046876) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 129755190755376) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975724) (lf 81367887380500) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 9003002010946742485066) (lf 1319067)) (node (lf 516151) (lf 9150512902146787754038) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 1062972121162809418) (lf 7852597349) (lf 7852597349)) (node (lf 3244315) (lf 93461709930532) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3277145) (lf 7969795171841569341478) (lf 1105927)) (node (lf 101166412513416) (lf 9150449830861283524624) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906611397) (lf 76972189581324) (lf 15906611397) (lf 15906611397)) (node (lf 16040911023) (lf 8560117987306438590472) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 89620666875928) (lf 990893079265738800) (lf 13892706439)) (node (lf 133603213631667) (lf 119852807913496) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 107764957872164) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456473) (lf 7969822179145682452492) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84628054252196339615170568) (lf 963877534318641198) (lf 7969876246530466807864) (lf 84628054252196339615170568)) (node (lf 8120639513) (lf 7600923341861002149928) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 1004421476508172344) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 9002839851673342902292) (lf 2105535) (lf 2105535))) (node (node (lf 2214830105) (lf 1135024766928781398) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231119008) (lf 9298086860234290741312) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449944167) (lf 1044953867785855064) (lf 7449944167) (lf 7449944167)) (node (lf 3457325) (lf 4026925092) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 972868784883367974) (lf 13745036271623)) (node (lf 3288686605) (lf 9298140877041540218896) (lf 3288686605) (lf 3288686605)) (node (lf 131405532717199) (lf 990868890211549196) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 666609713886167052) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 136352529055768) (lf 945863679390810160) (lf 720655664502898824)) (node (lf 7852154917) (lf 9150341751067296202780) (lf 7852154917) (lf 7852154917)) (node (lf 48934106603545) (lf 127550328922148) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854497302006923448) (lf 7969939272735994298380) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698373275) (lf 1135007172595253302) (lf 127550328799292) (lf 14698373275)) (node (lf 33539064487979) (lf 8265123222106065813544) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555800657) (lf 129757338239036) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034753) (lf 9002902902068126203924) (lf 8658034753) (lf 8658034753))) (node (node (lf 1008911880453062800) (lf 837748699420622864) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1613957) (lf 8265105228598277226574) (lf 1613957) (lf 1613957)) (node (lf 1621361843598311524) (lf 8117197971152999383048) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440955) (lf 1062947375842476068) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1098987168514752548) (lf 1597573)) (node (lf 8486285992611741450374) (lf 6862945479326081286160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564237449) (lf 9150593986731289870426) (lf 14564237449) (lf 14564237449)) (node (lf 7449960523) (lf 909801896485879816) (lf 7449960523) (lf 7449960523))) (node (node (lf 9597722763) (lf 3441021) (lf 828755793951522858) (lf 9597722763)) (node (lf 1433647) (lf 1134999473395925016) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 882786897200971796) (lf 133605361344659) (lf 133605361344659)) (node (lf 138555110105316) (lf 1098955282677268492) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 46731190542357) (lf 1008913529384468508) (lf 1044950569250865200) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 9298023790048298139676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 990885382885965866) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 7748380189865518874644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 720662262378037388) (lf 981890282822516800) (lf 9003002007648207601732) (lf 720662262378037388)) (node (lf 532541) (lf 1116988373153251374) (lf 532541) (lf 532541)) (node (lf 1925351) (lf 990900776048754758) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 801731996492808228) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3227987) (lf 765703199339659302) (lf 2483134469)) (node (lf 57727649128485) (lf 819734302656217104) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 909801897895477256) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 882780298319101960) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246853) (lf 878301992559493136) (lf 882803388063301680) (lf 10537246853)) (node (lf 4362477615) (lf 927847081589604376) (lf 4362477615) (lf 4362477615)) (node (lf 51133264076869) (lf 105014500835364) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306077753) (lf 882782497342357516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 1116999921246863400) (lf 1062947375842558002) (lf 12282159251)) (node (lf 8120639543) (lf 7600842277067709333544) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057749) (lf 860288695843356722) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609204256988) (lf 945837291111579668) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1826977) (lf 117660831105108) (lf 1062968266563715152) (lf 1826977)) (node (lf 1564855) (lf 7600923351756606799930) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 122609640030288) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 882798990016725028) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 882796790993616934) (lf 4764803079)) (node (lf 127555698237576) (lf 8265069165716397735952) (lf 127555698237576) (lf 127555698237576)) (node (lf 129757137682628) (lf 828739303625916428) (lf 129757137682628) (lf 129757137682628)) (node (lf 140753462198504) (lf 74772159889416) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 26939175854093) (lf 107214061027352) (lf 107756703416368) (lf 26939175854093)) (node (lf 1089973376620322978) (lf 981902372551442456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311441748167) (lf 122608834625572) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283609) (lf 891789696731414540) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3959660571) (lf 1116988376039227438) (lf 107757508788284) (lf 3959660571)) (node (lf 66524279021593) (lf 9150449844055423057960) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 107758515421244) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 990873288056471572) (lf 2056383) (lf 2056383))) (node (node (lf 2214797329) (lf 1135026963804553306) (lf 2214797329) (lf 2214797329)) (node (lf 680003) (lf 8043744292016778559552) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1099000919121363032) (lf 6912794663) (lf 6912794663)) (node (lf 3326257) (lf 5369102372) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740061028098481635332) (lf 3342697) (lf 8560262118987189125158) (lf 9740061028098481635332)) (node (lf 7315218469) (lf 756690501989793816) (lf 7315218469) (lf 7315218469)) (node (lf 1071978770998050958) (lf 1098955282677751820) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 9002677717688710758412) (lf 16846315699) (lf 16846315699))) (node (node (lf 87970662170760) (lf 878294296783290396) (lf 1062957271447273520) (lf 87970662170760)) (node (lf 7852236857) (lf 783712102706954268) (lf 7852236857) (lf 7852236857)) (node (lf 66526963769429) (lf 134153237332004) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615675) (lf 765693303332306964) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 927843788759089210) (lf 1062968266563715132) (lf 33537050976269)) (node (lf 138001260109995) (lf 9298275998224501112872) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095471648) (lf 909834883244310596) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050849) (lf 945837291111841812) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368227) (lf 963849490866044944) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 9150566958536455831630) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598295080) (lf 6272559592575707807752) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3350935) (lf 1044936275599491108) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 127550328799268) (lf 1204363)) (node (lf 26940786663461) (lf 7895963147455695224848) (lf 26940786663461) (lf 26940786663461)) (node (lf 118760544960648) (lf 105013293342740) (lf 118760544960648) (lf 118760544960648)) (node (lf 16846266603) (lf 990866690986508296) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 3359103) (lf 909820588183748650) (lf 11476787339)) (node (lf 61026049810471) (lf 95663149137944) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 909808494965243924) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 7969741114352389636108) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 783718705078321192) (lf 1062968266563715120) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 8265069172313467502620) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 105015708942384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 6567806583544469602324) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489035404) (lf 1116999922857476160) (lf 9002920943954426413126) (lf 990879889489035404)) (node (lf 8389140541) (lf 9150593962542034059310) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 1099000917913403462) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 909818389160312868) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 882796790993518630) (lf 4630814725)) (node (lf 31339370061833) (lf 837748701165731856) (lf 31339370061833) (lf 31339370061833)) (node (lf 129207314768011) (lf 1004421473286946824) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 972852292208689160) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 107212048072720) (lf 1062947375842476080) (lf 5301739535)) (node (lf 3288670225) (lf 1116998268757737496) (lf 3288670225) (lf 3288670225)) (node (lf 48933972254741) (lf 105015306240036) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950943288) (lf 972854491231944716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 878301994572759086) (lf 9002902918560800620594) (lf 14429905047)) (node (lf 31339772715033) (lf 9297942731852075089960) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492374438441861204) (lf 882803389875388466) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007735) (lf 1062930883168043028) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 123158389325908) (lf 9002984000946279481426) (lf 1826971)) (node (lf 96716463925156082222497824) (lf 9298023806540972556346) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778560549) (lf 1004421478253002834) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 945849385739436068) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 990883183661121574) (lf 11208302727)) (node (lf 129205167022219) (lf 1008885487811330064) (lf 129205167022219) (lf 129205167022219)) (node (lf 129757137633420) (lf 882782499154460684) (lf 129757137633420) (lf 129757137633420)) (node (lf 17181819112) (lf 1098953083654209544) (lf 17181819112) (lf 17181819112))) (node (node (lf 44533509398541) (lf 113262784528408) (lf 115454224334896) (lf 44533509398541)) (node (lf 4094107699) (lf 1117012562409111576) (lf 4094107699) (lf 4094107699)) (node (lf 9076798002144061571270) (lf 122609640030244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 990868890009960460) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 909835981346619452) (lf 10537361555)) (node (lf 136902151184553) (lf 8265069178910537269288) (lf 136902151184553) (lf 136902151184553)) (node (lf 778331) (lf 122609103093820) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 882786896194338836) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 1135030262339436640) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 9150593972437638709312) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1062977062656868447) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 127550328537124) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9731907719) (lf 3252619) (lf 828755793683021866) (lf 9731907719)) (node (lf 4094042149) (lf 927827290380009496) (lf 4094042149) (lf 4094042149)) (node (lf 184724396580942) (lf 860278798225293332) (lf 184724396580942) (lf 184724396580942)) (node (lf 68727597867093) (lf 801717702841630732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 1062958370958917680) (lf 10134659219)) (node (lf 4093943829) (lf 9297942725255005323292) (lf 4093943829) (lf 4093943829)) (node (lf 12691900407449987498068) (lf 105014501015590) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980599003) (lf 81367887282196) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 963877535123947578) (lf 1062977062656868412) (lf 85835946946058649289785356)) (node (lf 1126004372998013082) (lf 8264979110216524578862) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9445746397716005191840) (lf 972885278027612228) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249018049) (lf 7969939277134040809492) (lf 17249018049) (lf 17249018049))) (node (node (lf 1368103) (lf 1134986279256260624) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 981902372551442516) (lf 13893165191) (lf 13893165191)) (node (lf 16712016103) (lf 7453151213295266594824) (lf 16712016103) (lf 16712016103)) (node (lf 3506497) (lf 108856349261860) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p32206 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4882905c1f724154b562e1868ea5a7191c32f52d1816a4982967c0f700c6085a966c14d2597218c3d4c8870f510abe10982190bc60aba3dec7bd03594b262cc868ea58f012c090484590d221123f2c8870fc93c6e32386589e2f3c5c78d52c5824a4b0e0f283cca583179c2ef86eaa57f18c431b85a885531d8c15481caa57b01a42f48406a5770334064802887d30f441f450678b36007410b50658aba1dc42ba41779e76438c0bb8ec09ec74aac32b4f199e32129c26084bd1ec13c6678c84b509623d8a78ccf7f0992463a24ec3df09393c5678a906709923c6278ac4c1097a3c5278bd2bb1e2e132483252bb896a12c478a52b98772031490752b7896a464295ac76d0ac24ac4245885110a6228444a885f108249a40d184d2a5671db427b853906ae075443581830f73200c3dc52a383c24a8a958c15b0df2122c28b52af8e020dea2bcc55d0af14ab627d84f709da2b62955c6430c8216a235ec55d0eda49a435e92a990c62216443888486af15740ea85390ae90d061a0835715160cf4543435786aa0d0c5a0434186ae0d041a98aa6a54f017c8b9c043011541d67c691970966470224ec679093941ae2b486ad0802139278dcf1b20ea12cc835515d9eb645cc259915ca23343e47a084b322311276087849ca54b24dc477807111954a8e2ae87710aea48f41e152a187ba18ac2d4529f8b36007410c437d876a0df294ec05f01154a6e082849ea533005c00e808aa52f010c09192958036022a949c5690aca1422948c2dd005209740b5837ea51f017c10c528d8ace15a424c528b8bce178c3b15289850e0a4473e528787be041424e52858e020df2919c77524650f2e3bc83caa5070f7c24e479790ea21743cb5109a20244242319114a30b46148c4846323194a060fb85df042949fe0f1855724f50dfe1da837ea4fb0ed4380837ea4f7058c0cd52798c56028c13352778ece1a0438e42b187720ac293ac3b303ca0f1a939c5b10be549c6327864b0b510f961e883e48b071e042c1526f9506029c4fe526d8ea21d1c377526b876a19ac337837a87d716dc1f5480d90ba20323d1c7f70f4547c62f491f0856704740c142118eae1d4c10882b2a4d313dc2ba5267876648be3c2922ea4cb1e142c052638f0a07b41e65261818a03d292fc779079949763b583c0a4b707a41e6525987a216dc1f352578df61dcc3b1525587b615ac2b484068fb31e1492a46e38da21b8c3b140f9911a1f62079c0f9036603ca92ac56503da160a250c10f09410c661d7831880e700cc1f380730f2b1e54403523b875648ea929c03307cd49461ed806501a2101a927c31f23e1493601491f705a20ca2925c56923f200a40af81ca8fa322843e8524990c21ece44a87b28df71bf437d85a8a48f07a406280f6a48b3f5c82182231c79085e0fb8216a3e307dc8f843cf87661dfc1ad83cea4870ecc1e752418dfe153c399523f82b21462904c56b01a2482223bc3db056211dc0348406a47b1ffc433c86910cd48ee0f083c4a473011c9018028a46f1be40ad8372a46b0ed438492338c821d8a918c567076a1c2c3b1522f83da0f3a916c679021e0b62915c0c503d203ba0cfc6690b521a8c349419d833a06bc0cf52298bae01641fc4795911e1e52913c6470cb91bc638087628ddb1bc43a486eca44b20fc45087a4a44702e40c5818f03954886358813f0651207640e888d1009487e0ca8122a43b16ec01e84c907d5486e32a86530ec54866358813f09c51b560ea81ad0aea1eec450885e8d931b2436a8762a42f054436292158f5a21a444452138c8a1972908c1b303620ac43ac832aa41f191c158412b8dfe148a092c12b00260492906c09b01711b862b285828d9f1b3c3708762a417177c124832100ce0862330d2030241196e32d874b0cc1480e08080ff03951f1690187c4a413194423b520787720aba39bc56b0ca211ea39ac7350e8e1cda8f3c1fb23cd1f262b584768f231e443e447c78f8e206642e88189023223440e47878f0e2042002c0050002175410252059022480e446886e9073204c40f478f8f1e20e2003c007000221c62e983f68f131e2443848138f12204a900c82110fe20da155c3b9055547fe44687c4a3fb041409451fb90ca1e7e43e879ea3f304e409e8028a3ef04ec09b8028879b0ecc1e651f58dfe059429151f38cba170432f51f180d208628f7c567086611da8f6c1e507991a5e3f588a111210f0e1d583c2810701f404180288d231a5c2c8869097572eac1a48331068a2d125d5d1ed17560ccc5ab51ed866e0d345a051eba3d647b41a78337154d47b68f58bab066a2afa8f5c34906620d1c5574adb89f213dc2758ada97770e5c8f4838b177a14ac5dd51e987162ee28f3c1030cde0b628f1c1b10372066a8edc31f06c93f960fb8599059e086a772cfe523c6476a764cec91d060bbc77251e3a3c6403c17091389fcb3f9417b82df05e63fc28eed1dd05ee0bcc7f151e58e9e1d1c0b1837ca3c70b9417d8fe6a3c33f3c8efc2ef2169476e7f291daa263040c01485a305b53f9689882eb06023f92898cffb05ce44c28eecfcd060243528edcff3225a0bbc8a651d9868e0d2447751d780c6019c0e551d5808e04a28e9c4a5096e3e028e8c3d1097e0f928e7c291050e09ec75151cd8b4a168c04080870051472e13d8287051a3eba8e4c1e10781) (ReplayFast.packedGroup 6 0x45c9658356a5e3078497853878b1e167c349532b84ca0984315932aa70b0fec20e5383822e06029c0c85310c14dfe1e1818526fb1edc3ff537b817e03929bcc5ed00da10829bbc1b30799083610682cd00514dd63c1925aa49702c4925535782ae4d5a0b0c15f02c200a29b9c16703954d5e1ca9356a6e304bc0a8525f83d2497a93ec16324f94b2e9658152a6df1724349536d84b642029b5c6a90ec54da6382837d0ce719cc3b1536783ca4d963c183cc854318fc15053638dfe151c399536182ae0e1c0c2535f87421dac1e1535d8a761da41fc535b8ea60dfa9acc15726af1bdc1ba53558f0216029a9c62304c53aae1408eaaa6a31e04948534f8ed64d2a9a6c7830cbd4d2e1e1871f269321ec3fd5347840e0cac0e0920ea68b1dd497a534384b60dd29a0c0b5264515563bb8554a67f0594985533d8eee1544975464b85560ac43258266a67718ec99453098aa21ddc984533987824b9c0a853378e16149a99ac60d0cbd4cce09a84d4a6633a2c755826b1d791e861e187a101c94cbe382816705a60e02996c8510f614cae0b785248f7b1ecc3de53298c1a196a993c71f264b1ee444e5323811203ca990c60d24214c7e1478eaaa63b056c37c8374a637017c10b53198c7a1972968d2d107f14c5e2ef8216a62b1e841e15313826205422aac1e70aaa1602988c5510b014c3e0b28524a61b1bd428c530b88661492984c1ed0b014c1e2199208a60b02d407a529183ce4a42981c16f0e161492980c3fb08e94bfe08b8182a5fb0fec23c875909c91e863d087fea5f7031490352f98ee20f0a97bd24903094bd631d9212a5e7031497152f18ee20f0c91e83f8a5df1e7c07352bd818e4af2976c15703094bae0f585808f4f1ecc3d352e986a20b0c1df52e78f5a1ffa972c1590dea122c28b52e38c8e481a970c651240d0a8e31f82a2a5bf177c94752dd8f1e202a96dc87b10d94b662ba92d18e3e4ad643d8860a56347ec07352af84623f7a948c5530b014a263df885ea4d30794921526580b601740e5525d835a1f0a929c64508f1493605c923f8032022a919c6450cad488e1fd84e4a423191432f51d18a7615d28e4c4b11e6144c632382ac9153043c33c82da914f003c00d8128914b07ec9484477877211da154c3b90551228e023922291430edc92646d58aba1b52157c1f7055d227e34d92b48d7b13dc35e407387a201ca44ac76d24d1224e0fd9130911f0794968488d8abe4ac237ec6fd2465221e146928890ff1594932487d875649721f5c3d107d521c61e8925290d31e0c32e485d8abe48fa42ac1b5242115de1e98870878b0eac1e242a187620a82218c3d508610fe62ae857687e70f4c1f9431b87a60fe2102c3af063507c60f88204840707c410142a387620a8a216c3d508590c761d7831c862f0ebc18b4315875e0c521b8c3ad06e10b2e0fa82ca90070eac8e443c187560f021dfc3ab077d0f9e1e883e6891b00f48e843e387a20f8a1fac3d307e90fde1e983f687af0f5c24645158abe145228cc55f0a3111ae2b1846a8f77200c3dd4801900620023fac8030fe91fa640187e8835b21a40d647b790d21eda412c86910491fde43488548f4321a43d047ad90d21eb23ebc7f70fad1e6e3fb879a8f331fdc3cc482f90ba20ba3eac87d0fa91f3e43e87ce907b221c41e47df910e1f7a421c887108521ee44a889290a72254429483b912a20ea3f6c8950fd91f7644a87dc8f9722543e547bf91421efa3c6c8a10f1921464508850907f228441f47eb91421faa3f0c8a10fc1216e43d885a909f21ec427415d90fe057242cc87f10b120ae43f882a904321fc410484b911e212a414c88f1051162e446858a90672234419474591521d12436c8a30e891f0e45387448f8322943a247bf913e1d122c5c86d0b1506b63e081ac8f771f0c0d647af8f7e06b23c6c7bb035905763d7815c801b1e34006478b8f1600321b9c3ad06e50dd61d683748a2f157c28b44d18ac21342269c56109a513562b084d488570f54215442f87aa10ba214c3d50851123e1eb848e8aeb15742ba45718aba15c22b9c55d0ae5474e25f91d2a0cb078483252a1876a4aba095c5670255160e2b2858287970ecc1e5528f83ee4a3a94dc1f925414a161da9284a4ff02d493f526187be4a6a927c5e9249d48ee3b8923a842307a493040cd819a0842250c679094148761e8921ca46f0eb491b522987a648a2907c3b9241d47d62a791f4855b0ee4156447b8ad611ea130c1f904c109960fc826484c707e4131451f8ace147a220c3dd088111d62b5847488e715ac23944798ad611e2193c3b7064d0cae1db832a865b0edc196449987be12621c0c3b507010dee1da837a86f30ed41bc421983ee086210ac1f70429086e0fb821a84cf07e413342d583f60b5216cc1fb05b1126e1ef849a842707dc10944e78ad2139a272c56909c9138e2b484e2864b0edc1924329876e0ca28f6c3b523d90b760fd82dc85af07ec16b42db83f60b6a134c1f904d1101e1ed8406893f0f7c24f44df8ad2137a270c56909c10f261d983c8878f0ecc1e3457f8aca15fa95ec64523dd149e2b385268a47159c29145218ace1482292c5670a4915f62b2857c8af715942bd45818aca160294fc3db25794a361ef928ca4f307e493c45a78b4e4a7a96bc1e524bd48662b49218a45b07ec9165221876e)) (q (ReplayFast.packedGroup 6 0x5256082849a89430f7c25054938ed21c8aa48cb29164714b4591534b8ed61bd49a5548b8aba14dc33f889525534aa436054818ef61bba378c7750de151ae18f8fe505b129a6a358a68a8ff01640f8547b8bbe5002707c7ed06e537e66fc82ef05e237d26fccdf9060a383aa3cc31f06f951ce35a84fea8a70594293544b8ba6015c1fb54138ba651e2a00c31f04314dfe380872ea43f0c7c16c4d3b8d625002699c40700c2109268dd2dd07d1324628d9260990f00fca094c4d98f21b02333c1d326fd123e07e8667091d31266268c49190e34ec1768c9099ef51a43e14ce78e56336e2e28694990f31346248c8680ef051403b4ccf901a330e2df803f07cd321e17382ff190d32fe2e2944a99071b7c3484c799002222a626cc49197e51fc6248ccf189a31e46648cc3197e0edc1d982eb19ee514c6708c8319b60b241c18ba699b7333c66482eb19ee514c6708c8319920ed41d983971771320e02384a5096e320a642c10523a9320e66d8ce7020a487a2c7c58f290131e6a3d8cbe98eb1e444074c4998920ed41db93cd05ae19bc67b8c7906063322624d48b19063124a478c749893522c64183051891320e6418305291e34cc1358cff1a35320e1da83b705ae32142cf947304d6320aa47c3b5076e33f2a45c3b5076e4f32a39c3b5077251caa3cc05728f1522603a87970be1211e3dd8847283551e623183f6a8eb114c21052f9856e4be269bc091085921ce41088729917174c2f84c7f98fe1d3e3b0874f0cbd20e641c842c98ff31fc1db83b925020924a3c8c8b1986522463c4c8ba8f231fc1db83b925020924a3a948b19160bb469b548b85f2522aa3cc3b718fe0ee42ef9478a91b19b42d4548b85c251d4643548985c651d465f548780660fa43ca8074a8bf0ed41db83b904c6517c1305485a42a0532a41c5c50e561a32a40c59f0d1d51fe63c82e9199151f63369286a8f70b7c6645479843651de007801b024d51d61da83b707720b5c16a85990036086aa39c09b04d151c640387890be151be42287c2a8db186c216546b89ea13f45334a6994d227f42798a70a8d3158c06081aca8cf27b419e89f0a8cb0edc1dc94638bd201a410d54618c121ba2a2fc5970032086aa2ed37d0305516e0a48076a8b3174c1f95457812a186c21754558cda1a329a9ca4f05722e2267fc3b50772512265bc3b507724d4a63fcc7f196d33f633782d698ff31fc67e82e719fd514e1db83b30dbe0d92a28c80d07cd513e0ca91d4a89b1cac348544b8cda1cac34a544981360982a23c5d300ae0c6a939c5d324e5511626b9286a887010c682c105024d31fe1da83b705ae4f343378c7f060a3412a20c66d24c150fe1db83b900be084aa0dc4f5283550f61d686f70f7d50ee0fc81f7055950e624a84e68cef1dec30586588ce719dc33954378dee1c7aa1ac78125d550ce0f58582a8631d243ac8658a78b14b437a876903aa4d741d393c4a85f02d40f1819aa85b17b4210542b82de1c2c29153c78ed24f1aa11c77d28454c463bb9310a853055c37b837290ff07b443f54278d5e0cb2a12c7690a5a0fe2a11c1e70afd50860f586e0a6f7077c23e937aa83f1a7c09a8204a8230d7ca0853598752096c9ac541d8a760612a0dc1310d36134aa0cd00d1cba08d487354178a762da2a0ac2391fbd504e2df83e8a8231dfc9215327872a4c9aa07d40f28223fdc11a90d0a823090c11e8fcca81f38cc72782371c215036a0387e910d548e604d81f92471502e29a8533181550260ea81590a5e4bde97b8574a80f0d0c097869d04095016a028eb305063a02a02c28f05123f32769ced305023fe2a01c4f509f630029ecc157072a1bdc9ec5401827e139a9ffc1db02a14ff634d86c0a7f7165c133410d821a04240e553f98f06489a9fbc1d907361dac1a383c0a45f0edc1ac922ea7eb0ed40b181caa7e7058c1bf53f182ca10e429253ef8e8e1c1438491f30b512fa65f4847d14c14fb629b84f925454fae05a80f2a7d319440688478a7cf09d465e53e59f9e3ad413a9080a63b0e1412d931ca5f3096c1c286f902b64be41ba93e38fda1fea9f0c09b27b94f7e04480f6a7bb188c13253db84ca027c04d80f4a7b31fac1ba53d78aae1cca9eac16325094dbe1988a3aa65719bc9b751fb8cde1a4a3dad3b702de4cac1bf414b817e074423e935d23f6039206cc0410171035e0ab83ad03a203640bf80d701b61ebc3d4814a81b31ed43d887a90f1a03640a553d38b8a1a3a9dec65127794f4637a871ea79f1eb43f353ada75a060a9e4c53703b64f229e6c10305a94f2e09f84e4a79313e49e3c575278b4ad438e53c38fd21d12968c76925a14f0695d82b0a77f0f7c1ee8520a77b034415853bb83fa3f329dcd20924f24b829dbc43b02da14929d9c43327651e9e3d3817ea76b05a40e553b38e8e1d2c29293b183761f229cec35924861d243a5939ca75f4c940c253ad8f6e1fca993c1570dee4c9c0c253ab8f521eba9d4c04724194e9e992871ca74b011c05c532da65a06129d1c1590a2d4e860dd8524a73f13e4530539b840e0ab4155875927354e7610382b12737070419552e181a24b829ccc1e726a94e5e1fd8478a6d30ed49b4526580864994014539587f611ca9c9c04327234994045538fa56a15d29c6c1bb01ed4e2e3fe83c4a713170c349530b8dfe4c2a965c1d509f2) (ReplayFast.packedGroup 6 0x1d641af86eaa9771bd4a5d53c3875e1a7c9e1941e964f0454593530583c64c12ad3c7690a6e15d2ad2c5450af5568e13f82851d1d48969128150ab4314ec1d0955eab3f04e424f4e699cd2090c11b8e18ab3b06e4196559b825e54ba976c1d507224bb2accc5250a3e05a49414e69a03e08d4734559788421094280929e9e8f1a6c26a4f039e8e3c0a3d3c1cf0f4e0532acacf2904d63c32ac9c5470a495646103958f86ca095aac6c0572b171e5c64553aba7560532ac4c151242a1b02ac3c13f065551fe141826b2151175e2eb947eab0b05649d793d0a99b1d2c92d4df99bf2381c1768e4a830f061c0d0818882a71574a66941c829f054c0d1814eab0704749595581834e060a928c8910e35492629d935d24920622155d29f24a20aaa041c16701052d0619a8b40aaff09041138fa8aafb47fc89f53398ede3fa280bd017069e0cdc4f6501794760cd44fe4e4f80ce0862714d0171c9e08ac7145017848608a482a4fe983b24ce2781d0171e060bc47f4557b80ba139aabcd02105123a2aabbc54b0e592f4e55f8bdf09f22f4aabac069042d3826704822b1c4155ce36f836aaae31e5403d556580ce559263cd02b04e23f02412c4f714391eb602a955288d71754a6187c50be105766fc8e24823340841388fbc81f70f0463c86c481271a74a45406f8d021d9c05f856303ae1b0444488810f5a20940d6943d0f7e05340a8846b01f6024c37a8115023201bc0ae878aaadf076c27e869d025e1db4ab7539fa73e29c2ab7c57910c654de3d487e5110a54bc0a682f10d81547ea8f9536aadb1d9c34086c0aad7037c7474fa5a05208ac7d25569a416072aab3c05f00ba0cb2a54c00f29513fbe1788feeaacb0c8410c556381c2521aab0c11b029903be0e080eeaabf419491e88028f2f1e5c03a555d83d2490aaadc0572aa5556600f80b8aaaf1a7436255538066554aaaac0e12005554e03a879510e155461d28b8aaa9f03140f180f6801b024400654e5a9ca01d2002c5d50be221bc43a91ff101a00141f3554d807251c6a3883e6aa971acc34855498baa17c274ad549050e0a1474a55499d060a248065547944e0ea4500554596b20ea45745543814209927d0c22b1f4111de9288476801b07d400653ef8ea64fba106c1fb04191e860ee87a09143168c45055338d5254caaa0c03907cd522e3b3948aa83b0754a0e53c98ed24f223dac70b0f69227e278889eaa6b12f4a9a48e783aa239a56dd2ad15b553fe29794fe8de30ed4378553f80720fa2a34c3b128d1502e297940aa5cb14cc97252e983ae4ba244ac55d1129548609d9520a8731aa4a1c5429872a50a29f8c54d27e14d7e0e9935ea6bb07549ae530b8a964c2a99fc54d267d200e3b88802aa7b031c92951f58ace47d2a9dc1af037603d2850c27f04d64282a9cc5b110e154dea07823304823882a9ac5bb07d1192e3258260aa6716942d191f90052100c2725531886e032c23a53cb8d624f2a2ecc5d90bb61d8aa45c4f7291554be34e8318aa5b026c04b9206aa57196c22980f2aa530594291552783ce15f2a92c2f905fa3892a91c7590ea619ec955552184160caaa8fc06d281e505611f8245282938fea8f8ded9bda03740708ebe9bdb37b406f8e3eaa3f443473280db1dd15476a8e8f4905ce3c1aa8ec2ff05d23faa89fc5d503e13d1e7a382ef05da3dba7a3cf47060a44faa8dc67305b554660ec814c91cf14bc2ba48e591ca239c2d453fd89e24ff241bc859106d545e0f081d915c1304e2ae856118252c9e541811b164d545627c85391f0d2c3e587811d022a2ae2587ca7d02362c3a56dcadb15c22b6c2778c1286130b2418455138cbe5446129950f8c86086a324c6490b5154362a28433276616040d781b30a4a1d4c3e4550b83da1e142bf55098136099aa83c74b0ea61cb2a82c7730dd14ed62b393b4aa0707ac07a54ff82b253faa80c1df08fa5092a7fc1d503094d860e99360a9fb0cf419d8ae0a7fb1db49fe54fb860a0bc466054f98086049aa7bcd4305da3392a7ac66f243d53ce337868ea923524459254f185ea3332a77ccfb05da3512a76c4bb095e36fa673c5690ad6339aa75c10329c553a612b8218a9cf091c94754e5a3fe1e4aa71c047024d538604d8264a9bf1b7c94954dda9ba0b841798d3ca9bb351c1738d38a9b72f9429b8bf8a9b316cc11b85f0a9af159c2b5809d088134ce699841ca9ab21bc2f74de390de1e1c9144ddd9bc6377438b8d70a9a7053497383c0a9a314d4a67c53b180953363dc8744a997007c09454c9803e004409354c789162f9aa62c103024152de23194b6a97f52fc40354c38baa015411881f0a983188c1334ce799724a7c66b4c898cde339a288c1e10ee20f1491e906487ab32241778c7c801b0f5424780fd0019143e288850f24b9123e286848ea97f1e242f754bd863e479aa5dc8850f81500e27e9402a9731d340db83cd06c152de02c85d707ed52d627e8bf0801b1e3c006528d8ad2159c24d928d0036166492a54b3a59a15d2594c5650ace2ca4603852f181552c62b3856b295f028c3158440a95b040ca55c66f05b552a600c80b8a94715942b394a2a94f012c09354a58206049aa51cacf15a214bc54054a18cde1a52150c0c10541527e4258806a93b1d7c3a6865ea9374d2438e5451a8a221d2a4cc5690ace5252a4bc66d2519))) (q (q (ReplayFast.packedGroup 6 0x454502429b85720ad43a5834f25ae0f241ac8a012c6628720bfc1db0eda13f4a9b88630aea14a43e6812f0d3a15741d8811502fe053433e87a52a0e1f8431694072b360a6414d82ef0f5e05d414a40d780de035c9ba87c082ff04540e786c12b82222444181a70f6e1f740bf828106151f0615c82b51446191452b856314e61d9c3a5863d069e0e9434087c114721a743ef925123da0a0c52082c9287a1f6c18347df869e283cb148a5e8f831d2cad640d781ae01bc323937509fa1db40ed82b90e9618f45bf83c9065e2e341ac87c1147a1a7409795f114c51f0615c83b10fbe13f43b681db0aba28dc34e95370f821bdc51f4b8d85720ad4ada87df14392dfe15c874b23da284c1a787df1415035e03794cd01ad2dee29781590da92de614493d095e70f7ca1589d881af0d3c15c963301ad20ee3a5875906b20b3c92181b10651035e27e876d03b620ec531406f80de191cadc8af312a6255432086450c8616a41a78b8f0ac62de45bd812f171a4b5c57d811507461d4c3a580a701ae2dfc1e681af250a0dfc1698265013600440908e7096f3191c579806f0e962de45c6d25f145d2de615f95ad16752bce03792d70c8e076c3b684fd16f20d3c5c68af30d3a04bcaf88af6971b01bc3238b790e96497c96b95ad1f212de61a7864700de496c92f96330c8a2de451696031719496e92f834f0e9656b4b19876d25ae0e8c95982bf145939de9a08afe92934d0457b406f8e96496c037494789fa5822037c34f0c8e1d2c31e8e772bfa191403792c314062bfc5798afb03be024a037ca2d172a251c4a48b9916f22e3427e83af0d3a04bc23e806eabfb57f4b198ba12c522dea73bc6470e9639dcad692c31f212cfe59f8b3a9f23280c15f8ae49cef191c0b995fd022e1a4409286470d063e44aca93e11ced57f60e78b9517321db4afe56338eda58ba959cb3b16724acc57256318c4a098a59fcb392b8a2cfab17c4fd03b614e4959811706ae41dc1428861034e1ecc0c05277873a045c2999276ac5b04c434d84fb069e57c2a42d4850d8958a63b396289f2304943488f0d05063e42b15c4fb2be158a60e784fb022e19fcb0855df825e577cb148a07141654bc341811b0fc61f741845629abbe0b2450352db8dea4b6aaefc1cf025e1a7408a95f1029a28fc3d282c92bbd589e1388fb49da7501476956258fbe2d9ab11c4f715714ace83b81a7022e4acab10c9ef02ae560c4fa5537825e1a74a9b561f91ba0d0c4b054938a12107a3efc1db0ed213e429b857510c221ec43187df074a046c343949305060c2a9e7d3cf283d5876100941ea79f4f3c9ff561b83a60e641e0561983be11f42bc561782b21e3293bc1cf24ee0f02b0ac5450a45584e08b81d9074214f443e92778ffa1ffc3d487b724ed5846097869d2b81583e0d884e2ac1b02d42ab863b0cb6117c20c80f2ac170ca4193813b042d550e1bd954306f952ce3b494b2ac131da408a853b2b01581e0e080f6a7ef070407a4c4d86aa4fdc3408c4c81af0e3406b5605835e0f32b01c47d2add4c9629e9324ac0318ec32d53d78ea61d2c9eb42b382ae0e3415955ff8a0e5082a59c1db09f2046c29b94b2abfb13f441d548b83b6522aafdc62529c120ee1d3883aab03073c2ba886310c21ea43d99277ab02053241dc53b0d0249dc2ba44cb89f6506c265883b108150a62b092e50dea214c43653ada8520e540ab93acabf3022412b46498c9a1922afbc7670cfe1b02afac7610ebe1982a69c34729a5485690a9518abe713a43ec54d383b2534aaf8c11b0d065702a69c1150732534aaf7c3df07b6137a9cec1fb07be19e42d4485586b24e741038854abdb183c37752a98d064aa2aabc33d2aad57ae2a2851eabd30b3c1be55e7860640b2966c2f11fd541de27c81db022e4b341ab4fa5a0ee3e92af2d1f909c941de11b9076abc70b1c33d5077843e41daaeac66d0d251b1e28387d88d871b1c39d86c2aba757545c55071aba60ad415b8b50823341c408c55e1823a132aaefc7e12a5d2cf659e82bf056a28c259ecb3d05722892aeec6830d022da293bc86310c2221443d86c10e7e49daacfc4e52b3e137aaedc09f04c95766aec82b7056a2d62aeccb8b057a2cfaae8c5270372139a838c2832ba131e68388c78abaf1bd40ac93258e3a4c940c155d5971219fc5c155d397060af459c55d1a15a09ac81055c9aba20ad4ae455d1970e0af459d55cf873e0d5443e538fa71e50daae6c88510f656ae34095aaab97572c15e82b51535572e54282b71515572615b8b54ab2f045457550afa15e0af415a8b88a15f2cf415b8b56a0e309ac14190aea03f0224acb4e2d846e087c7164fa19f42407c10f9070a59f4c6c9674fa1846e3e82ae3c243045208d47d45597ab2e094aae2c1db291619fc39f93c8ab8727ac15b89f08a9f153c98755c1a90a1b02adfc187264a1c8aadbc1152b6d034e00f801b01a556f6ade95bf057a0ad451455bfab7a285415b8a18ab7b0afc16082b9166956ee09f832cab73181431c865aab6f0e9c92455b5967e0ae451355b3839e1d9c29d84fd2b634e3ca4955af826a134a73bcf0d050239da928c74b0c7a47b496b8a4114e61bdca1e868124a156b61ac83c89bf3076c0eb8a228f4f055c3d3415d9bf20572ad5c71b0e7e1b02752d5ab1d0209ac75255ab850209bc7d955a98e96) (ReplayFast.packedGroup 6 0x43c24f4a439486293c1a789f094870d1c1a489fc946b290ca338355068628d2521d36f149d29060d78580947f079c3704a3da48606c419549ef9cca27bc8a84a3b8ea61d64ae84a3994fa0cf453d4a37ac3e0cf446c4a31933e0cec4b64a2f86ca0942516c53b271d020e0b5808294534f643fc4a118652091c1964a078ede0f02502cb13177a0e545f04a03824a04422f0c5e1080d27fe7f78f0a93f319bc16c49f3818e11d207dc76f01f501ae061806a93df050c7bc40ef836203ba4f6d521114127aeaf795e4929347644cf834f11b923261c1839907362c2a455c1b12c0d06261cc961b26fa0622444c5b72aa50c2e31282648127183412b406f812601bc323830b26ea572a41dc4f115991f760dd852286174cec323806f2b720c2a06bc1af2719024e04982b500de191c3a580d70fba20ec857955d25ae0cbc5bb93512c4a2dca41dc7dd268201ba3eec0d700de191c3ee933b26ea42ba3eec0d7164e04943208093056a01bc32395b90d220c2c8578b7716ce07a434393db2b290c2e34886450e96022430680f304a6196c0fb8453016602b480f8425084214241ed84d708064aaca91951305a200a206bc06f0616583406b4761827e4e7419640d781ae0c2c04982b7056a01bc32387dd20e22ba499e87612b911f9e850900304da3ef23eed33b06151f061678364861701bc9ba87dd01260adc0378647061657649a08b168617024c15b874b06164a441d287c086170e940378093056e1f04323830b268241c2185c093056e1f04037864726820c2cae447df89fa13ec5e847dd80de4dd40b98093056e0e8c3ee8bd5022e2f5434881250d063d6a3eec093056e05cc1d187c18d222c3c09286811eb51b0e1a19628812701bc9ba864701261b0c99d90ae8d87024c03786470d861f0415e863b0cb658343068ae48f83583457a46c3812618ec037865b0bda4cf432386c30c1a5722361c1cf0c761d4c3a5876d09fa1f041aa839d0782557c3fe8529110a1cb433e86c28f832e0c3b0c76d069e58ba049c06f0c8e024c857876126822bf23b0cba317120d1c3b08b9f286613a4b098b968ec32e5c27c83472c25132e0d893f68127024c0378647099650d49a885290a8a2bfc57a8af715f21d9c0ec839f2b9e19fc37a949a899701bc04986470ec2132c73b95d88ec301bc3238afb26825722265c09300de191c26582bd06aa0e7c59f95c51291132e32087532ba62e0c57a81e327b6132c9f98b7c89971bdc1c993c8812701bc32380930ec250d4a1984e90a5215142658b8b17322e743b7835524ed132e0e787670752132c5c18b932b9e05643ff87fb0f6e21ec5bc818489971d9c0e781170cfe132caeb8b848ec32e1c5d08b9509970d543b040938c8e024c5c583552c662e62049c1cf0eda13f429d857510d62004ae788610f660ea4ae98b832b66045c144818680df191cadc806f0536132c15c89fd115622b495580930f824c244fd47c1a5ae279c1d1863b0f825882049c4cb00de0ae432289f30ac60ad44f489fd0762191c14d863d13fe1d9c9b389e7012627ec933922f065e27b434e89f50fb221fc27485452bee52ec4fc409380de132c15c89fd0ece56e445588ad25560ad44f48647053607543d789ef107627b480b809313e91ebe29d93590f5e1fcc14487b725d9132e323806f05362a8c26592631541132eadc88d511ae27ac955829b09964b5c53c83a30c761f0454c81572b062a7a3e0c7530e961cbc9b2866f035e4a12265caa509964d9c53c44cb83be191454e847d0752029c924811d153d0a6eae182b905822a6a037c64700de0a6c06b8b3d0c8a132c1d882b914b203043e087dd26a228423eed22f147604bc933832f0ac6073c08a87d910fe13a42a2814d14da1f36b0b87a48f8301bc323829b01ae132c15c87c126ce28423e0c06f0c8e0a6c06b84cb057229d453887692b72232446592ab167a0ea429d8a6109f2045c1ab958110be1fac9ac8a431076405a3d7c3a926b21a5e34b94368997191c037829b01ae28c4931864717462e7c265936715f9132e3228b9108fa075c05395b6853756e43a9874b029e0a6c15c82b714a222f445d876725561ebc526935114120ea40e78a47022e14f433f95d7149615142c081af0a46124424484cb14911ebe15c82b714a20e94523830b869e571214dc14f053628a45198355073e0c2c5179351140628b43b0c4fb2c250c2e1aa95c514590a6e0a795bd05822e2c3b3829b170e4d4457a83a9014e4ca43168b8b2ba62e0c08b853d2b7d0a6e0a782c117161d9c3228b812b7a13f4b0c886310c2221443d9551069e56ac0bfc60d0c5a196a037c64700de4cecade414f829e28c41608b88829f0ae415b8a4e80df01bc323933b167901be984806e81af498c037c0d724be191432080d700de0ae4323814f14ae158c06082b9056a288c96b8a0f074604541d887530e960f241e68359035e28e40bf96311482096c1648f21279a42520bfca39025e0d3c0e7837f250a099405182c7245a149cacd8a6b0fce05640d6414f8c8e01bc06b829b069e13f43b686430c824b5c15c87610ea61d7c3a5875907920f341b381af029e05fc5028a070716577a0bfc34f057258cc1d1817f146d053e1a784fd0eda076c1bf928504ca006400f821b05b219bc3978731243614a4129857500da218c3d49537029e)) (q (ReplayFast.packedGroup 6 0x1c4429f4cf9a5ba0f5a63bd5191b12158c2af9575104e2044ac18c7719f255e46d94cf9888a37841478cf8ab07114c6f09581088e36caac0c5630abe184c214557b80ea1e6441854598ac61584a2c5579812210aaabac5630aba11faab8c105005129b61ec83ed14d955a62808becaaa31e042bd553780ae0fd2a9ac5630aba330ca90c8090901546667c943b8ac61574a1d55158ef20f227c1c40b1f05544e344868b0c91541e1db86a70ec54f6e16093daa9fb191c8e151d78c0617e42d44fa5a3ae086a75fcfa51d7d519e35684e4855b191c907946705590b5e33982d6a9cb53944e2868313c95396343868113855336ab4920ea98700640648219241d19d633a86710ec552ee35487630cea139aa4dc6dd271151b63c192d2a8cf0324133543b998650e6404847ea86f177c10c5407890e20264158808a80719ac3348762a7ef07441d480a703094fc637a85310e314f6e0ee839f07854f663bd92269a9f07741608385078504461be81110e161c1424c42a381820a8a6a6cd4f1a9a072a9e4c7fd0ffe210c4338f472c32322c9028576a71f1a8c35085a885870d44161538d8c1a4d329b7c77b257e1a8434486eaa6771a6c27a86c4a63f1a9498ac3fb24464bfe0e08478a5f31824a4052e78c8a4ace3c0865e858701c416193ff25ce48ea957c1310d361dbc1e287fd0f52210c4429519283612d43604f47826213d47a352ad8efe557293bc3fb27d1496e344950480f71a94272407980f6000403c4fbf8efa141c2bd4f9189ca27ac05791e2845f3e447df823b045e3e52310c62108814926aee9248a4a350ec01492bb00be0ac2924cb670d0e2dda82ac21f04664152917c1dd078547a6298848b2381476633f9108a1e719b424c4f79872e47a25cfc5532a4d2e767bc8b9f173903a698a80e89d333a64879912709923cea7c8d0d11f223f3288bd11721ea12cc79e47e383a20ea4053958486e7068c0d087e286331ff43fc87e50fd60dcc18c51d18bf6181437d51cf8ea61d1c32e51cb8c0617e437d51c98efa1b828e1c60b22571dec32f5119816a228a5e7c3c7176f06cc907417d82f205f47974aa1961a2edc1ca8bce940b2a8450250ef854e3ab2588c5390a562c42847cec304ea423a85fc5b12a8142b60f092f8913f14ac44f4c85832a3212850c6ff2b2542461a1959aa10b00cca9a50838efa57fa2a7c6ff0a9d41263589586a03f17a4aba5017827250e27fac70727e1143e2af850e9fdf0184abd4fbfa09208847ef4f91844a40ea7c7c76d0ae93bb6317882910f139ae57d86b90d7644a2566cacd181138b67168e6b1dda09d48104f83888627ca7bccb9d097a12fc7a04f379e7e42fc178912a9e43473c57f8e8304ee3a9a57fc28f15fd1d863b092189cef3e8473b4f0589ea2fea75fcfdb223a08948234eaf9fb644841828f38972f2e5c7574eb1808657d2756c05f042d37f66fe8ead17a609e474684b11d2d3ab614582731d5a12c47584ea99cf209e47c94dfd9d5237f2757d1c309663e3a754c27305163aa25cbc4b109922e5c1128f82972f12c42648f0495fb2e5c57e91189ce339c48724e999d323d042618f309d33131c26290f89cef3f5c8888225208539c67e78225207939ae71690ac976b178c10a4b95976a2e52732c4ef16d9398e56d8a8f16ce13f45b24e619a761422721ce3321a208c481d4e2d9c5a09dc98f4e2d9d1609f47de4e2785163aba57fc27d05223ed257bcaf715fd383e04a946c9c13088c03a4e07895212ec8e04e01898212e42538f809bfb3edc13c8e8498070a2c1398e9897a73f247db84b11f7d2f16a61802d00aa53925dad5c71c5a382210bc5e3042d137626e852697472e8c6fe8e010962381a5d1cba3099212cc7354ba39cc612d47304ba1a11609dc88f4b9fa242132479c4b9da1f243c42608f30972b2e747218b951c192e765ce92af1f292e7611e822320912e66721823b1c192e5e88c84b5099243ba5cac23d044a389a5c9c81d08592e4624581171eed2e3615b8b369717391470682771c5d2e2684790e504e63f7a556c387155926d656d89b495530cf45544b87854e0c2a4e0cf0702863fd24dac9c1137a13c44da4b8590e200ccab84a4b8cf2292a5c1c03100f52bfe57f8b1296ff55e41418eed050255e25becfd7051e3af25bcc7592bde2de426f4b27a226422413b8fd6961f2c9c5874b79892249c259fd08304ee3f4259ecfd304ee4212593d1cb212209cc7f04b0fa102439c13b8fce95ff0e445de4aad82ae199a54ec343174928e61a19610946f28dc54e47df97a61f7c57f4a3786aa28e2518d4fd14620d5455647f5946e1fd2585cf8109623d92584c5bf0f592c0e75f8fdb04ea422a57fd623157928de51b83552c3d2bf68e48f3695f7433488e86b722412be608b951495ef0e741c28b08959b300c2798ad2954b10cc23a483ba8064ab441d8ad095470f6c1ec841e95432a841c483a116112a865e2838716652a76581833b150528c6a7e8bb48feb28c447747e38fc654ba3f4c3ad0d3a0cdc16487450fd21fd454dd52f06e7069c1b94a998cfe13dc29b93c694f7154422f4a79874e294253ac53d25fd29c63b384fd23a1251e1a789468fc7383c3f146978d2e4d5a536d06b0b5121de1c6838f162d1e8e3d18876831304540c44a6184ae0c841294a599e9a44b41768ff29497) (ReplayFast.packedGroup 6 0x11146118c6b1b4a027440f8813105231cc61e840d19b9308e62a88270f0e204461b809d184530de20b85611a3230da62ac41718aa207c4098c2318e61024a2c8c349847105c2b08c23288e10246314c55882e3152a9acc6f18e6310262acc5518e6027461b4c558ac61574611848101c2315268cd44708123632639c5630aba54d25f6c5630abe15842ae950929c24c0c9048bed0a022fd2622c4991ba2158c2ae8417188a10246cd9459102a20ac68c8480893331dc2b1855d2b06126425c8ddb08a2110c6398dad013a207c409882928b212046cd80dd081a3112ac1c453089e111463b85630aba126425c8c6f1b52027440f8813105251642408d9701ba1034620449998ee158c2ae8499184156063be857a984b30f42608c24aaf332bc2608dcc995712e42638caaaa6f20ac40a553581ba1202a90c4272b25535601c809d103a0f9aa4fcc63184610446354da198ca36a46d08c85193d3496a2c8815090b20ac69285630aba037c24244318ac6157c04a861b086151ce2b1855f0ac2157460683fb17e950ee11e85630aba11fc414882f10f221d42fb85f10d02162431752dd8ac61574ac0847f24c320a440f4db38ac615842ae8bef182619143bd86569a5b1dec35286e899bb51646c945418abe15742a04c218ac21574a394541897215021ebc5d328b21ad43c394d480030fb41eb8001184233742248d7699bb33442e08d2d1b0930861eb80010ac615746c38c2119ba209c23f4cdd90225604627c44b1aed30860008d870cca317a40bc305192d19961478cd087af00041eb8d850b82361c66882831a490f5e0008c771b06158c2b0855d07ae35fc35a84b909fe1266610884c87af360c2b1855f0ac2157424c8d7b0cca12b41eb92dd106912666c18c4f1b1e16442b18561102e51646b984d70f1e126240bc5910b56361c2268c5f0abe157440b885b0a8205e466e8c969b1f33446bb8d2d9a5a3492698d4591ae534b62b1855f0aba11fc413882f102221d4214858929b134a64148480989f16446c18cd1098e325ca228d730ba6313a66ec591288a35cc2e98cd1189f51643c3886f29b234922d5c5630aba14fc23f8d7b104e20b43c3885b28b236246b984c70972325ca228d7e800331dc00085aa9017158c2b084570f1f10cc5f145ab8b56158c2ae943907d7330c1f184c319d100060008c770b2216aca1d83eb0072324467783e7100a1e1c4089459013a337466a8cd919c6146c26b849887d731dc2d583eb0962561c3c7880b07c5312e40a878710422014215800307cd0fae63b80012876313c2b1855d18965164a9083ea9a2315146004c918ac2157425e86b507c6527c27f43eb8b56158c2ae83eb18e350e41f14c4b8ac61574614c815184320ac23f43eb8ac6157423f85910b56158c2af88271052204440383e7000610ac688959508963684a228d8c813b158c2af9578800331dc2c8800118e2170469688051a52204404e8c451852560401f83eb186e30e428d9261060a309204ec8071052201440885630aba3084ac0848101ba0274627844b19b1027606a8805102256042d5803319de164413b8305013a319c6488c4a813b0274688c44b193d0276698809d01363442648cc9118c934c60ca93a49a5b16ac4388c45185200fc92c4d299016216c6948c451882130c6c44d29900a1e1c2c885ab0ac615840198cef1a5212f426184c91b9a370465794452a6e365a694c80b10b616ac6108d892a3203846944c21984254d468cc0e11a6131c62d58c4318e23764261951901c234b2638c5ab006633bc6e185910b96498465884c90c0d172e2b1855f0a3636ac4388805102256042158ddf01221154638400198ee346431680010b95181e2b1855f0ac215745f28bff180a0fec280841c800334642c885ab0ac61584000804f00c2181c1f1880510161e1c408883310b60fd4ac095871b12363c6c68d971922560a303c00100c2013c68c85630ac2130c26484b10c0e20143c383f519aa36cc6c74607998649646748c7b19ba00e46428c4e80030004ac180430c0d565625e84c31b9a36f46488da48c0f181c04555838ac61574a1d8c7b2a4350e490e52dd905211fa6c4c55f0aba362268cc5ab184200fc6778cc3100a20443c392dd0b823714a908d19060a32ca68cc5950b26158c2af8043020a00a4046842b1b5a02740518c7304ea3462a90c5630ac2013c03083f51b354b766108cc3100a1e1c2b18561060a32c496e804f00c20fd46cc52dd8b5600fc6778dc30086330c405885b100a20442af855d25ba3764261854102e647f296ec5950b2616442b1855f0086041493080290a3602342158daa99df12c496e4c21ab0633ba000c0d50002013c03085630ac21574a9a8481104e1e1c1fa8cd4800303542c885630ac21574aca84bd099212c461095350902209c4148787100e496400083f519aa31ec66e944519c5308606a85ab0ac61574610952107cd565606a85ab2a314b761f492dd2b0d564e6ed8c73089636b2ac3c55f0ac219941eb4c21807e3084ac1c5c119e554662b1855d090220241f14c21807a00e401585950b26156c6108c71196203b40759203015a00a241bc0df1a4914fe2af85610cca12b429f883707ad14fe2af855d0e2212b429f4de1813a00a267cc09b00510fae2af85610962199467c83ea9b670c14a218c9a9b13)))) (q (q (q (ReplayFast.packedGroup 6 0x16ac0d881b303ce139403d875908f22f945e48bf7158e2c7408b84fb103916ae8e486e10e921d2c3bb84e525fe127e2b1855f07ae2f9209ec4bd1b0904262ae855f180a12640008c770aba157c2b18bf528e64fa45cd8561181a4f2c5d989d107be54c42d581c1021247e409e8479093e0fbca87841f239a010c5b782011e2916aea3392230eb21aa42398435886a16a224ccc770abe15842ae8665106612642d58c0c909321246bd84c9194921262588a3a8c5f11cc23a87590b97070427344998932000c63b88490b9618bc4edc47308ea1d4c0dd85268b97212424c85cb08e6126442485cb10b2152c4ed45cb9066000c63b840f081210446c28c430b76130c2e58dd893b721244198665000231dc2b0855d13b6277e3438c1493b70f7c24885050c92276c33f89de9843152c42c4bed8dfe149a51dc4b5192d21e62a58c1490b311cc23a87532741213e28f85210ea64ec2426c16f266d2126332883318ee15842ae856317de14143418bfa906f152c28f48338cca126400088330ac6157c2ae8be7137a30144df83fb103e28ec2488648906719942b0855d1801208ea868bf28ccb141c2808c770abe15843328c0f0d060272332c501093231dc411950d0ac6158433248238eee208a1ebc5630abe0f5a411c5471482428240fc4730f92135c20281bb0e0e149a40bca3b08e51c1e38187070b511c4e32287c88933158c2b0855d0e2610cc40b8bef0932141c5f844998932000c4118dd90e2610cc2b088170ac615745f7887f178e13a463b881f17c5208e38984330ac2205c2b184990aba2fbc43f8bc709d2000c63b882317e210545f18ac50f1e2072411c5610aba158c2838bee903f15842b184c7158a20761aa880a902f205c38984330ac61574280850517f5205e389843318ee158c2ae85010d062f9a3c7c4c9098e360a389c4990e2614043c7480b8e8606940d5873d29091e3e2af855d180a157c2ae878f182e1a0c63b478f89321414389c5610abe1574606887f17ae13a40018c770e26303c04e855f0aba1584606874303561cf433f8c110aaa2b5c595811706aa485436247138abe15742b085071819126663b855f0ac2157424c8713181a15445ff8c110cfe141c60747138ac615842ae854508662fba332cbe317e219fc5f9462f881210442078c431b0a370c01985bb19dd181e3a181a503561cf490b4499893231dc2af855d0a0230142d5c5050d06305a2a0c32f0a7f0d0c9108bb2893331dc2b1855d0a8a152c2198be7090b1a1c5fe4443802a009409144318022532a1f8c5db0d5216a21f5c7750cb90f5e5fb867f17f1000e1eb843118ee000c1f583f118be4b7462743f187ae31dc00183eb0cc90f5e1f8840907ad10c61f883d7081231dc00183eb1b0631dc00183eb0a7e35ec2d586791a7e0bbc66843f198ee000c1f585630aba0fc42428d7287e3000c1eb8c770b5e158c2ae841708fe209c3c39459186a50ec66a43d798ee000c1f585630aba0fc496e843107ae110c242cc2928b1110e6b984431b1910c62b1855d08fe209c416878710b651646c484b91b250f5e2d78dcd07ae365a1f8cc7700060fac2d785630aba0fc435a847f105a20a4417884f10f221d461085ef0972162431787131aae10342188c41287633a2218cc770b5e000c1f885630aba11fc41488790d6a20bc43a85ef0b120fac96e862f0e26355c228844319b20a3c63243f198ee000c1f58d7f0b5e103461e943b19c50fae2d7957525ba324441388290f0e201ca2c921d07c6496443884c3096200e4a4f8da108960faa001cc770b5e12640018d87192237441f884c3099212c46ed8cb31b8a10c426b8d9b28b21e1c03288051b5a0f9c01c95208863041424d851b190a116a1f8c5af1b0e32446e885610aba0f8c402878710665164ac38d9b1b8a135c04e8d11101502762af856117fd000e24c8003090a02742268d8e813b113422a8c770b5e158c2ae8c710b5e130c26484b11b5232bc6e0806528b2365ca22859f08222fb46208d1710e2207421840658ac6157c6254003890a126463b85af0ac6157c032809d07e21504a2c88150f0e208440283e7000600e42158c6487e331dc2d784e90ac615741f8847f1052201c1f388710072527a04ecc5f1aee027440f8813105231cc61984111a61150663194d51b190196242849918ee16bc2b1855d00ca31c463b8499090a01942f685630ac2317c6928d73082230cc63988271066561c6bd84d70f1e181a032c4490a82360c2568d7b098e325c0828c5f0ac615842ae88370902209c3c394591ae6135ca22849b0b3210cc2088a5317de07ac0788065080d15062d784c318de00e41f38805100e1e1c41494592a6a10446cb4485893231dc2a08817089212144118d7f09863732411c5af192212e46c148178b5e11646118c9118be35dc04e8823103e213c40988291842516463984c1094e35cc6198c971af6010c8fe854d0aa651ca2a0c5af08aa11344248c911b0612e42a08047102e3342424c5af0bda158c2af8d7f1b4a3734261860707c64c0c4028811085610c404694c11a2915062d785630aba32446108d771b06212442688111056216421884810a82343406a81732419121624c8c770b5e12146bf8c6b2a32037c6934485893231dc2d78c911842317c242884c984735fc63594d51b49126624c8c4508a6) (ReplayFast.packedGroup 6 0x151c0d991ef17e5121663b83f50cfe019408485630ac21ddc41143f58ac615845f1813d80ca543408440ef80ca042424c874b2b490196084849918ee019407783f5103a1c4c2b0855d00ca16ac1fd89c907fa13fc1ef83f5000231dc2ad81c708e204f494386710d061a1c6099257182904f600084990212019427f83df018e12141fa85ab18ee000c077813d082630940708b9c8b57019463b8499021203bc1fa881d0ac2157423984750eb207049118c2113bd13fe63b8499021203bc1fa881d00ca276c63b8499021203bc1fa881d00ca213c2948849022600042b0855d07b60fec1fe89c90e0e0f5ca298b2d0b5621e21fac0650ac2157427f83f48b5715842ae89c9034a21343e48bc30eb21924af193ac87eb0fd403284990ac2157432643f580ca042424c80010ac215741ef85ab00ca15842ae84fe81df01940848499000215842ae80ef07ea13fc1ec85610aba16ae6008491137a11b21fac5610aba1264032800301de31dc1fa85ab0816193621a8c008b5715842ae842309ff0fec60043f58ac615842ae840d08324fa46e78d991b86561c41a881310960fcc91484ff0b9a340c35c931b048e3542077c499000631dc07783f508322dba077cc77000212640848065086603bc00185ab0c22102c23984750eb2070406580cf244601941ec8109000215842ae89c90c92125c1f780288c23373c2608cb08b5710cc1ec85610aba012c08285ab10b20fec1ff89c900521c1c9db45ab820a012c2a68128890b15842ae88c514ce0fec248846c87eb31dc24c810900ca10cc00185610aba213c22883f50b56129c6e18485187116ae0328499000615842ae8dcf187a12162058f8301ba10d453343f598ce129c63540ef80ca04241fe864d086611ca032c1090932000463b85630ac215745f78065090a26e45f38b9b07ea16ac83580ef0372114429243f5890a2e6c20585630aba00040018499021215845f789ad135e01944dc8be718ee157c3838b79092216a430886851b2630f41fa8da48d0b158c2ae810918ee01945f384b917ee1a146204bf78ac615740008003093204242b08bef135a26bc24289b917ce31dc25c870716f212442d486111736102c2af8bf71b52365c1fac05707ea2054410842897ef042463b86858aba158c2a5868517f92e6e2b1855d0006126424289b917ce31dc6e78dab0972376422792dd1bbd2de629381b909c2102c5b7cdcf094e370a4dcc5630aba26e45f3416982d200a24dcc48500ca158c2ae89af135a15845f781090932000c0008c771372373c21184a70806100421f8dc293730004242844700ca158c2ae89af135a15845f78109093226e424880ef147710e42d440ef8ac215742b18bef20d617fc30080ef15922fec5af8a5709f601c461e49b980020424242840b0ac615744d789ad0ac22fbc24c84df08720fc221fc4930922146c2d4843f0052012c6559578890b15742b18109093231dc5f38485103b207425e84b9094e360c28d8d7a903b35fc25884c31b7a146c6e646858ac615743438be6890b158c2ae8c7717ce12142b0855d0ac62fbc0848685135a26bc24c8065083e10942ee8001092218d42d4478f96be183c5fd46858ac6157463b8001093204240328425083e17742b08bef17ce26b44d787070a3e149c0dc84e30d4a2fec33f8a3b17f9019663b800100061264084881d0ac615744d789ad0ac22fbc2ad8be7027a104c2d5806509c2137c42481b90362070c09c83f10a4e10fc932413d827a373a032c5610aba158c5f7810917ce31dc0008003093220744d6855b279610745d685ab00ca021c021804115922d7c96f8cab1e2a0cfcabc82010a362e3c51d83b916f22ff433f868517f61b8c6a58d4929aa315a032cc77000204242b1855d17ce000c24c881d083a16ac2b08bef27962eb424889af135a26e40dc91f9159201943c78525087e16a42ff8bfb14cb0d0c40545ab8ac615744d789ad0dfe1c1c5fe85ff0b5501962b0855d0ac62fbc5f389b918ee000c24c8109103a10749e584930a3628ec5fe867f0d0a2fec2ff860f1c9e15342b1855d15922f9c24c8c770ac22c7c09181171e2a325c64f8c9b00ca48a251dc54b021126e663b800100061264084881d083a15842ae856317de26bc4d684e500f60fc45fd867f17fa18d621c854b0c6a115a40ec5630aba10640228dcf17ce12e426084a71bb232c46e1854d23f916ae33f8bfa88db19242398479087a0704a3385a887af06ec2368526821312642b1855f0ac2157408483d7181a2fd4a39843589c2137c0e0875908f10f5e24c855f0ac220741eb8a3b18210f5e40e81090932000c63b84350b56127c1fd83d6893f4724352960e886b10d424c810909c606c48e484df103a31dc1fd849e886b12642b1855f0e921d6437081b3086a1f245f24435893204243a486e1036213841ed86ad0d4a1aa440e800118ee157c24f89b90869207624c8664901713ec40541098932157c2b08109103a29943328c1094cb126408485610abe207451dcc7710661df4607867f17fd20ce3ec85610abe2f5c3a0873d0af6508451f852914ca2cac56b83a110661ecc3db87fb11364ba438f817f16d520ce2af856115ae06a40d28a7517fd207624c8109000631dc2b1855f0b560fec5f2881d0d0e2fe240ec499021219963bb85510af516ae3ec85630abe)) (q (ReplayFast.packedGroup 6 0x158c2ae8ac90bda2c7c2b08bef0ab613940d881c103862f9c08b880b17f61b743648eb1191910f61a1833f0f1d10d62b1855d0ac22fbc9e58bad0bda17fc5648bfb17ce045c53243d7865e0d0c9108bac819b000c2b1855f0aba2fd42a680010006158c2af855d17ea15845f783c5019a26b44d784711fea16a435683ef08023e4423883c38a0a1a4a066c0cd0002000c2b1855f0aba2fd41e289af135a15845f7855b08be0f0c5e0870b076a11c47fa85a90d5a1a54393876324e21ed21e1c55d0ac6000c2af8bf50c5a05940cd942f03ca295c5e583c30c762ff21e1c0010cfa1d040d2873d07121c6c62d889d01be20041e140cd80060334316845707ae09dc146843524f2342a21ac5610aba158c5f789af135a02bc05b91f90abe2fd47fa855b0e1650ac2498be7086a35a46ab84c519250f5e2b0855d0ac62fbc4d6855f17ea26bc7fa80af016e47e42ad83d70e1650ac2498be7086a33a466884c518f510d61da80b7015e446495d95db27e50f5e93c8cbb04f6332a066c55d0ac6000c4d680010abe2fd423883c5135e3fd42d483d70ac6157405b80af0abe2fd47fa8165135e26b42b08bef19e6113498785212606124c5e08267005232ec066825b171d0f5e00080030ac6157c2ae8bf508e20f144d789ad1fea16a41eb844d0a9e1a521ebc0031b0e17342b0855d0ac62fbc6618401100a366c3c383f2878b00042e285c30cb502769d7871c80070f140018485087a02741eb80030e8e000433e87410352069439e85610aba10d49d9933f0e522cb43468c1518021dfc5ec806515b110d61e2809d000600042e485c50b8610943a5874708664cfc3e4845b018e032c06c43c5813a000c00086d727661ca4348409d800602743c283c5086a11bc280854088df000c04e8785078a10d4242854088db07a41e3409d800610d41e2855f0aba1584606832f0e961d241fd809d15ba292c29f43c5886a1acc1eb80030e96000433e87430abe06940d5873d0ac2157421e8c0d07f6121423c84e915ba031c360958914d611bc44580e10d1a20041e2877917b510f63c08002886b000c21a855f0ac21574606877d181d10d621a80030e9600042af855d182e1b5c98f443580061404242440583d615f21ebc0030f020f5c000866d00061d2c3a4855f0ac2157460683fb01390f5e000866d00061d2c3a3813d886604f20e3d349078504f623983d70f9102762e584788007000409e81c70cda000c1fd862e80070274001855f0aba10cc60241c7827a0274001855d093210140e389bd086a1924219881e886b00042e285c32465071e09e8001038e17242e19384838f04f424c8405013a000c2ad855d137a071a202c3df07ba0f6c40b41c78c92101423687070b5210f43e481c7086a1d8a24cc09d0006157c2ae8c0488870d6c934413d813a15842ae80031801027604e85010dc206c40d992fc813b000ca86809c8007000c22184db0aaa126426d84430aa2000c09e844309b6137427f45418abe15845eb835515ad13fe43f855f03561cf42b0950d17ae534c56b44dd8abe158427484fb0af6151c56b44db8002552c09e44998abe1584a868b2a88e319ac3369528888704f435980010d22157c2ae856100063034000854b0abe15742b08c0d0dfe10ccacc866d109d10fe0b7870b06f904f609e80030ac2157456c8003027a304c2af855d0ac23034000843f165a046c2388c1523ea51f460f844288e31c3c2b0813d0aba000c0008c13087e2cb42af8c0d08e21a54335933e88e300042e285c31b6510fe2b0855d087e2f641d9811702e619f43a081a9034a1cf4092844301de3052221c5610aba27244e5855f181a156c37f95132a0e1d8c5d886cd066a323221fc11702e615842ae89c91396157c60687410ab606a40d2873d087e305437f9513024a0d1c60f8c8d0d9a1d8a09ec0030abe158409e857b2a1a20cc2a88c1083130d1c0c4443f8cfa03be1d380ee827b157c2b085072a1a303a032c3a101dd000e00181b3038204f4032843f0abe157460b86a50a0a488a032c55d0e7a06ac0d2855f0e86000409e844307f611bc00087430abe06940d5873d0aba2b7403286b32baa34ea237c67d0b92170c20e842109d201b456e834f2b11110e00181b3087f140437044358ea2136c1eb413d827a10cc9ca413d800607043ac847109ca14143ac8003038211c42738493000219b41ef846f10b2033c06581bb29064c2c084868d005217242e1845b00821082001c00307f62a92084c5950b4a1a32077c53d274e29d2001d3010212000c27480010cfa1d0c2af81a503561cf42ae83dd0a0214141fd80ef13a2305c56e8479149619242e485c3084201b42a095888213000c00087430abe06940d5873d0aba19b4077c5010a0a0fec56e8c171a7601965d983432c55000e0008003272e019433683fb086901963ac83fb2b3d000e8f78753000606e421984dd08e9000e3ac92228003126408480652b4a03bc03281090932000c0008c770ac61d243a395ef027a13fca93857d035e06c4292852320d6139424884030b3a207421f840b088618422cec9a5147513fe084854500c912163a58749262910162cc859d080a11b2077c0650212158c2b080ef090a1df4a868bf0890b126403295a502110fd6304865e81df0194084849918ee158c2b080ef07ea19fc242857b0dc2) (ReplayFast.packedGroup 6 0x49a25dc0432ae112661d7812f0f7507b625d84b91e81052e1b5832a827b15042a4937513ea126454782bf26ce2a0405381ed15a204f4569877f15aa052c9088ac28a834dd44fa8499151e07f415f85411fad152609e860915a5151e0fe8e0c893304f456991c326ea27d447188e1027a2b4c24c8a9f05724d9c54080a70c1607b456886452b522b0c0a58ad50d161a249554499a82206dc1af860b0efe0ecc3238f1b179e18e43198209271e16a4a0186ea83db04f43638ad2827b1e0c04e937513ea4d9c54080a70d6607442a38ac3017e04f407282bf00de197c3068a8e827b02749b38a8126ea27d40e8879d0f3e1ecc432813d09322b4209ed37513ea4d9c54081ed10fe4c442948545027a2b522a3d2630f0602749ba89f526ce2a0405381d115a21db424c88650f3e151c54f930724262b3c316863b28161f8c56a4547857202f407244998eda15e424c83f8827b2b3c0ac93f6813b4dd44fa93671502029c0e883b311c2238c2a08ad50ece1e0c04e8ad10a7611f4561856b0c8a484cadc865f0c5a18cc2fd93270fc616a45598acf0e0a19d409e409d90fe02742a28ace813b21fc294936715020ea43b3937513ea029c0e881590dea1a0404e45418ef2150497a8ac28a834dd44fa847d26122b4229fc783079113fe1788fe289bb01bc99a44db8efe4b0a24fc58d0b321a5208fc38f023d110e3bf8442893313f4294878326ba14bc56a8acf0c761bfc39944858d4e1bba238ca4b1a7511be245941a887b1164310845e886b16dc2d885bb238d0f5e2318306878b48648f84373a796407c82443718c161dec1ae86ee86331a9c19443178ef619720bec4fd0ffa221442187a906aa1db47a3813126764ff416193ff0b5e015c9e4417b82fa39bc0bd8eb48613535c22b41c3838633aa183cb931985070e6b5827f1a5506ae3b5834910fa1ff4ae687fa82671da4ad8411f866e0b2437b87670d02070c3ed8891060e1c6c08f87ef04ee0dc208fc6810dee1d9c16483370386224438d862d0e3a14a434e88810d7e16b42f687db061255b425d84e9060e00ec18c837310fa0c3435987e5062e4244a9782250baa06ac09987e90c7a047c1e283d707862f421ebc1ff0bda542c51743c5878a542c545411f897614ec08f87a30be10f165aa83c38f0619621b9c33705920dca0e1c7e10fd62a6a0d4c53b03aa4f1a0d2c531111905b69ea816324f653ac0cc414d8a664e8a095c1b1248503be39d87390916134c28b8853108102363e6814c80f70ee4327876280cb4aac32f400383aa4bda000c5630002000c2af806500f61584ab4400180ca13a403d8003000219f43a18563034a06ac39e85610a8a21fc280850717c62f1c5f88ac506aa0234ae08b1b0226079c0b2819880cb01ec000812b00ca15140b685c90afa15ec0d7877d28aa03ba032c00100f6000c3a085630abe06a40d2873d03862f943ec8bc90cfa15442a9806517f104ae03d87d90006000433e87410ac6157c0d481a50e7a04ac5e481c307862fe45f2855300cb2c740328ac68787154403d41c3aaa201ea095c07b000204ac2c985950b8a170c1e283d7035e06c421a857b01de1d243a385250786124c272845f084a100c0e144358a8a01ea1ebc3d700f50f1603d83c507af15142be43c5800204ac2e180030ac601ec1eb842500da1f645868561163619f43a181a503561cf40d78a7f078a486424f8a371642562427d8b18878b158403d83d70006158c58d84930a8a000409585c300f6107421280610b8a16542c9857b0e8e14940e1845e878701ec0b687d90006000433e87410ac606a40d2873d0ac22f1c5f98ac500ca2f8a095c07b07ae05b43ec800300021d042b181a9034a1cf42b0812b07862f1c1e28b1a87af1524a9343c597e62f8c33e806515890f0e00086690cda19ac03d84e303725852095c07b025605b63bb85470af504ae000807b0d1a1df4ad240ef8a461d1c2bd40cd8a8e04aa03dc0030002158c2ae83c5019a01ec077840f1592158c2ae8be7163e045c1e186dd0c1e2d7c092834b191903be2b0855d0ac6000c5f7816d0a0a1a940668b1f000219f43a081a9034a1cf45f383d724b62ff40778ac887af158c2ae800317ce15845f7816d0d4a01ec20080cd163e0f144d789ad000219f43a0855b0352069439e85a91592045c0928c1f01de1bf45fe416d8ac215742b1800317de033458f83c500021d0c0d281ab0e7a2fec5f3816d0d250f0e2b1855d17ce2fec2b08bef0cfa1d0c0d281ab0e7a02341978435175a47ec910416d8cfa19bc56483d7011905a60b68168838701046f0407b8aba000c2b180cd163e15845f780010cfa1d0c0d281ab0e7a01ec33686691a76137c5f38bad159214145fd8343011901ee00180cd078a00040e183c30ac615742b08bef17ce4f2c5d68b1f0cfa1d0c0d281ab0e7a2b2403d843517f6023608b84fb2b8101ee2ae85630ac22fbc9e58bad159210d458f89ad0abe2fd4352807b02722f9c08b92c71936323436e842319620114a2c89eb102a023421d88210856327a21ac32f06860cec21e8bfb17961a943bf86ee878715842ae856307862fba0e1c55d0006158c1e2856117de00041e183c50006158c2af855d17ea26bc4d680cd163e107421a8707083e01b42b08bef27962eb42f68001159210f40e186a517f6181c27d8be68387))) (q (q (ReplayFast.packedGroup 6 0x23b628d884f857e0b045ab4729ab46213c52689f114a2286452387292b89213e15e8a1d144627a451383552b890506a3687df109e050415e8477144523269ce8548909f0b043ef451b949e0af45124141a73e050223bc4f7109d07ae1ed806103ee51942f49255010a02248f8901f018a07ac108c16103c6072c07a80ab23ed07ae0928061082610444248085011207ac8f8901f03ee0f6c23b86ed00de4bec1089221243219e4087802904ba0b6a23bd01f118a03148f885e903ee0f6c2e285a90d5619b497188a1078a028c0634211a5f617a492a81f707b64a7c23b93b901461134106802923ee54ec08841eb9092022480f80c500c217a492a9465249e5594108801f0c8e4beca6081670396078c0f5812502210f0628d855883d701842f492550112559480f80c528ca0844424801f08261044462864725f653040b381cb03c603b40f581e9081a0f02462c61d0c464bea1e0c01f07f647c490c84930c420c8c0fb84950b8a0f042ac8458909f2a3c27e8b66878354141b542118112407c04280610bd249540fb83db0052191c97d952d014611dc1088411011247c490c901f07b6018404281f7005217a41978849018a4954a32840d082601b497d952d04b20974051884f039a07ac0f192d30d0a1d943ba88c9057a0f045028aed16ea23145a543c1857a0f045788a7715de0e7c27e88e1a00e0a0476e43c1873a0f043ff87f910ce1fac4708a9725962da2470d357151229c45a648c98c5a23844648ac114fa2ac429d83a90d2d23865028be116262ef434b852908b123264648ae9162e2c1458a839309fa45d411b900691934b2c5ea862d0a760ea434b8bb8918b28a41e0489da4120f1244cc4f91671223e34f8131244a4cca445c7590e961bba443c6890d1616a21e4c77f079121f681486b72059213e086884f01e921e63bc937e90ef0a1c77f48538b620f8a427c1f900c20f6c0208cf88f0b1e148da48498826196a25ec413097a196a39dc6a509c512f6206841108261cec75f8833094a12dc25e88490456087c812902f197e40ca424c849046e41cc83c8cbf20f521267d68fa3197e3e9a420c77b00c91cee42488410456104c10e884f0e763f14136900a8e7701042098ced293a01841ed81f927c2026c35c802902ce1cec907484f909208ac209884110973a4c142900a90932104209840d10663ea42d883e3100e20a47cd84131f42104475f82bf050a212239dc1b3018a4e4c39d920c9093121c73c856f08aa3e9a420c413081a20cc7d084111d7e08dc10f8cc3100e20a415f8281090e3a842b7845520f11cfe311873e906b03b4045483390663e741159010906708dc10f90689047208c11b821f20d9208e80c822b1f3d207e1158e92903b29342788a48902f06cc1584813a0a60a6484c449587b6100409c84949017454c82987ef8b62001224ac4e3092a16a23f4c0390fc316c42ea94708fb7209451147cf8f6a3e641158ff68f9b1dd432f47b5846e41523d1d40707c51e3e8da954920dd1e1606f8ef28e8704f455c47418e921d6432f473fa982098c04f82b08e7711540cc4729848208cc81446e191524882364c4f5026248947a345e18c8a178235fd115221a12f487640c7818e1c4a35cc6232a111a163bd860925a519a631d87751e35193e327827f1d29193e4438fe105163b12326c6b12b75192686082ed1e81184602a8610878b0f1494f4611845a516a301c603271d181e10c928100c6481a2ffc2ef06020c147a245ab8b560bb417f91388b573d6c1738f4a8643081c15840e983ba0e7405380e8830b055c1ca8184862b02e471642f19aca0bc418a8ca905d2523c6a0431d919221dc58242f1862a0bc4654431599c20ed41db93cd05ce3502178c3031ba90a5633686948513146ca20417f8ad24daa0a0c1410eea18ec913414182822afc0bf82c113f905fe0bf8a83040b0314982417f840a2b8c0a08abf074216ac570853b0c8e031490382b12a2e1da41448209011203cc052952d052a2b7c0bf9584852b06bc47788ed265253049f78455089a1492144c141157e0af454a420582822afc06282bd27be2a520a0cae30b562b843b48647077223bc47685ff13fa03140f482b1240e081414486f30dee1bd455a8adf04ba159c0b781cb02822a0c0ea853b0aea03d407b804123f22b6c569414180ce07a406283b9078e0df4190810706ce0504123924b24550a260f48ae315c20bc414483a50c8e03149038259056207fc3b483b911de23b429d871f112e226c44c80f501ee1f943db87cf014a54b4020805f283a53fc0c382950052069c56f82ed05f20c549da91f7155d08162ff89fd040a0a264478a82840b218443d885f0fd6218c3f286470bfe27f4062920704b22b8c2d58ae10ed214ec9ab83a7156a0bc49e8871f15be05bc102828885e318b49fc42898c8e031415881ff03d20ee439f86f515be159c0e5812d063a0bc2102cae30c8e17fc4fe80c5074e16ac570853b10c21ecc15881e90ed20ee4144873f0dea2b7c2b381cb040a061c0528210840b04b443187e503fe0b8c10282f1955e0c842364289874e21ec3d9871f0e3a0a2417881868bff0afc54a85cb8c8e4e322d5c57d13fa0b049318abe8b3b19cc16e457d8c8e0314a818781286a156e22a865c8a9f1dd430686588a9304fc3589221065a081c1b54541a406) (ReplayFast.packedGroup 6 0x50344734a81a6ee483a502c5390a5622c446488c2855312f41548a048e1b047c4b543cb83ca0f2a154ca81119207942d1801d004616842cd92d70c8e1e0c8f6924304ce1c341569565240e08640dd81c905512a060f285a10c8e1e0c9a683c723da09241564a7f868655ba533c8ff1a76243a532c747079928ee01185a10ea61c04133920682e31de400e859b147605c44ef853f26ca50045db4171804e007401185a10b360ab4133817104324b8c0d981c90382490c154c323055128ee01185a10e02099c51d9364949f0afc05381fd1cf928ee0d992e293bf1de4b02928490af215c29e853b137d215e4868537122d12f632384bc8f73215c3dc89de945f14144e4c6a52bdd1f8e1ed83df0d3a1a6c4b08d3b132912f645e80d113220f641ee8a2f133a11f451d845703be18b431d89a30ed22724430887b097a241c46489990a5a1f8a25ec53b097927269ae9425139129364648998947703444c888bd145e267423e81df0a5228ec316863b13461da41fc886110f612f4483854d13321f8e1d293d0897b077c3b483f910c21ecc1ee83df07524fdc3f184bd02aa266437985269493029422d4a3b94760c5c2ab89a3145e267445e81df01a2264423e854d13325094430887b0dea1da44c985a30b26267c346867f15324fc414391149477008c1ec801707ba02e422d4a2f917a1e0451492270aa2268c2a289990dea4d444838159132614a401383d9002e18b422a83a9014e4fdc3d887b710a2226c28b8721024612d42588e7294534d44502c02307b2005c1ee80b908b127c608e86872649277e53a88dc8a071a9428195ee906f0f741ef86ff106d19462a688c881a3194406849db92ea1bd4426899893932664464890681a30f6c1ee80d108f526963048420928f191423948c982ca4efa3d0c8bd05722512161c2c1056e22d20bec90d02db0b0c0b681651376058c4be81bb273226fc9b3899311921dc4052817d128e269c23e82c1070a1e824a3c3db07ba11ec32890ad129505f61ed83dd017a02fc0be489989fa13cc44c89c30d4a26da498c3db07be04bc09881e6919302d445f489989d213ccaf789b6909f479496147378c5a115a161c3d907ba11620f3c9651a7626da0bec9a70e6e252a0b6c16d138a0e94013801702fa26fc0f38127033105f62d1859302da1a544e293bf137614b48be852d004e005c1ee83df20120c14093884e82db168c2c9816d0d2605f438087750e6105f62d1802705b605f20e6c3011fd505f62c985a302da1a4c4e18027002e0f6c1ef88e3024e0d3c0cc81cd03ca078c0f387b51dca264c45f89bf06ca281c69d817d136d05b69df89bb0b46009c00b816d12ca0b649ea897d0592238c0938335033207940f38993137e0e0c40193e3246d05b62d1802705860b6c3808027002e049c0b642c38886264c1ed83df1a7626dc013801711c6049c0cc81b105860c641ae892a82db1a9c3b9819d004e1cc4399816d12560d7444c819903620cac18c820729564f849f948998372058ca55831882db1dcc399873111c6110c4c983db07be34ec4db86a7033a009c10e82c302da0664a5586b9037206ec19692e320cd0b0e09881e303ce22fc4df84f30585213e7a88f570a1a3d4a1e7c35b0d4e0ca40d883ce909316342cc85f91ec5207e30485051a59204ead1900690170e2454c47cf9eb2403418291808f6b1ed418085aa8f6b1ed478682eb1df51ed617483031fe11e3e40484828f0b402c1158f9a897b14ec0ea92d082831ed4abf87ce810b021410f881e810b3a8411b8e78800b104c002877b0cbe191c20880850fb2420cade40858f1e2124209800508221dec32f87590dd2171430e83db028212f403085e10c8e24c459d878505720214511478f90162124209800508221dec32f87590dd20f6c0a084bd0c7601842f08647081a1e3c2e2869513921694042873a8f1f222c197808b1392010439d812d10261e3c15c88991509202e4248413000a10443bd865f0eb21ba42e2861d07b6050425e888b0c7601842f0832f0c8a191c4058785025a02144278813902627a2427c47d05722cda409ca2729662872042c085099602b48fc480b8b4a1a523edc34716811e161ed8401291a1cea394c61d0c3e1d8a002c8490c7600140a092b9082601bc9a690af0282001495c841300de4d34ae595d9082250ccae487290a6e41c2394c41109fa202cad181db109218b43408132800b202c0a084bd081a1044209806f0cbe4d343c087752b7a204c14b80050fb61ca2002c785109e13f4002478585822a2a002c785134a16cc3c780df1dce001474f478f8f0a3ba48c585b1007251443c7484f85822d52409ca2500de4d34427480b80c201040458849028203ac46493e1097a1044209806f26ea50cc32f87752bb2572485795cb09fa4c14405832f10260adcad08ae49027050425e8ae92a8a251a405c141097a10342088413069e204c405914e919301bc1584817902e0f323b0c4010d621d820f5c8c924310506209901f0c8e197c3bd878100c207ac04580410822050243ec68709f221f24e4c5c5052926f67c48f0705de3d224dcc2fb05e645e24d6c2a526e653024d2d56b203923b693885a90c46481a0a0d01f28da050243ec53702650506037901f0282197c3ba836b0d2223b43948785134a1adc43e82811de9269676780df22a1)) (q (ReplayFast.packedGroup 6 0x12cc8df422f8bda1962073c1df0ee208bc2bc88650f3e039a074c9711a76273a073c22f0ee2077c1ed83d90c1a1084036818307ba03a4073863b07f3155c22b40e7936602fc16080e681d3008c1ec801707ba02e422d863b123a0b04074422f80460f6400b83dd08fa060c4d9863b08ae117422d4141828208ba072c4bd133a15741fc80e5134601c44a283b107b20f742a389910182172c2818719120e075431d86c908b6265405285a713261ef446e4719906e008c1ec8557016a10f2364c5030d92217c38c450381ca268c01183f90a8e20dc4cc84bd133a0f64294852f0a0610f238cc4bd133a237427981310b9603944d18837133215d407789928d930fe42a385cb00e225144c880c1097a26742ae83b10d921e322e5c0e5134620dc4cc83f902aa05644838557285d151e1ed83dd13e512f61fc80e5267a268a1fcc0e513460f641ee863b08b603944d1801700460fe422ec55701710fe607289a3034318ec22e418587ba0f7c5f640e58342039425e899d030a241c294852d149906860d0862d097a26741ec83dd07f2151c45e43f988fa060c4c840e5897a26743b48071128a172c45e80bd03be0fe4432879f0e3202940724719834218b44ef45cb834218b41ec83dd0a8f151c22d40e58f4203922a3c1850a0702d448341a1932612f44ce8185120e1ee446489990a5a172c28187690aba151c038894507621c7c3e187bf10ce1fdc44883f90ae21c640d084a70a2d1c7e25e899d030a241c3dc88c9133214b42e587690a8e1a6438f857110c221ec3dd47b9897a26743b485470a52264c3dc87bb8d0e1c623dcc9930a52172c28184bd133a1da42ae854700e225141d8889b1122219c3df85710d321c7e27484eb2bde26522e5c503097a26743b4855d030a241c2a38071128a0ec401185a107b20f6c1ee8183132211f445e80b508b214a413289930b96226c44888670f7e1f8c4cf8609083a237427481db2b4d172e1ec83df0e3e1c6433e8dfc897b06149a8890688bb0f641ee8456830b151c0388945076206144cf87e30ece140c25e899d08ba172c43687ed26b11b2609888dc8b97157c2b189992a1a264222ec45d039e237222ec54707be0f744ba884d133205640c2899f0ece1f8c03889450762140c2af874508ba1eec2d389952852264a2d3c3db07be34ec4b0812f11b9151e1ee83df0dee276a25ec503030a267c3b387e300e225141d883dd07be15740ea853b097a15d442f88670f8650f44ed450380e225141ed83dd0c7a18fc2398990897b13f446e445d80e225141ed83dd017a030445e89f3132106160c2899d03aa1da41ee83df13261174426897502ae0e5437b89f088bb264c0c2899d13321174517899488bb14ec0ea876909d64b949c08574830b140c4ca899308ba26640c29083117911763be854514824efa0c2c15903a24b941d487b883070f6c1ee894680e301c40c1818526ea241c1ef83dd08ba21344cc815913461bd425e899d0ed20e9c0ea89f1132512f62be807088bb01c401185a104ce4bca221d16722da118c8b8418580e2497c31d818485530224210418580e24cf44c989df014a26740c189070a7207541ec83dd08ae152c4cc818529fe1ecc43088950d0a267a0c2c1830746241a0c1c20500e105c61ec83dd016a155c22e4071897a0aa40c18185061a05c4068926300e2110c485891711ee11f44688a7f29fa2462221c7830c8e16840f291ed078e0ab42d382490cbd01c63c1801d0b42166c10e8219150a00742cd821d0432483c0d983c7002e168c01382d902e2234494c8367024201c45ca86dd02b906160c184bd0552061422188d124ea168c2c988d910aa0d6c47988d311de1a3c1d2868103fa403a221c18525ae23420c2c171030a172c22192990d92249c1ad8546924f005c01383cb024223dc038834b1bf6384417f8e4c8d934b5c48c45cb830a05c40eb852907b60f7c2a38d3b10aa4b5c48788f7069e04c427a807102a21ea44318f8f24c6245a2a3d2d711fd06160b885a30b260614359868f0a8e172c42a936711fd172e1a786b32532172c491836700e207f470845cb8ece075c1ed83df1a76172c038892d2c5a24aa2e5c681074a397a2a3c34f03ae03441ed83dd07be26cc4b880bf1a7621544e79299127604c427a807103fa0afc0a886c91c2e1eac23192ee830b0614221c85511fe25b40f29410830b05c494c818500e24a9422188f6830b061447b89370887110c4914185857e151a0c1c4bd0552060c0b98023002e02e40b880d124c6172c0c28a4f126506160b98023002e02e42948185149e24a20c2c0a703a211f40c282bf1d7906161ee83df12760ea49ae88610f660614a7f8927109a24ba474c8e9109a236a4efc3d907ba116a0c1c4bd0a7e1de42d180270046168451d885505b2277c0c14a3b8ef20f3432383b9036606dc51d920f0ec60c8c2d347bd8f7a4e0a541c3db07be04bc0988a7192d634ec4e5417182e2498c46341718f06008c2d081710307099c9bb92e282e34d9c45883dd07be2134461818310c24d9429f81b3115a483c0b8853f10aa0d7c45b8a83119505c645881d5003a166c0b88219119a0d6c53888ca83074d9c45883a307be0f7442688c302b2075429487b3030622fc08b88ac951322dc69d88c0950b47b41564a83a4c6231c3b69365036622b490784fd03fe) (q (ReplayFast.packedGroup 6 0x55c1d683db07be18fc06087450f861fdc44689cf1a7625c447981cf093115e607488f2872b0f741ef85290a6614e44ec839513c108be0b983dd07be08bc29488570a6a14f44dd8395a77e147c0d787470b0108be117839511c513be0c483db07ba0f7c36a89bf2a1a18bc23989370c7a49721cac22f072a05343b3815706da008c2d0826709de252c03887ed25e622fa277c931039e055c9ac87f30f6e51a49fb83f9934e151c45f422f87b20e540a6867f0b46164c001868d07be009c0b9801702464572001c8370005079e0a683db07be079a001c00302e30f641ee855113461162001c14d045e274c3b6818907b20f7431d818313560fe4461845b02e2115c05289130a52055c1c8800287f30624b0c885f10d61f444008d4f00e2254412d82b905410ace6018ea8845f0534117893f0c761be42af877506da0eb41ec83dd08ae116c2948557014a0acc3b788f70f624c643df42b387ba0f6431d84570aae116c011801701ca4dd405c422f8c7605340c483d907ba08bc159890d11ce14bc43087b308b6029497642b38c760f641ee83f8845f18ec1ec83dd07f214ac0a6889f0eda060c31d86f90abe1dd41d6818907b60f7c159855b1216243c69d88ff045e01c447d863f0f7e217c2778894845f1db4832886310be22143df95570c7a08ba159c52b029a06240ea82b311cd15ce1ab82b390c21ecc15942a9891656ba0f3c69b0d3a079a0d0c3d907b60aa20a6c8ef13ba270c1ee83df029a213441b898913ca1bdc3b481a10a9a24640ea839502ae27c20d0c8ef13ba053441b89e50ed20f7c1ee884d131206241ec88c9123207541ca8737145905360c189b111de27744e1818900460f641ee89d50a5605340d089e50ed21bd421e84570c5a15cc44d886706ae586448c80b5119515ce47789dd0ed21eec4e141a1834205364ea85a30b261a1c2ab86931232056447789dd03aa270c2958183136206242bc811d14821ec43d9885110c20d5c2b98739029a21744e4c4631391290631d83d907ba29240c0468791de27542d185930d1a27942ac868713ca23bc4ee89c30a5606241ec83dd13bf02d422d862d13be28ee9ba80e493bf1da41cf9065256a4f42343c3df11de27740c189b1119611f44ef91b30d0e270a4efc183136223bc4ee950110c221ec23e86f50ed2270c29583d907ba277c0ca845b0c5a1eea4efc1831362270c1ec83db07ba277c25a84b32309277e4e183d9139b3df42588f5e91df168c2c98a290aa2151434689d513be23bc4e64a29a86a28a24efd3511386062401380170246140422e49c987b20f6c7b784b11eb923be9a889191386060c4d8848b1392276c08b88ee93b70f6c1ee83df1ee23ddc2318f6c93934d442bc49a38046005c2aa933d0171267e1e580e491cf1db4473499d865e54524a4c32f079625224ccc1cf03ae22c242ac3db07be1a6c42a49959dee3c7c1778f2893233a944a74975a0fe3f3413b90d292db0e6c1a4880292c70f741ef87bf287a1bd44c849618b46164c2d0859b07b60f7c34d869d11ca34ec46c494fa0fe3f3413a8eb2928b1da49ed923d2c3124fe1ed83df0d361a7453849378ac2157c4e34927817e02f44ba48e987ba0f7c47449078f02197246ec3db07be258c69d89a891330f6c1ef8a8881d30f6c1ef8131025e03a2436c76d03120f6c1ef86c127fa215634e80e88aff0f6c1ef893f1a76253a2adc3db07be1a6c34e8a6689ef18fc67b41a9831206a49e384ef83b623420c4c189124e062427484ef139213da0c4c4e907b60f7c27784e103620624af787490afe2724475889913b913be0c484e90b46164c2d0859b11ba13bc47289cb0ab6508c4e684fb136d156e277890f0b42166c2c985a311ca062401383d9002e0f7c4db8123022e474c7b284a31ec113be0c484e909de560448344ef89de238c27688ee89df13bc42a418990da156c483818890db21b42ad8189126e029429484e9128a25842a287d90aa2275407289e5138605640e992e507424cb24a2c55b128a062247bc91726c2261a2adc4e92bde1d643a4855b126d062647b81892be603920c4c96d0312273c46e85511395062648785a10b36164c2d188e503b224dc05285290ed6062227bc4f909ed23762b685a30b2616842cd890711ba26da4c9c3ab076201c44aa499193a621344c34975935e03444aa493792ea241c4ba8945126e21b6274886c883f0f641ed9433083e1074306929892eb26444ba489989f622624c8c3db09d20f7c27083d9083e107430684cb2531226644c89be89ef13dc477497592ea272c4db84e90b46164c2d0859b11ca13ec4e6886da10621b24bac9b70b46164c2d0859b11b925b64db85a30b2616842cd88e509f2154c4e549618aa624624a2c4f509da238a49bc8ef09de270a483c907137e249e44c88e2920f13ac27788ea91ef168c2c985a10b3626dc4e588dd89f2239245ed45d245d21b61ec83db083e1074307929890cb1bd43b5871c90ab13d44e147ed8582029c33347e398f22e847ed47bd807e16fc3f145a78f7a0b9c1768027002e169a3f1cd1b091d1ef61638027002e401c093951c8f731a9c19347a180e2252a38fc16306f11b2618082ff1f11172e1ec83db0dba10722d3c1271ea915e6013801702510dc635383708a071434a2b44bd8bae31d4661445d87b20f7c78c91951f12) (ReplayFast.packedGroup 6 0x243c239941b0c7a51ba074c3db04d2168c2c9868d07be468c09484630352000c0a683dd131a247442689d902b203a2134c1a9029a19fc48e83df07ba000c4c6884d13b205640d184c90962009c00b80e90246276a074c91d00020f6c1ee81a51366273c06889f308ea256c46680bb0762074447980e9108d08be0d481a30b46164c346802707b2005c1ef822f04d212ac091907484d3009c00b83df238213140918f84845f009c00b83df098612c426481231f0106a69a882dd067a539446481290b46164c346814d07b20f6c1ee83df045e264c4e984570a6247a431691c1139609a431781a8845f0b7419e94e5119204a42d185930d1a05341ed83df0a6e46948e08463045d06a60d4848b13550cf61ec83dd08b202d49a888cd13c211f424c42dda9ca154c09485a30b261a340a6818907b60f741ef82dd237e468c2318509099a18bc0d442dd8a9a154c0d181290b46164c346814d09660cf4117c22f09160b7219ec5530a520f641ed83dd08c636747b7819508b645a4316826913b2274c23e88c326ea0e7c072426988ca0004289848b04d221544f0876d25120e52134c00103121d9c9f8889b1122219c3df869d127e11f48328a3b1131068e0d182690a9a53942d185930d1a0f641ef9193034609a41ee83db230a08bc245814d0aa60b760c181a9936623744d781a911bd09a60d181290b46164c34683d907b60f741ef88c929ca465c8c291930a1a08be0c189aa834704a42d185930d1a05341ec83db07ba0f7c0d1822f04d20b7433f891d15e614cc8c891830916118c4e7862f13650b761ec83df232e464c28689130a7a2bca134c5a30b261a34001814d07b226344c1867f0a62465a117c5a30b261a34001814d07b20f6c1ee83df109a21644c689790cfe46120d1c5a30b261a340a6802707b2005c1ef81a3232619fc48e812311e6045c7b041a38b46164c346800307b20f6c1ee83df0346461411782598ab221340c18978845f0f642d185930d1a068c1ee83db230a000c0a68027002e15140d282590916244c091822f11d109661ec85a3004e164c2d0859b002e243c09188e5045f045c7b541a587b60f741ef84cd0c5e23744d9890b0d86237a0d1c1290b46164c3468003029a009c00b83db07ba0f7c33f84b5131a21344ec848b139e18bc4d98123139104a62d185930d1a0f641ee812929ca4622094c5a30b261a341ee83df034653948d584ab025215342d185930d1a0f7c1ee94e5235612ac09481a30aa6168c2c9868d07ba53940d183df235612ac09484b31eea06541ed919f1b6206248d683d908b618b4000814d07b60f741ef85091a7618bc0d2876704b224fc4e9822f135d09660a6876704b223644b481db27e24ad444a4259829a1d9c00080030d3a06a446f88e9045f119c96d93f083531a7412c41a58312278447989710eda076c51c41a3804e005c1ee83df034612c426481231ee1068e2d185930d1a009c00b83dd07be46ac25981231ee904a61ec83dd07be461c8d484b1235d047e3b6857081df099493e409d87b60f7c4bf8d3b12b9000e04e9351045e0534077890d0cfe168c2c980030d1a009c1ec801707be04a41c7915c813b08bc37b80ef029a027448b890d10ae19fc1c781a8813b08bc04e88c9023e26fc4e985310349047e04e88c9045e053413489bb0a5a068c08f896484d323240a6822f0b46164c001868d06da009c01185a10cfe14dc19e81a300e20b74134914721620dbc8be42598686522a04ec529029a08bc3b386f7075a06242a681a306a6079c4df89650aba09640c1807101ca269c4a5863f0f86219c2ba857103b602721a9c5290a9a053411781a5067a4d9c072433d8dee0784405425987120cf4aaf41a5845e053438681a3829a08bc3b386f7075a06241ed83df1a7624dc0d281e7137e26ec4db815b0306269c0d187f30ffe1f0c31f894b00e20e24401835306ea0cbc49582592735068e43388450fee15d42b8930d0346118c26a41a587b60f7c69d8937029a08bc3b386f70b46164c001868d075a0f7433f8387139624fc4e981a509161fdc8d591a30f8611a40c189ae870f08bc0a6867f07b60f7c69d830d0ece1bdc1c389c702b60e4c54c871d03c2224403887eb268615fa1c3c937045e05341c7889f0d3619fc3b386f715321c740ef81e11122230c038943d0a8e254431f89aa845f03bc001814d07b60f7c4e2891d045e34ec4e7935113c2227c32889d8845f000c077891d0af215cc00180ef123a08bc0a68855138a0eb42ae876d0d0e2764295839510be1efc36a89b301a20e1a36ac63f12b60e140384573800603bc48e86510ae51a1e00180ef0ca224722b9c00301de24742b98579a6a227822b9c00313b2157c4b880ef123a08bc0a68855138a0eb43b6852b072a217c43587bf070e2004038833d10050e1e1c3895a872b22540ed88f2845f0f741ef86f30df2514c4ec40ef800605340c4822f138a0e5407789e10eda07542b943878c7e1262077c14d075a000c11789c5072a055c0c483db07be1a1c1c3873d0ede01c40c18a2912b626cc2a280c113b203bc4e78d3b12e223cc1a180e9039e045c9d540ef831215e4077468787ba0f7c37986f92bd627621c3c003045e0e1c24cc18313650e1e0a68003045e27141ca885502ae28a42a289d90932256c038857d070e1fb446644998ac6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27400080bd0aae05f205ec00300024f5405d81890b46009c2c9801707b60f7c349812705b2398422e4003813a03a404681db029a0004001818912fa240c0688837130614ac44a88630f5255840748001029a0cbc1aa899e813b0534046876d01d200040018189017a25f41ab883710c6260c42180d120ee0d0c237809c81a303a4001812f0262027205ec3df07ba21340a680e9017a0d5408f814d01d20d540468189137614bc1ce955e817b0f7c1ee884d029a02343b680e9031201c4077811f01a226ec498894b16f602f406083f8823f0534046876d01d202ec0c483d907b60f7c1ab8863110a41dc965812d00da2a8c28484e70d3250b436240ef80022674072408d81d202ec000814d031226fc4c98a83106e274c08f88c703ae249c077834f011903be0918071000602ec4c38001004616840778916824702ec08f88c701d2075c541814d127e26fc3b783552c5502362af808c823f02ec00080e91506000c4c3814d031249fc48b811f0ede534a08fc0bb000220dc4e98003130e49fc48b815901d226fc08b81cf0a8e26bc2af8a831326062403880e512aa1de40f480c124860cbc9d540e9817623ac00080e90bda5802074c8e3029a03a400085470e3223440ea80bb106e03ec4b086830d7903a600188db017623ac00080e90046168493e826500e2062408f88ad05822524288411f800203a42ab816d000614ac47440e9800220dc05d80e901f626ec486852f137d03ee07d852b0a72244a07dc9170a66274a074c001106e02ec0a680e901f623ac0c4876d112a0d5c0ef88b081f702ec0a681891376243447389be81d3238c07d80e90916000c47440fb90c622140a680bb11d61db400081890b46164c2d0859b07b60f7c07d40e990c6221405d8001029a06242d185930b42166c1ed83df01d223ac3b680fb91ca258469d80fb0d820cbca8a87f481f7238c341814c81d30534000883701d226ec4898683000220dc4dd8863107a0624af040e990c60624421814d0d36134c0d3885f10a2145428b861901d2134426680bb0a120624011801707be46c4811846301720c1c0488eee81d3062426680bb07b20f7c284918e811b045c04640bb82e2000607480fb123a04a405d80010b46164c346802707b2005c4798123022e27344ed40fb823e15e4074c0fb0176053433f80e881f703ec05d814d0cfe1d9c08f81290ac600042d185930d1a000c1ed83dd07be261c4c9893f109a274c9f891a11122258c23491a681f70f741ec80fb0a521cda07dc0bb029a19fc00085a30b261a340c481a3034a03ec28091b8834b02ec0a6867f0ece047c0948563000606241ee83df130e264c49f884d13a61bd438e8897112222144b195f70c7e25541a48070834702ec0a6867f0ece047c09485630002168c2c9868d03120f6c1ee81a3034a06a44c9893f12d623ac1a195f71102469c8d0846912c506a62d185930d1a02ec0a6867f0346140407d41a587b60f7c69d80fb07b60f7c730411f8312053400080bb034a14dc08f886b1002218c44294e50006168c01383dd07be25b407281a905b2079c4ae884d12d24f1442788fe83cf1a7419b95f6835315b41ed83df1a7602ec2d185930d1a062401380170a12049c22e41a5a9ca02ec0008003029a06241ee83df131a21344ec852b023e218c442886d069e23ca0d1c189051a40b2094c129017600042d185930d1a000c0a6818907b20f741ef81a3231a46cc8dc84ab096646ec4e681a50ece06a44bc89af109a047c4d5855910c2065443d845b0c5a4fc20d4c3db07ba0f7c3178508834b0f6c1ee83df131a26cc426862f13b2122c4e741a38176053433f8498825302ec0a680fb26a2069207dc0bb0002000c0a68027002e0f741ef80e90cfe26344e788f3109a4d444ec812317222472074c0bb0002168c2c9868d004e0f6400b83df231a46cc25984ab139a46ec2a98122817702ec0c189a6817727141ef83dd000625f442689bb0abe02ec06889c507be0f74001897d109a26ec37a855f029a1d9c0f38001031226fc296811f10be21ac40087bf0c7e252c4b6807081a30eac1d887a08003000c0a6818907b20f741ef80e912fa27144268767137600044df8183134e0344486855908b202941d4940881a30f7c1ee884d137614b40c483d908fa277c45f400181d2271400080bba6a224341ef83dd000625f442689bb02b214d437a814d0ece079c0c483d907b6238c49881cf0176269c068894b00e20e841aa80fb26f24ce2068c3b109ed02ee0e7893107b60f740688475129602ec1d884ee81d3168c2c9868d029a04a40d181a9045e14a413480e909660b742a2825908c6069419e876709310cf6001814d07b60f7419e89ab138e23a44f989992c590cf62d185930b42166c1ed83dd0916273c4d4890f11ca27cc4cc83a72bad09662598027002e0f6c12c42dd834603a42598269045e06a409485a30b261a340018027002e0f6c1ee83df0ab221340c1897908c609660918f6e81d309a411781a90252168c2c9868d00060f6c1ee83df2346118c12c814d01d2068c1ed82690b46164c34683df234604a423181a9045e06941ef8027002e048c7c2803d0ada05343b383db2346118c6e485290006151419e86f505ba145c428889127e250e492c433d9226045c47442dd8ece00041ed83dd02b21bd448588d10ab6) (ReplayFast.packedGroup 6 0x5440968941004a07e400a81fd25ae23e409081151dee3be413787a6825707ec0fb8327064a1d240954151825a25041c6838f02a225620a6c15d12b21a044ab814d06be05b20a6c14d24ea23e20b6c91f03fa04b44a081fb03ee0d6c49e82c91f2e3f2c11586091fd905760a68151a5ae23e20a6c8d5029a25640b9867d03f600940fc8015022a04844ca81511df209c431d89fe82a307e40fd867d132a0bbc1358f2a829b05cc0128015029a2354090812d128207ec0fb815106b60d7c49e891f0592045477d8f11043e3caa0a8c1fb03ee1ee449e8335059204547a1414d8d02255a09ac379035e29941bd412d83f607e438f88f90b4a1654950837912b206bc0dd81bf074e04b409a869503f616ac807413587660054330412d91f20e9c0fd8025002a235409081150bfe3bfa00bc16f002d02ee05d86ed0d4e0d82094c7230e721c82091c2cd0701047e5128a1f09e2288a07dc5df04964a3a077c37d06f218a4a7040e780021cec3bd881f0c12197c336865b0b8a4aaa072c39707162d1a071c6cb0dae1d8a068c5b128e103067ed84a91fb102fe2df85b11fbd02f679c81ed1e7502363ac874b0dd101c688a8f35060a3f5a036d1e121d1009e00087050e12475a011c5330a7a14e460c401d82f605da00bc1fb03f21c2c1c040038ef60fd2000c08d043a000c01180010d6606242d1802707b20f6c30780171546169c16c912f2276450c89e835f048e49cc07290bb209e21bc15b80592af9005e038808d000600742cd80e704360004283860f002e01b406080e480db02f4000860f004606241ec83db0a2214a4210806d017e034200bc017004e049c011800107b20f7c07140e7a9fa0002071c8eb137e2bf408d86df1e5901c6038800129fa0232038c071011a02f41614071800202343078003003a166c03880e5043603061af8250811b000c04680c101ce03ec000877b003a166c10c80230312009c1ec801707b60f740778609024654f495c841d057a039408f955d0dbe049c4118e7701c6259447189b7134e076c231888e82470004304801d0b36086494c8b9481f7039c060808d003a000c2cd82190046062407780fb00e2039408f8123116e230445a88ad026a08049e74123800218243bd801d0b3608642d1802707b2005c1ed83dd07be54f4aae841d05b21b7c73b812715fa25944a589a71e0608042319040823f048c463811f12d5048e0008507083d047e00086090ef6009c1ec801707b60f7caae9083083a255436f8201137e049c78b40fb81de00742cd821900020f6c08f953d2572420c091896b12aa080407d4123804606240f0923b0ffa1ea43f2812312ce4c4c46c41238046168c2c985a10b36048c472961d11ad048e011818926e103ee011800103120f6c1ef89af05461f4c3d487e5283e272c35284e711d604b40ec815081cf035408f40c1803a000c2cd8219011a248c08f83af004600040c483db2a7a4ae449489210ac603040779083125a234c49981310d3e4ffc0ed892b0f4a1ea441f878d10c60aa40aa95a7125e061449d408d80da03ea001c003000202340368aa30dce0f641ed8420811b0004001808d0dbe172a046c0010d4e023405dc77b28c10236000800306ba005c04692992106151c1ad80e507b60f7c69d80230312168c01383dd0dce049c05d80e705b6213409180e311c624c44df81d90d0a1dc49ff894b0f520aec9c54123802e009c09388d3125a24a4495892f0236122c4ed40e7802e009c000800306ba049c1ad80e507b20f7c073892b0d0a2bf415b892081cf0004001835d011a4a6400b86a701760cb426581b9025a009c09386e50dce420c1ad80e500460624342865b0cbe4f843a9838101c626fc4be877111c60e0c7f440e387b20f7c57e8f17106608ac5cb40bb8002000c1ae868520cd0236000800306ba2a8c36f86e7011a2e5418f8027002e049c0ae408d804e0f6400b83df024e2e8c49540038176000c04680010d0a18242839067013a06e483380010ef6008c0c483dd07be197c0a08753124224ac4998527056e1444295892e8177000c04680bd00021a9c9a382c30176038c28388c681c7008c0c485110a52034650288be8177000435393470176077416180230002062403680d1030602fc475892712aa26bc54181510f4a1eac3d487d10f3e1ff415080e304f20efa05fc18303ba008c0c4877101ce02fc2888537134d000e00080e50efe01c4001906702560272001c0030c1e0002001c257000203943bf808d0d4e106c37585a30b26000c34a408d80021a9c97c4023804602f40464023811a000430783d907b6008c21040bb80020f6c1ec860f0841008e05d812311d601b405d88ad03be06240c188df0252008c05f412980020ae4a7e88d6804702ec456818311be11f419780230b42005c3b8876900e203944798265079618ec18a41238002183c1ec83db0a0e1072046c08d023f00041ec83db0c124a64210408d811a02ec1a288d2811b0cbc04680e481f700041ec83db134903be5178000817f02fc23e92b12c3103a64088e0e81770d1c05d40bd817a0002068c77d0a0e57b205ec60b034102ee19780010792039204ec6a7065502369568000800754540724001829a03a4000835501dd00061ef83dd0006213404e80e9011a076c0a6876d01760624000890d0ab603ec95488948003)) (q (ReplayFast.packedGroup 6 0x148c21e41a58c121a94282948083471d4c32f418789561ef20adc5a502b504c62d281308247059c09141858c8e0c820c1c6a124b505f61978e6a82f70eec51b4177839e29d20adc6ab13d9055e3b58c4c82ab0e9cb0441538ed21eba0a8c561278504c635588a0825b130470341218c7629ea00bd2e1055500560988015002e4b5c0968121025607e40a9936c825b04ac0fd81f9002e4a8409888b9057204b2098c015016a04840a8412d8c762c3a094cea304e639f2090c015002e4b5c1cb81fb03f2005c950838b12e500863bb9362802b00540fc8b0f0c76005a00ac01504da09ac0f3401583f607e400b92a1024200540948972802b07ec0fc8017254204ac0108015025a02e445c81a305723a8a090c1f902420e447da801702620a0c31d90a8826307e40908391210104b692f8016824304b40fd81f9002e4a84095937502422412096c1f9002e008400a80b91e42054431d81f91c4e3f1a094c1fb03f2005c950812b02430adc0bd9080802f008400a8131025a060c0948529286a04b40948017024205f4095815702b6096c0aa415b920214ec4c24157920a14ec4cd4155826204ac0fc82b7210104b60988185025604b412d81f9026205f4840815382560adc15c88ba825b005c090812926a2261429b897a8253005c0be812b03f204b44b982b704b204ac0be8017025a25cc15b81290262048487185530a9a26144c081e1269504b6098812b03f2096c852812d02b642a2096c1f9026204ac12d8fb505060962094c017026205f409581f90252241448082b726d904a60a98017026204840be812b03f204a44b9825b02ae4d647da90a50fe61fc43db87d527ee22ec95e898f05420a0c0ae8455215104a60a980170262048409581f9056e4d7c3ff87f90ff61edc3e887eb0f964d640aa812904fa3c8413b818720121514228898512f63ff425f92a2825304ac15b812126be1fec43d817702620484094867d025905de09582b703f22c3c098815b88aa05420aac153002e04c409581f9214a0a844bb815505264af40d14155804207e400a8f210172112c0634153802e04c4090817d025607e40ad815502fa0484098801702b604ac0fc815312e6096c0d290a502ee11540d4415b825624144888901056e1bd412d931d02b61fcc3f887eb0fee1f543fc8519054208ac21380c7121105564cb89810ed60adc12d8697155a0a3c7da415382b204c4090812b03f21dac15b81d30cce2bfc9a54017840207ec0fc837b0e8e0de40b180170242054c29492eb03ba14ec0d3415383f607e41bc816302ee02940958153056e04843b5815506f61bcc0988667045e09663168b0e845f4d3c0ec88ce840307ec0fc837902c604c4010801503050776488852d1229069e29a89d082a707e409881f702ee054c0d381a9826207e40d48fb521520a0c58741a9825607e414c8b0e82a707ec0fc837902c602940be89050242005c4cb85350352257c0d7815506f61d1c379813102560ec40fb84550b0244d4852905f13360c4c14f876902a505de0a88131824205f40fd81f9073e0ea40bb871f120904860be81fb03f226840908385073a262c38f891a824304ac0be89a1056e07e40908939026208044b781a926da262a098c12b02fa268415b8130824304ac2d281fb0b2a07e4090898b04b642547da82c905de25bc85581dd0d1d0486095817d13420adc0fc9081045e0cbc0be89a102560adc0fd81f906f2058c48d81d3077e1ffc00b89d70abe06a44b7815502fa268448d81d302560ec401281f7002a23c4090812f022a06b414e8f12845f04ac0be89a1056e07ec0fc825904b6262c00b83790352058c4eb815512de246c2af81d3066208bc3ff83be84b305f44d081fb03ee07e481c9095212e0c3c4b781dd13c60d54478422f82560ec40fd81f703f20cc48969051212e0c4414e81ac84571dac917935f115d079e09581f703f23f3c7da82991f3507760fd81f706ba1ee20ebc8211c1d07560908efe835307ec0fb81f906f60de43a8959c834f40e47cd827720c5069609581f703f2096c1c9903882fb4dd40be4185816a05420bec17d0b4a07ec2ca8ee507921a3a0bec17d06be16542d2868f0309068608a8efe830b07ec012801526ce04843da818482fb06140be812b03f600840fb81f9002a1c7c1bd837901721d440dc82b3065a068449c820112dd068609581a10752080447e41a39202029c45c41a183f607e41d48393124a1c7c47a4189844638d20c2c021002a4d9c0c1c0b902a105f61d2838b131505ee1c2839d120105de4d0839312e504ae09581f703f244c20a6c40b08ad04ae09581f902a20534587947f03f205c6b13900c82a307e40a8815d02db3a0c1378fb482bb09ac1408ea682a307e49f2414d829a04ae0958397128505360a688f90256250c0fc9351016a114c226895311660b0486e90811f9e436c86b847d012a186c183414d804207e400a81730172115431d943512b2254c29d90e3201209ac852412d83f645f480482ef226904ae095893d02a204b44a081fb03f20b247f3909504d642d2098c1f7207904ae46a8151029a04b44a085a503f616540fb81f90c9a2534095832f06b60d644ab891f0d3613d409889590d1e1bdc3b3956d110621ec38d81fd1f9209c47f1413191aa07ec0fb864d129a04ac1ad895709ea0d6448f832f0262) (ReplayFast.packedGroup 6 0xa4462843878ad215ac197875b038a1344195929f065219bc17984d30756525c2b484771ace35746b184cf070e0492269c32f0eb607142688329293a170c30791fa89a30cbc16f84768953320417c8cb887571d343ad869107561bba250c4a119f60bf463e44a185f20bec65a449985f60bcc6b8448b99f60bdc66642df865e479ca6e8cc105be333223bc4770916323c1798c9489170be417f8d4688ef3314a788c7c88cb15a42b5846488d30bec66042e585ca0b8467d44678452558a232c5dd080d117667282f919590c261848d7105ce35121fcc67b07e10fd6680822318610f562679228870b07f4731430985de0c0469e427b857e0ad451941bf8ace15a41ea84a107ea329a0bcc5650ad20e9a0a6d49d08d205343af827a829b11740a684690a524e242cf863b06110536a4e81c5091606dc1c283f9029a11742e481c9037e05e461f8cad0286353436e91fb29ed05e62b28569074e1b740bc8c8f0292309a0bcc145028e30ba0a6c179029a528a1fcc41929390e160a6812482f305340bc84af09460e14a4e8415024a32b21c2c1790956128c1c28d81293a117429485c30db61a4c2cf83098612117a0bcc45d292e05340bc8d7d098a0fe20bcc45d292e05340bc83f9824a329a0bcc45d029a1264a4b94ed082e30ec6db817918d2111c6d18463081236420bcc1c90aca06dc2b380a502f203740788a0f0a5628321c2c14d09321174a4b8465070a35f42228da31b6e118c6c8840b29390e1622e949708ca358c2e2814d0eaa1d340db81bf096e36fca6f9243070a0df41fc91fa870b15942b38af70a5614e45888385160d119622e814d093212bc25184ab08ca11dc23381030952360466994df29b912a6a4e840b082a369c6dc84631b2911de25784ab08ca053424c8477293a102c9638ca31942118c64e448b882a527223bc4af095605346ac8c9919a60a2c8ea8c6088cb52c422684451a1e356413c8c6088bb11a429487550e9a15a42b3856b0e5a11943108445003e126c23b845d1b9612ac6c5445d895a1172234c14d091611a4594448b8aca159c011848b0a5614c4599448b8ace15940118b310a6e2cba232c14d08ee122c23284a9093112ee29585310a6618ec5994499893214cc25d44659b6a12b423244bb8aca159c2b58b1d0a722fd2254c463095212b425184ab1b3e375c2048d8a88cb368ca4c8464895312a425c84c308ca52646df8d91081235f2254cdcb251a367a24cc5650ace15ac58f852b1639122e2458db7293236ec232c4c708c9122e2568dba88ef053429487550e9a11a43988b2888d305342b2856708d22c8c59244698aca159ca68446588d21192233d49d094612ac2338cac88df1b6c9494469a93a32d42618467882a3262232c4b9195911762618d7c883f1b9c28443f98db6527213dc63b062d053620f814d04f635841fc85370a561d340db8567072e0f345ee43f9836e107c0a6827b1ac21d341fc852d072e0f345ea43f98ace0e94603427b829a358420f827b074a119213dc14d0a5206dc0df8199293236da0a6c41f0a5206dc0df81992932066ca17856508ba119c6b1827b029a0e94605427b8aca159c1d28c18829b15942b5853117fa09ec6d184631b2205342298d7d096e11dc1fc414d8a521d7c3a6814d0cad09eea58844d1a2609ec6e34467837e14a4a17841f08ba15942b485670ad6119c5fa94c717dd119e20f81bf0a5250bc22e8465036e066c05785650ace119c602850d08de113423487110e2a35ba237c3a51abd119e22e8465094612b4255846908ce118c23784531b0235d423bc40f293911be294875f0e9a195c22b840b082a3652234c5290ebe159c2b5844d08820c5c2c78ddc88cf357c6bc871708a636ba232c5650ad2159c60a8c190916302a22ec56b08ba14ac2968beb08fa298a22ec5670ad610f423e94da887b297429b8a6e883f14a43aa874d0c761cca1fccda70a1a36fa1facdcb060a337a1eac3f507aa32d21fad4fb29dd0fc6319863904550f7e008923e87bb01049c843db87b611dc5b384f915290f6e5498b7309f62d921ecc3b30f0619d21bac3750c120f6456584f115890f6627994b486eb2fbc56486091e0904e61ba813909c10efe2e186dd29e50ec637f9576875f19341b243ad9e823cac1778ef88757170c34a43a790762b6c566439582de1c2ca15849d06f90e3e051862b04c902ee30480ba870f0e1c2aa8b6c870f51f48fa8b6b25ae2d4c5b1852b15220e5c1c3438da516177ca4e4389819e00a21c3c4f9068e557a1c1c2370b6600c41bcc05701c2562a1bac4df27961aa416c436fa856112c426436d8eb21d2c37540778bee16142fa402f805e01da1abc7c70bad0006000884086a7000447642118002084219ec001110d0c860008848862b00049e043138002180a188c00109750c3e000870685bb00041f84169800205a2032c00100c90b6e000925082c300040b042c98002472a161c00126dd0aee000938e856700048e840838002020a155c0012a450aa600092388547000493842a180024fba106c00104190a7e00092be853b00049554293800222920cfc001033d09a600086fa84b300048fb422f800247e2014c001005108ae00085a8840308041358eaa84033ef41378e8a83cf13fc7e541dd85da42f2039c5b700e5073e414848283530da45d58990834f))) (q (q (ReplayFast.packedGroup 6 0x64166c60b04a2093c8e1425fa9021bb42e282ba849f00543a995b9053a57a4a87420b8bfe14fc03e862304c64f7405093e1050a164c1de827f00de4d4c0a18e930d6e1a4474b4143802a17f42e0865501870eac115407d8c9e57ec03e85ff062e17d203ec64f01360984a7085972bf6164c13f8287071e19dc0a1846d00fa093c06180470c05030e143827f2036193c1de80830186082c034847b202a40842318bcd174a0d0c55b4083802a00a410d8167059a03ba03ec09b04c2538400a804100fa020c12f80ee8287193cafd809b29c2098433b8593002a183c0a180d90082058c077808104bf097c8f541438c1e193c04d826129c2165c143827f19e2164c00a824f1c46189c14d81431e164e94023818b01de144c12f84668c4f193c04d828704fe33c40d881b3070e180a307c64f01360a1c13f859324ea4e94301c2f51e1517fe29f95bc8beb17d42c9c59304fe09b414382851f663fe49f08e808bef568c47045f588da08ca2ecc1030051172e57482b715c908ce857834f2b95089e2c98233044e08fc1208f9b1c2605e480545939fe609ac1418281212e452c9f08eca83cf164c0f342958b920a5208ac115023604744f3411593ea045450545bd9d163a44747856f090d16ae17c82fd1fc5159618785648b5346dc80e82832219097e166825f0051169e5bf8b7d2225168e7eb8ebd051643722d0c30f0a3d16763a487590cb9166e5e6833b175d16563ab85248b270c143244581967a43fa2bfcfdd211a09dc8924579a7ba26422b9ced30ae515d60dd920e8ae7501486944e1845e13822b8c0ad005115ae15e82b517010536320814c823304645934201a66202941008fd704ea42222b4c30522f1159e1fa82d88acb189c2204563861e14922b0c3b5004e07222afcfdb1e720bb485d455d85fe0c047a0455b937a0c1417691448aa715042a6d0c30a8f0bfc796454185e60b8485a452f8f1201da28cc44d018d039e28280e68a2f09740b5935b240d14562e383528a27019c03181c489ff043c33c921e89ef017403f805b070d0b5e80682ed226e0c7c806811329ce178c2cc805f048e084c6b687cf05da0d9c36c913705ae0e3490f837700264bec04544f583160712101c043040513ce27984f51f0a130c7b044f5895612b47b544f396163e32277c5df01f61954150822b0d560722275c0a1038913567f19129047a391a1ecc3d909aa05240a28efc89ab38440a38df487b3270470e40f181e20f621eec0f107b9038e07880e285af03c416b44d381e226b2268c0f10e5108460788210895303c42a044a181e21b3a24cc0f10b3901ee078807a891703c4a5d448981e2546a23bc0f1299911be078867488d303c4a01446781e23e92232c0f12a0d117607885d8883f03c437843f581e219ca1eac0f127e90aa607882a8821b03c408643ab81e24da21c3c0f111450c2607886fc85cb03c437142df81e2486a163c0f12469080e0788660839703c490141c981e21d8a0e2c0f10395070e19794152a3e2e620dfc1bf03862d942798b62838713e473241bf951e2a442758a92836f118c02b957b090506562cc8671065a284498d417980be092c98b414d8c661972078d49d01e2170c0e2814d08361b740bc85650ad247ec1d38d42829b03c40e28179029a30b4337949b29390536a4e80f1038a05e436e85c3029a47ec660414d81e2053411a85c3038a1b740bc91fb1a3905360a681c501e21b742b285690c1a398a0a6c0f10b86071436e817923f6537c6a140f181e233ec6b8827f1a6903c60e285650ad20654a4e80f1083e359a078c19502f234f46668305192a040ca7c81bf094e0654a4e814d038607242b481b71862080c6ac840b08a2357462e8d6101e2133c06e8a5a8407065461881bf094e527466685bd038a080c1248d011a4601542338d60840706546668c31210a20148ff81bf094e16f40bc8d3d038a0b1c186831f1a020fd402a8203290e0ae469142c7a97207120cad49d037e0c041638cd309620c0c63e8179198207141848195100a1e1c1c38cb905ca003c16f41958b7605e4660814d038642146158043298a0654a9f8c50870f0c0418481bf05be003c23283d519ad0c260e285650ad2107c67242e5849251ea16fc301060631f40bc94a519810b1e180830318fa05e466082218206529a0dfc1bf19be372c1808d62837f1224a4b9499037d07160e282211aaa351c1808cc48523007c133422188ee07140bc8d39029a070c0818c89289e354c662828f18b105e60e2822105d60b9c67d8cc529be527467286dd02f108b64fd89f709e227f2110c2c704420c246664221838a351c2b2856929be359ca4e86dd074d0716a4e82e5038a11bc110845c838b0b942e18221065e05340e181c50eb60b7c1948103191247eca2786db18da359c1488dd284430b94a4b8387065e07142b4875b0ad60eac1108469045a0bcc16f8d630656133c94f8d5c845b0b94a4b83ab070e088423482f90ad215ac254929f194e133c64e4221845a0884a4e8cdf1856133c2098cd687570e1c1a2834b065e1d342b481b724862aea172c4a105ca0eac08194f888d3337c2678ce687570e1c24582fb0472311a1c3c38709160e1c24c42e585ca11a46a24387a93a11bc1978387022611da1c3c32f0eb607142688329029a070c1c38c7d02063224666944f19ea) (ReplayFast.packedGroup 6 0x170400a85fb0f06194c061414f88d617c415c879681cf089c141827f00fa039c1ac814f02a6094ca31834127c239748b8917f0706459a1a0c26b04fe1f9c8538e31070642720a9c14f00fa039c123815327c2196a0a9c28304d609fc85487e7214e40e422685d5213e0d04a6c414f844e01f40738359050209fc0ae8edb1dc20e3c76c814f04a637aca3183831dad053e1238e9d0baa053ca6c40e7844e039c9ba847b24c609ac13f865b26ca4d9c9a693e1035e1d4c3f390a71c620dfc31d823701c2285c5138a151446054c500447ba6ea119e02093672499039e140828304fe00540ae8ee31db63b849ee8019013e08cc1ef8deb26ca4d341c181b100de19143218ed701ce101a119c1e901e9089e119860d044d0ef602a80750f261e643c3880f296e459c2058cc322b50dc6141826b04fe42a43f38e31207200c402a80750f261e643c3880f1986426c222840b213e52dc84e422780fa08cc1138371050609fcade80d50c1201bc85783bd071e4f848b680c71cba45c4a0c865d059a1e0423195c922ce102c207915b22ee16fc27e8b84877b0354141826b04fe42a43f38e31006208d41de903900aa01d43c9878708ce426c205909d089a52dc84f4467846a2c221dec0d5203e427422681b7213d0dc6141826b04fe05e412695bd077a4f841b8821f20c5089e140828304fe057477193dd0c460284131846701e6089cade446784fe0a040ae82831dc6039474e821f049a0dc4ade432b863e518a119c32b0466119c129826b04fe01f432d93e10fce429c7188383213a518c1ae831f00de425432f877505de1a44855446784d609fcade80d50cb64f843f390a71c6208dc2d980310706427480f9039088701542ea9488865708cc135827f00fa0cac10e82470cb64f8422687e7214e40e484f85b30baa17c41a0c86f10ea1e1c40694b7213a1034661909a865709ac13f95bd000a196ca9e93e1089a1f9c853909d213e08dc221423385020a0c13f807d02ba3b8c76d8ee127ba188c00c80a104c608cc0798deb2b7a0e0c129824f1dae197ca31874728f108ce13f828102ba0e3c76c85b3046e0dc4ade82471d3a17542f8814f90de21d43c3880d296e3b5c206814e844f194c0a1414f99863b52072c5df002a4f7431185c100320284131822b1fca1c141be40838082017c041407d80fa119c049407d88ce03941c7807d046640040a7846d044e164c063900301e622ac16693e12bf6118c32d865d1ffe18243a4901f215e0cac1a0446781ca0e3c03e82332002053c2368227011200140638fff2006110e23182cc8467053c23680e500fa089c1b8809300fa089c072814f08da0dc42c980f327c2196c304823286e30a04141838f0112001406382cd05fa4f8422142fd9db23b5c2318eda859b2e345a7414f8bfe053c049425b85fa403a0a7c5ff0c1a14fc072825b0bfe021c040825101063a54311826327ba028403e900b0b26119c127814f0d6e403c32f82b58eea1a4212dc5ff012617fc30685ff0102021c0728251010614fc12d4083a9c2026c2cb808304c1096e2ff829b01ca0a04141807d0b263b8c9ee86230142098c233825a81d3113480040e581ca03a40d2c089012503a6072860d034a01f47da826f1d0609c480680e5044e402c12b82510102113480080e90a7e0ad2074c41708223ff47ff80e920050ad603e81a5199203942c98371056a401a074c5b11916118c074886e834b0394306853f01ca095c044829b04d601f414190a902ba113484f825100be429c68482270b261f9c12d86b3034a470c1b880770bc2105c4378875213a426c3c3880d000d0ad635d814e84b70d1c1a7935281cb0ad403e8fb50bfe11b4072826f1d06089c2c980150c1217ec857813301ae0d2459a825b168e0b0e150837e8267182485780ed0836160cae582cd200d039603e900b04de3a0c138900d0bfe11b4113801501ca1acc3bd908300ee56e432f80652b9221bc321836d111619b4408844d058619f427490052b964004aec81db0a0604ca15ac07d044e164c135828302ba42a415a87e70bfe11b430490af077a0d2423d840f2a7a42742268b4f08c6427a23dce310bfe11b485181492b950ef630490af01da106c2c195cb21460b3627e95c8856b09ac03e8593002a03943bd95b90cbe01941b6866f05c24252072c5f50bfd01f603e860d00fa57e415a407d859a182416682b508da09b413f807d0b263f14120877b002a56e4000865f06da49ac07242cd8bea0ad6136827f00fa0a1473d82871f8e17fc15a844d059a3eea1b8c60b0ef649b41b8838d04350b3610e860b1f8a1acc03b8875101a21bc3c381a504a21dec990929f1f72095c7de91c3000e222c20b8fb6856b17fc3068593077a17fc29f935300de09b413f807d050a39ec1438fc71f8a095c35d8fc1089a3eec2088fbd08e63ee42318a4505722e02003c5b108c6001c1f3429f88624e92105c50d14a901f62c983bd002a01f49ee8cb70c46006404f80a104c6082c236829f08f60b3415a447b8ef61c0431b82bb03920b7c32182c2853f082c236807d0c46098c9ee80a1013e164c037829f028657e214fc06f077a005415a8775083e0eac14f85db0cbd0ad6aec83a9260a2bd415a85ca841701f4311826327ba028465b80150bfe119c037820b02861dd4380863704a20eac1c6822a88cf)) (q (ReplayFast.packedGroup 6 0x3b7c17e85f70ade2d7a0aec0b308a608348f8842082af08dc11a8e5a82671c9c23440e782060662072c56f14ad01f6287842e80e7174c068406b84d609fc0ae800b07720a5c035860d0c124bcc97181bb03661f9c2299365213616fc661880f0fae0f74718823501c20b1428d8b8506aa0dac84b406b84fe0574226826b08a6426c135827f00161f9c323865f0ef61d1c33492e303664d9489881bb25e6429c11b92e1052e0f8401f8cc301a2203c40385d10ba61e643eb87891052427403b929f00d638c421280e1170613a426b82c5090e290c0ab8a630a4e557c295843c80d74b8c0d9936522620014123820723d6425a031c3e1084a14141b2402f802a0b0a005c00b01ce01f409980e526ea183430480f301ae018c035826d050e388c7e39021071e538404d82612036031c2cf80ef0342118c80a832b1f5608a4017406b81ca4dd4005860d0c1201bc031865d0f02572409980d701e642bc06a80e700fa384c806900304e23ed41c7809b04c2031c07781a10536102c207832b1ffa401c7cd84fd00aa01ca031c0e5026603cc005860d26ea039c9f0806300d609b47058f9304520d5a035c0e526ea002c306813301e6018c0738e131f3608a4165406381ca04cc07993e10fce002c3069375262e407c03182b6805f388c7d58055002a408445580d701de0b3480980490816105480a806b205652dc014881b02061e640178f0a829f015401980750f261e648ff880f03e2161443840e58016093c304878300de1974005860900de093c3c185fb0c1a0ecc09980e7002a03940b6863b08a60fc422a844d029e0fd42378469061a1f9c1368e0b1f863f24070871504f6289a186cfb5201240047f39005201e130c2819201091d03969b281af0c460394061873e859b0384aa985bb271240d2127c60d2b7904ce166937501ce002c09982cd050e01f412684130836093cae580eb0c1250cc85795c909fa40ac15b901c82670b349ba80e7059a002c03e824d0266093a166c00b00fa093407395bd08ce3a540b682b987be4f72005c00b0cb50a6613682871f8d002e005937505720a64005807d002a0c34166437189ae3de43488bd2859b0a649f080e7059a09b47e282b91c16090c00583578c7602d4aec839f2a890b3614c82b9001601f400a82cd061b094c06b88ab268254ac05980ad089a109421080c700d2518c94f8029063e135c50142cd81ce402c15c8e1304860a6400582cb81ce18ec05a84552bb2172ca1a90090a76572215cc29927c2002c04480eb000a1f9c9ba82b7a7c2039c929844d03420a6c1368fb908c63eea14dd00108c63ffa14cc00b053203ca0b6c16d04da0a1473d4299a6ea093e044800501ce54f40d0824f04da0a1473d8e8b1d0e0e3c137c4631d11093e07390031d063ffc13784631f6a0e3c80041a18ad60b320a7cffd04da3eda008c0550baa090c01985b1029d002e005801104da039c03e824f03424f847e28e0b1f7a090c070829904a64d9c31d954685330a641ac83408533407ca3a41a1849e002c008828501ce3a4c7458de5048603840d0825326ce0e8c50041a180220a1413680e7034201f2127c00b0022039c03e8299049e119a14cc28504da39ec9ee83df049f0d7c037934c81f33a5c1758e7e81d31ad474b400bab7a0044142826d01ce01f400a80e904a606849f0829904da4f847de8e0b01c23f14ade825307c216c421085e928c60c3418f8fb12b7a0874438955307e22014005866301f20e2c16541a19cf64f743118019003e0284131824f0cbe1d1ca35837c81d356f4008826d01ce01f412380e927c23f147de8f9303420a662298fb6834317549f095bd043a16c43f785f105720adc43a880d105e18ec22a83e3090e294429b8fc281d356f414d807d048e0874008828504da039c7498e7b1d1639e41c793dd1d12027c0748e85081a3a1c23a805908c652dc40d8791227e0ae415b8a4481d33a242ea8e8b0b621fbc2f882b910de21d43c3880d105e52dc1f184871d0e13e420888128023039c03e900b00224f847da80e920060a641ac81a104a60d06a3194748533498c073846726ce384c31d8455048603845138341201103a6073801101d207ce2298ffc81d3039c801807d201600449f08fb52b7a0684709825307c210842f4946306ba01bc14d865f0eca03a42d883d101c256f410e80e727c23ed40f98cc7002a186c438955307e21154402880700a601443319009102220a42c59457090e17442e781db0a1d068610e8247089a3e6c80082990fde3ff42068fff06ae52da008c0e71d0609bc7da93dd0c46004400c80a104c60dc49b380e700fa400c9a680df0ea601bc127837d06be1e14a628a01034227a21b8c0e71d0609bc7da862304c64f74050809f2b7a039c1378fb5071e402c03e80152006037c1b8838304a617a4a3182a128f10e0e10e8247081a3e6c3f48ffc86e3039c80190011ffe11d42318a45056e28aa113c5b12a99054e2d985f1199e21d2073c0e7070601f4124824d043a089c0a9828304fe0dc41c793e122da45c472e9063006203841de437184d609fc3f38e3101c20dc21c1c22701ce054c1c193e12bf621a21c1c22701ce054c3f3937504d60a0c13f90a924c6119c9b38e310c76115411a80e1144e42941a0ca230a7628020a9c281050609fc0ae8ee327ba188c05082630187) (ReplayFast.packedGroup 6 0x83433c810f052501f6142824106d63a0203ac5b1002a08740438c8b10de21d43c3880d000e3a24051862124f21124014816f0e1650ac1be849309390146035802d050a05b40058005043a3a4c14b840d1d0a01443f78e7880a300141538207048e3a049a694fd23d500b60358e9500a205b4311800b005a014e2e080150c8e483c32a81f105590146035802d1f361e1400593bd1d063a5480585d5052e400c06f82271ffa03945e28e12805b01ac0298e1300a2041403590031d0600b406d8e9502da002c7ff93e900ae03f403a87930f321e1c408880f00fa16242c295411ffa1114800829b1a6d01f67ff831b07ee133403e829a81fb01ac7ff805707a63a0c01680db1d2a05b431185c1002a177c115800b054e0ee411f8ff3241619541fa846f09163f9c802807d03ea03f4800829b0122120c415878a820b01ac8018e8300a6384c01680db1d2a05b4028800b054e0a94205840f1ffa401c08284610f92050c2249008828715bc25b848110120f92082c06b1d2a05b431185c1002a177c115800b054e0ee407bc40f0caa183423783c480a70144125800501f601ac74a816d0c46170400a85df0456002c153841b00d63a0c80180df00164fa47ff816d1d2a401c9e5807d0536286c15e805280fb028c310927908920e52029ca53148a133c078900480a301ac0b6800b054a3a0c74a862300fa384c0288ffd0b8e00b406d900b04860054801844f088a40249049001012206dc7ff85e9253e14541f784090d52401c24a856f090e20c43cc879b00f202a40a2817303a90146709900b052e332c66390030b6200b406d82432a822e14aa9880f100e002402980510f361f5c3c4882901520b1403b848703a60d5427e8a072abe1ffc0ba81ac80fb01ac7418e95001601f47fe900301be111490480e5881a105c8039003089e1114804829b0ade554452b407d80d6402c0b68e9500163a0c80185b1052e037caa0880f100e1f5c3c48829090601f46458077058a3ffc35983bb000a081c1238a351fe501f6230821d048200147f9829b07be188493c844902de1c2c29184ff06f901ae005801504fe09ac141828100d63b8c854814300fa031407290630562087cadc82a3018a0ac43a9809b0c9604148ad80490832035c07b837d03c619bca6287ce820b418c06a82970b7e08dc3d68e5c81cb002c03e80d502860a0c13f826b00d642a41408ee301ca456c8b884191cba5064018844722da102c0db916681cb055ca0c8e5d22e216fc15380c501aa039423087c908f2103c8bb844b198645ec403856f1a51039606a80e52ab6459a072c09b081e45dc03480d5002a02cc5c28029029205148a58f59049204141e2407d82860a0c13f826b00d642a41408ee3001601f49de917104f6456c0248419088e483472e916d08a20384072427ba0c6087c14b85bf046e397402a80e12aa508de20984bd22cd01f61528235283239741dc917101c201f48ad8049241a111c228920922da03968bd9171081610548b391772a4e118c072407d81c216fc04d9553170a01f402b806722ce3d64207814522ed08d6020824b2539055e15283b900be03b41548f5905ae0be48a5414380d6196a033c09b070e063c03382a880fb02e49d280131eb21f3c17c82ed229653d489b406b8016005403586230c8e050c35c807d0b8219540ab920f03e306ec1d585fb0455055e32a85c101361ae43238623077200542ef84ef054208ac16f83ab0d56035c0b180b9001e183410c407d8016191c32f874700d6050c35c807d241e06ec1be844d0366026c95c84530c4609fc14b863908aa055c98181cf04a607c482b91591ca616cc23541f1807e330c407879903e2396c830916f01c2015403a41f181a217342ea939d1c56416c82f905920ba03842868a20839f005402080d901cf039c18a41aba29a0c147a6407d8016191c32f877b0e8e1d243b2934d0cd201ac0a186b90c4609fc14b863908aa1134229920902ae061400a807d1cb645bc8b5803101c206dc0d5916480fb00542d9807d22ae394c018837922aa06ae2f481a1045501f62d98015007e034466185890b9a174c2e885cf100a203c11588110fae06848b0916322be356c72a80e12aa62e14162800900a601440ec807c834301a494f842509ae1a4433d82cf23b653a20c2c09b0d72188c1dc80150082017c014816706fa0b4c083822b09a6082441a415784fe087415f823702ae45648b7916b000a330c8b2880708c6073a0a1c00b0c8e01ac311828104fe00540c292b9055a483c9de8e9d04ba06ec0d9821f26ca06842e0865502860eac11585db0bba48c431082fd14360b045a741a184fe0a047708edb0b6609fc14081851d3a087c00582970fde3b542228ed91d3a175414b85f108d621bc6f58787296e103476b41858016191c0358623050209fc1dc8015030a170432a85df045611a41fa8ec8830b0614079808904fe0a0477085b3046e061407980051dae322c43a880d001615f40d041858c7601ac00582a50c8e197c9a681ab0ef60614ac7800b00d60a940c2828104fe091c8f58eca83c314bc40341ab84fe0a0477082370016191c32f8edb269a1dec3c081f11bd603845138a19144a288c0f0828304fe20940d541f184fe0a042d98237000a3b5c6458875101a0686005800527d209fc1408edb19863b542278445082e)))) (q (q (q (ReplayFast.packedGroup 6 0x124323952d002a196c32e93d9081610543a4878113d60e9c072c06b20560a1c803402b80560b0415f8b5516ae13c45a9402b8a36047c15e881c8013039400580f7054a196c30685df0c0a001c323952d00a201ac1dc91cf00560024709900d1ffa400c070803324b2201c4148483090e11840a1829b081e4a7c8f89007027e15bc8048193031a0712004c02b0016039407b82a50cb6177c03582872042014471180e1202600cc00586470cba1dd49fc91cf0cb6183430280f7000e54b41dc80b501f200240a1823f08ae3fe40c9818d08ed00ae005864701ca19743ba93f9239e03dc32d860d0bbe1814003952d00a201ac08793a5017203f401580f51c2640347fe900301c249644038829090611840a1829b081e401c03c84bf057a291a0a1c62b0882021428e814281eb01d415e82bf01e9043e005864701ca19743c087750e92473c07b865b0bbe1814003952d00a201ac00a80d5016622ac06b810f1c2640347fe9003006649644038829090611840a1829b08ae01a4207929f0052138c0a2c4930ab1050e3159279010a4e741be410f8016039407b805101ae001c06a86470cba1e043ba93f9239e196c304860d00d60a1c03a90131c46408415e823f00663fe407c8369063e0df493c8aa12036118c80a840f0fbe40aa07bc06b053205c2062c015018a05141a940e58016191c028800700d60ee400a95b9089a115490481431c264004801900901c203942ef865507e203dc237814505361684105900481cb400c7fe844d2412115431d95b9002a108421285e9253e0fc426b810f0b4203920a1c0070016191ca968051077200540a185df0c1a182432a83f107ea11a40a287b5008e4e940c7818b26ce144c10c836b0261051632392f301ae0eac35c414384da002c003844d241218ec31986472a5a014403580150cbe1084212934d0e921d1c3bd85e9253e0fc40a1826706e1050e2f481a0821f17a4323865f0ef61d1c3a4934d25e6068435c410580a201ac0058297020a0a1c7098ffd1f3601541149555111104168098e231f5608a40a780e1204103f603588771e15019e04d8067274903e6810846124124fa4225840f2062050c8154079828a12343ca807881eb29e450440e59c264004804900501c212ac2868a5c80a3001c035800b0082014414386472a5a0b6c00d80e5257203d432d860d011503d695c80412262483c0d981bb241a191ca9686330d72115402981cf23ca197a072c6472a5a010416d83b9002a039406292f301da02242be810d000a4fa404280e92042196c32e90152036106c3a48463205627ac1ba40e98c8e54b402082db0772005435c84d302ce096408380fb06fa1d1c32f40e5ab72039411a865a81cb191ca96804105b603640af801b0772005422a82350c76197c3a487470ef606149f992e3036606641ee88930622082434883f881473bf41818ffa80a3001c020806b001600548018051201a09c47da809b0c8e196c32e860d05b6104c20d87490f02006c9f489eb01464ae404540a38836401c209809b0082191c16d83b9002a0a9407d823504b203b49da8375295e0a6a042c09b0c5649e41b7844080a301ac801800700160ee414b801500a2402c2e084131ffe1134800829b010a3e6c3238235118a4bcc27786b8810b52dc40d88150f2220ac2eb82bf0905014602083b9002a17b40168647269a54b432f82db0e8e1dec02892f301da02240c284d30b1a096472740518c8e54b4020805f0772005406c81610c72061490381b307ba081c12391eb1fe500b62f682970f0a3e6c3f781f2800f01ac74a802d0b82001c00580c501e6540c0b6862307720054209841b27d2204c02882851d163a1c32392b901f613bc9e5927904de0dd2028d3e90b82188c1dc80152006191c95c80fb09de4f2c93c829b06e900b6035884b000e002c06280f503c603cc11980890c8e19a432f92b90d0a1d1c0168e8300a201d6aa2839d073e2bc2028c06b000e03cc0028e871d163a0c00593e9018a03d40f1953b046605b415e82411d020da418f837d24f209bc550402d8016191c32f87470e92001c34292b901e60224002806b10960314a9d84cb0466540c06a816d050a400c0168ffd082e401c27283a6805b3ffc2e985b1044e550412088071fe620a41b48483063e0a6c008c37d24f1001e035802d050a3a5400385c102da188c00583b9002a191c32a85fb045611a41fa80f8800f01ac01682851d16001c6f280e11d263a54005808500ea014474280111cf102166f28e8b1d263a1c21084451d12118ca25807daa6e120a028c06b02da002c01682851d16001c6f280e11d26090c74a80751d0a0144230878f2a7101d61428e8b01c23a4c121829708123a3c2278e910b7a15bc418882d105e1e643eb885b10ea01e41628077073a0e7c27d854280a34a7c15383e1084a1414334934d2b220026513839f1431001e035802d050a01447438e931d2a002c14b80091d0a16c40038e79010a175c3e28c8a80133a4c2e98e8b082e3a3c222844f1d123a44231856f08fe209c4178787102221d42bb83f300121334267842d08563a342c3850b0bde43cc074400780be01ac0b6800b054e00b41428e9300a23a1c2e993e91d163a542d880750cbe4d343a3877b00fa322c43788750f0e20340038e890146188493c844902de50ac068837d0056) (ReplayFast.packedGroup 6 0x1c00480631fc216fc2fd80d502f24c5c0f4838f1c8a013c04a95528057001c004911301aa3f8466188071052120c2319107101e1e642df803f2572412c1c780591c120a5a004c05500c6002480f841301ae473c97991f10c0a17ec0158049a4f257a494d402b80aa018c004901f244e1dd4209954f047e191ca96857d00d2103c20581f70bf6031c20383c50166115c0a2802880130a840158415286608fc0248055013600240fb80070b3a3f6c4f583a68057015411f809b170e0024a9e86050bf6001c483802b010a52bc94d8491074e14247ed402b80aa08fc04d8b870cba1dd40048063000e3f5c43481ff18fe07dc2fd80d5050a383407680eb02f2002c14d807d00560692004c05500c60024979928102321054a1993cb074e1f8a08cc00900aa018c9799317009e17ec0f4817901aa08dc1388889012b08e41b58232801316e402a823f01362e1c0048415050650cc024953d03ee001c06a859d0cba02d44f58775088e11441d3910521fa446c3098463051e0464296940b163d002602a823f01362e1ca9e86050bf600241c78085295e4a6c059857d092e124416d949280130354003828d0506015403e809521b2436c00490d68233120c9308428812b38ec71c82871c6d01f611f809b170e54f400380fb0836241c9e590e121b20a6486d4055823208fc02a840b054e01f40038faf0c2a111c04a411980aa102c153811900fb4ae400380d5071e3f547eb8f9500fa3f4a153c27700aa102c11f800701aa0a9c08c90370b0201f42239086854f015420c8063081622ac20a859d09ca0a34a1992b9000e03541c782a721b2436c03e903c854f001c9228e630b51015602a82a1800e2c3a14bc23f000e0354138841b0fc6112c2bf84b70ade1e8a137c7e304de052c9e589b504b1015602a828303f208fc67f809b25725124afd838f0536001c14b82a11fa2103c11f92b92bf621a42db8871101e1e640198063000e3e547ed861106d63f32150d2b9071e001c06a82859fa23f4c0048fd480fb52dc231807c80ab0a14146800701aa40f402a90d6850b08fc14192b92bf607e467f809b28920e3c142829b818e21a411f8063000e010407680eb0826106c03f859d120e27ac0148167038a09641b48bab219a4324863829988c60dd204ac0071f2a160404a8fd483d307a49674297800e3832149c61b01290a3e7768482812b02542318839296d0a1e231878f1985015602a8223111108de0038236850b001c7068e45051a38d2141c0071fae43741469112834b069418e427f876e08ac08283f52c150026231800884f7430c7e6828d21a509e60038c531a5e0a3c65e427395160d2454a4237846e43da138c007171509b67e790e51c6a08f4136426f97560da41194207a986098a0d2c39d07520e445df405380a6192a0c3c7750e5d018e044932300c6182c12b82530cb60d74a7e834080c70224306952b0c1a196c99185190112183421284210346035c031865b04a606949ba8007253e135c10392f306fe0cac0c38f791fa23f6425884ab1fc651347ee4187800e09cc173907c80c71834044952b043a0224991860d0cb6001c06a826d034a4dd428c842521ae094c7e7844d253e436c26b806321be0c7c85a91e1030e43a4a2690e284db3f3c8728e3521b216cc018958c84d3001c7e7903d1c6a2c2486b41539f9e43a41828f2e81d33f3c0a990d6810703a404142619f9e1504861424b800e341c1398cbc84930e5c1d183a5162d090e00385a28253001c1218129051609e47d74129800e04a2116ccb70459090e00393e48483001c8618eb305163f320ccc6310c6e09a40cc423f800e193c7e78eb5051e439a11bc007167d08d630d83d68467001c4ba422d800e341c9f38c528453001c5814207a6524c8c9f092b9040e02240d2924706c9089e01e8ef8843f0ca410687490eb247ca106c1050651082e0e0920b056102860508266841354cc24a901683eb170c0f9c4690d1d07c69978028821b0c44624810c83c71774a33400f876a0724163800e83b71c141c041d585761ba20bac1751de1074e23493d282474f840568122839f10dc3e441a38e8e068a0dbc6e1243106b6a3182528247048c01441a18c8e18ec1e14199820a0722005c019001500ae058802a83170d8444541858ee61192095c29702560ee40e482b1020a179c10c417f8c8e0a5c09583b90ef60aec0e441758502409a09cd22d027105c626284f282df13cc264907482db187c007c7050455002e007800a82c705fc356822a82bf26f42ad92cd2059055e0ed887c81332ea404c8bde829f4ee494f4143887a14ac2968a62823f4fa4a57410f8782116a082c6af0d5608aa07eca69045903e618780f782d2149207ac773052e04ac366807b067903be2a4850881cf1b3436c81c881cb188c11540b98da61b940e4409986862af2029c16300a501ae15d86ea805b00b476d4053813603bc1304051813202e2016c0df01b6395a015c21902c209640e2400b80360b6a004c5b70f1e21c2003c00700160054323952d00124ae490781b326ca00b402484530172196c32e93d926a2183420584150e9227ac01580e4805b0024082800900a2002c898862300a6094c5ca80070d72483c0d993650376191c03586690cbe1d1c1be802d00ea005422a80b701cd00b6016900a8013002c003800908a6)) (q (ReplayFast.packedGroup 6 0x7c400483df002a170432986090bf6023c078804101b2022c9b3805d00be02ac1b440f1811e002420985fb0c12106c0f886530caa0f7c00a83f1029a0dac3ec80f101f609940bc8229000e08040f3836727960e1207dc3b307ea11a4209841b0b820054105800b046e022c021812a81e303ec00480150bf607c41f886530caa170420d8609011e05341b583b307ea11a407887d907be112431085652a52031494b812b874e057a07dc0150bf607c432985c10c12104c047925327d207040bc80ab06cd023e00484130bf6182420d81f10ca6170432a83df002a023c02080d9089a022c112853f147e053402e805f00165384055824f175608d41c28fcc811f002420c84130bf6106c0f886530b8219541ef8015011e0ecc3ec9243035e06c40d9925307e20534078848b08d20fd410f80fb241e0994095822906ea001c2bc820122120bec0f3412b889215940d3408f801217ec304841b03e2194c32a8015011e160c51f81b1036606d41f8814d07ea4a5c10f80fb1756483c1278204811f002420c84130bf6182420d81f10ca6170432a83df002a0fc40a6812b02820994127827f1756023a0a0c3b9001611bc23483f50116010c0af8141074d04ae32a85c10ca6002400a85fb07e206a430483df089218842b2812b04ca064a095c3b9001604ac23787dc8353104c2fd8609002a494c9f495db032709fc0d4418d832606341ee4269853a17aa11ad0fd211644348828293208d079e7e98f9503ce3f52047cfcd1d66431486390cb20fe43240478234841b0bfc1808f4e840b430c2a38fcc83e3196c20c8413083618242ce8009047e0104045801900ba016c02f80d9241e4d449b3826f28920e3c1ea819308ad079e1498fae83ab3cc47e882ed216d06267e68f2d05da42ca0b9d0f91fa20c147984171841a07dc192416f895e05c48c9416388220f120aec46f09c5050635484de813328c404c410b82160712091c285151d044e1a88339155504163bd86ea81e738a472140e9aa3a3d5480382ed2265035e23785a081ab1dd419086590c820cf40464025804a1252063d07502de4adc27940c582c60722058c11303cd02b63ba873281570edc32a863307e204141fa832c81533f3c0c4903c8137191c5da40858576075439281c8810718141154063815602c4014404fa3ba430c2d58f2e80931dd43e6863b0ea61cca017cc7f07190026004863b0012012404180d70caa170400893750bf603149f0802f0152002400880490b82020c32a85fb018a4f84031800701aa420486e804f000e38d47e7840b203e09a4111903c8107012404192f302f20044004804126ea0054003807f0bf6104c2268085016a02b41f881f10349021684090dd207a436414990da80930214008800900c6068c06b80490c464f84a84809b257205741be4049810a035c0d1801126ea018c00380d525e62e241bf8049015302d40d240499f9e38d413685b30062407c024903c810b0214041c01101da00249f080832571021603f8011034603ac0209375002a002403192f3010a092c05482af024608440d240a9810a4bcc03f8011034601049ba800900c602d400a8075034a05040918360810b001c5c492f30022002403180d521024374042901f009f113486c804f21b502160038fcf0b66004486e8009207a39c42ea85f110de1e1c04290d9089a52dc86d4085800e1034074401181e6021400880090252188c9ba80a90491016616783608023002431d953b0996001c86e80090c7204a4311822d002a004432a86530bf6106c209822b28664384a9e90d90756122c1ba927908c6436a008c1290012188c054953b000e437475a822d26ea018c06a90e5034601640088445089e105ca1a90e30a4a09c42b790e08023001c87290d90ba643747e78eb5006e04a486b841d198601540688807207a08ec41490ef0482120c05c846306d2436c18f801081530814aed930480b3001c7e785b321ba002431c8037002a018c06a840d0822435ca1990e1198601642b7880f21c61e6c22480c721b6024405481730532015481e4299882217a494f83c5045612442ac40f98802100c07c41bd837a165214bd41715d50a3e1829128825f04bca59428d8ed24b62143c77b0e821bba000c77b0e8200042e286ea850b2d4419d8b42850714e429b8af084e309c425d8023165d09c660582711809070e0e1940e84e314b429a84bb164908de2459467045508ce2d894bf07c500f601e8e6c84630d2c1a2834d157d089611789eb28ce1aa41f841e98c8e3ab20a2cec71fc609d484941199d66434486281410fd240ea059d03b21a23f3402a90c4812b41fc865903b21920a4c86340858c760026004865a80fb005419e872e80f314ac5984059a80e550202ac03f0baa089406840498462110a015c58d25910026304800700123f84015840f0826018c20580090c0a17ec11f800700aa407c8f892f3239e391406b8049000e018c87b911f2226035406383c51986201c41484870ade44946428f3f03fa01e202ac0d5000e0024015840b082643dc722904b0b7e088c3d6404f88c6120c9308e0e8057001c00490ff047e1674889953d0056106420a88ab2866447c27284470532441a015c007001208fc7f091130c0a17ec06a90f71986201c414848308c6441c015804f25e64a6c0428679016a19b40928f36809f) (ReplayFast.packedGroup 6 0x28744a28b5a831b2d442888b6480c7018c0c6415d83c608ac16e815c82c339441828dfa829708040b04149801e05240d5814b037106ae0d5800f0292070c9338237037207140b08572838b1144ac041b9884a06ae304814883531e0478d4149801e2e7c0a48665001d052600792670352070c003807521ca438471a90c30d76052454a41a98352003c32a857b08aa499c0f641a9801e499c0b7c1c100fd022e0b78de880f3477403c808b21d105be768823d1d01053e23c80cf262d050622e822a8237177c30340eb81d6108a089c14f203d041e0a0929e8177001c0a8400f801e05bc086853f0381003e003816f020e070405d800f02260d3473183730319044e0898150801f18142fd834d03821e0c00a8e63031a0dcc35892192442191c00788a8817705bc05d8107152a07f400489fd15c207043c180071fae15bc23e8acb0c8a19747068fdd01ba115473e40bb83560d3c05d816f03560d2c0d48b7300120d2c512821f084610940e08783002a0fb41f7811b08fa2d8432283fd24661114319920904fd046e80e89ef05c2049c0819140817706ac1a781a9035605bc1a58b7300120d2c51281b908fa2d84322821f03821e0c1a582f1002a2d9c08d80bb05660f2c0e481250d560f649c482fb1f1102ee17881f5017506e6003910c835704340d4c16f020e0d2c1ed4107820e05bc1ed418d831a2a5419b8a86831b0d3c10f416f8c120a1a076c6a301d90586118823482271e0c1d986470cb254540e94111814e53fa086c0072199041e00393ba81db1a840d340bb9372401c17b902c811f06ac7f9408b85f63f3a03fc00704f501e68ee90c280c70d2c1a6822480bb008c29b807880b7005412e802904b2044202cc3930519014e0dc81d8808305a42934005811e0012005c0070075001600480050082022c03f806300a6002c20b805900b61d3c0d4405b800a0104045805d013a016c029816f07be036408c80a51892063405d89f9009d02ee0c4855303aa044c77c84c51fb9016603180530016105c03f83610da61b7c00280410116016c029816f07be036402e8061076e0cb41c3818d02a63a647bc82cf049d014e1ef800509b60362005c0050082022c030806300ba0f7c06c805b023201fc02c86ed1116027400580ed13f2014a02cc361000a018c020808b00fe018402e86a7065a02ec02c824e81db107422982a081770014020808b00fe018c02e81190d4e0cb4a5580ba81d7227480f407f800a010402f80090115018e031800508a607c2031c205021a018c1b3846c80c7001c0e08005040a04341b38d1f01d603b403f80411f9a430c03182030a8d018e00a8d1f02c2018c0e280ff020e154a102c10d06ce08141ef800524ea0362102c26d038204341b38d1f000a010404581a9040909be79a8211a1ba0bfc7eb41e783ce3be2086c007021a09bc03f846d002a00140e08fcd01d603b41db80410422080c2a6426f821a00141db8041011609cc0d481c104090436003836b076e0014139807f01da03ac08681cb04060054031410d802a00141b5827301d603b403f83b7014a498c138801f021a041c13783a70a12157a139c005076e010400a83df0232022c06c825900b606a493192c303ca0f543a49567295622a47f783a70a123aba138c005008215c2085c22f09c610442734107820e042a137d219082234ea136c0050082022c02f805b02dd093e32d8741034e190c2f5416fa41e56f2063c0c709e6131c0b742378efa121211aca8706622a2a118c34b0fb508961998aae843f0d2c19a8b44841f0bfc105c2ed216908061a5834506662a9a0f6c1c1048107ae19e855883d3046cacb41e786063f8a0eecafd093a00ea058c0b11fbd07061188273068e0d3c5ab414b8efa052a091d3dd0251039e314862501cd02c61478f3c807b0edc35384d0807702c41d64037807e00da01cc039007900de01b803b1ce5044e0918113174e0cfc3a1417d9e1e40fc2599044810b1dcc04240c181823be20afc1ed017a1304893415182fa2bec86886b521a905367618fdf051643920a5c44f0af50466009929481f7407c2f4801681df3cf40ee8fde800b00140478741034607c4319863900120f7c09493dd0c8e05fc907800b269a0704045814b008a0da45d58007023100160478741034607c400483df254e50fc0f4812903924acc9ee94c1054a1dec077925307fa49dc8f880050822069c1d382cf0abd03be0f880ef0892002402f808b008a023c0d1943f0e8207a40e4877b07be04a49ee94c1269a4acc9538621029a50ac20e80fb041e0da45d58007040903ee310815f034d03be004805f0116011404781a3287e1d040f481c90ef61d941ef81f102524f7415294c1269a4acc0ff86330c7211643e4852901f6107427480ef04320da45d585cd000e05420ecc1b1032d05467e690cb1d66431486490c7198602442318805100e0c1c3c388290c2e18641f9847f02a214445d240ef8ef6083c0d382cf01dd019ea2f8066836b1dec2b041a9803213da0b3c1d902cd065633c81948193032428b41a7802a0fc2017c1ff005d064e0e888bc82cf13b4957411182ce04420bcc39d0fd9058e3b093ca81f7104407d415f892214220a6c0150bd24a7c0b1849107e10506904901e82573be478e82751cdd03ee2f4929f03d647c2078d11d1fb643c402a9046811f))) (q (q (ReplayFast.packedGroup 6 0x53f411b4059805a1834129802d0c1a10842f481a7084a01a414281ad03461d0431d869103fa1084212823123b619ea026c1b50acd00b602c860900b200b436f8005084900b631d800500b210942838071009a02ac31681b902ae001c0168fcf21d2538c08191de81570134a648059084a1b942828421172a03ec5c3865e809b016421285070a0a01c421084e90dca0134003832f01563a640d583ff00b502ae274852903ba0632026c361009a2e52038c059084a1b949628059084a1b9428384e90156030c9a68645000e3a6450e8b6516b611f403840c386b60cbc961845502aa00b41d1812e8157108402c835b0505016600a80590b8a02ac3238653053a19bc0028421203e0d9c3ac864d065a04ec2f040ab80b20054055869080b318ec02c40ab8eea197c2fd819906cd016e2f0865e80b3001402c404d863e407c034810701f6044c02d844d0099016600a80590b8217ec32a865306ce030c08d813f0155030e1b3836b00b2194c2fd85c126ca06c4055836b00b24d940d792630caa194c06380c30226524a08dc5c103fe55940638c7f04560574207848a818f07fc63f862309a20c8c08d405986d64d9c092836b06ce1094274842102d221fc284840109ae031c31680150c72069c14c864d059e2e540f880588533493c155934c82d30dac2128421002a11540268639089205a49318508852f0e8c1d28af082d31404200840309ae05a202cc13d16922d945b48df90dee0162149c12500990a465548ab682af055c511424f87f6398a04fc24f013e2dd20abca2713d2055c50e407b867a0aec03d421b805e086a147ce3f0062446a146c531141905962f0934c81b7036c06fc0df02c906b69a6864703590a1695985010bc109d60938d0504e9042ea648d05021505a60b4855884f30aec082422d8842407c007412b800e04aa0ccc3b703310826142859a82cf0d540b341fb845a09e20fcc1fb0bb103960fc80e48157005405541d98b2208220ccc775033101f63b9807c80bb524402e81d8851728745008a2315f227a202bc0570b224a1a13ec601082209f2142c35515390a0e8f88b9484ff5304094427d848e17aa13dc39707160e945df40df81c2037c6f7427581fe139a139c411081e095a138c1bb039107d60fa904c84b70bac7e5420d8b321aacb0540a38546481a047c08f044e028c12d8efe81470bdc17a8f0c811f023c10680a283a71d240e9426d883a1094030917282db05b41bf4235882a105c12b422785f20bcc17d8f5a82bf057c36495e71e0d06f676f80dd1cb1035e2cc81bd01ad057e7aa8569200d02f60af80bd2242131c88d40cfa412407c06741f59e1e0c147ca41659c82037476041439f0e471425a91bc80af52540b28234801b089c0064031828607d2006ce3d1fae43ec88790b922063af4885803100ae0032113d115221e12b4885420b9e5e082c7e741cf808653e468281030cf506d61da82d482d305a40da40cb8052032c0e74223990e089c1f4408981120012080c101033904d609a837f0e0a0b6203fcfe3209a088c723402d805a01fa12ec1b109cd073634881cc84b3009c1be4255a1ba44541808fd6825f2b9c5758af114ee04bc576415582aa27a2127c28303e107d60fa8a5e812b025460e8531182d09165bb8b730a762bba0faca730a6229aa0d6c3590359036e8878eeb01b6399a0cdc3592a2104060938101033501b603681f51f960bac7f1423784a60d74a31420f85d2083c7e540cf88ea11cc0678216846b4a1ca4a85990ac508c626b929e844b0ebc284421f9cd23f5c888823d1c7908167ee9123047a3902065c0cb0711080e0e984e28403037408a41fd87f614220fac2e70602392c11e914883e30a5c5b240c58e9203120f1c1650a4107665998531165d03163a88759018907360ec81e305d607320f1d14505ce40b20ecd17922660bbc80341d38ea21d643ae80c4838b37941228e92837718a41bb8291093106d6187852682d70ecc1dc95bd1a3d02ce0038078813f14f457640958a6e14ac60d402d805a037c0708dea80ff3ad486e80dd1c6900ce04f84ea8027004caac400f801e00cc03f8507084900ce03f82550166025403f8032826f282c52e853514c502560078781012a11542bd800926a252a403f8501084202762f092b2812b01fc32d40498aa2012203fc60d001e01fc04a813724ce194c00a86330626027209bc0b3012b17ec007807f0ca61e040d38095029101fe304807e813b182c0a583b70f72027409b816a80ff183403f80b3816607020bdc29d0cb902ce933800f800e003c0bd80b30f721dec35386eb0cde0054000c0010cb502ce0bd82550a7e052c059417b8c12003a0b5c77b002a06d42444155944e288c0aa8a0081e7001c0b540639c1a38bc13a8de6801f03cc007806304aa0702031c0f30f0609540078741147a018a0b5cf3f1e3a09f473740f38c1a0524007806320921422007c00f01e6001c8628e33207643447e680310fc100ce0798033000e05ea007c07f0ca6195430685fb001e069c04ac40f001214fc04a816b226256f44a7416b8e7e0eac0dd816b241e4f7204ac53f001211340e291312b7a02520e2c73f27c215d41d5417ba18a40ec3f490d081a3029c0bd8b0114fa0d0c58a40339da237a476680331d36175476880d11d9906e61d2839716b106ae5b48b5116ca) (ReplayFast.packedGroup 6 0x1b7c036405380a6089c0b040539c2254946fa40018002014a035d221080e17940ae4053865e02ca01ec47d03750006000805d0d21000601e832f029e00543bd816f01360414000859f0b2201ac337866b0296014c18c414ba9fa1dec19781fe80030054197814f00010416197814f007a53f412b80430ef600540d180012992056c0ff403d829e196c197817b0ef649d40a7814b0d4e00f408285c50d4e041400a81a3000205fc337820c82f70cbc93a81c082df053c32d4167a56614220a7c609065e49d430681c0827700c409f814e825f0b240ea411396b62d3c5b08a8d02ce2d7207ad2d50b861dd4089817a81ab081c13340cb802a032a060c78109b9022618b869280f7005414e405d83ea4b5c002807b02920dac06086dd00ba005406a407b800e4b5c06081f52ae601740b7805d0ee601ec2ab812e80f707d496b80c12ae601743b992410aaa01e45dd85571fba0bcc867405d81821c94393872b03ea005496b805d033a478c03d836106d6061401e80f5067a51dc0e98217295a509a03dc0c10e5601740ce81f5000a17143928727002a052409d94c90c3a022403d8122811301740fa92d703d901760fa800501820054044811308a601720ffc25104ae017c10d41f58c7607d20fec66f015507ee67e80aa83eb4f5c2a741d98c1a094a055c20b041e02ac77c41d3a4fa53249ee40c18c760302044c08902ad030e323820d176a003a04dc01503ea07dc0e9809b0d1218c439280c283a71b6c018409b83ee0a1c0fb8015000207d42e2877b0d96076422981f70cd6074c337817f2bf607ec04d8005001d07ee3bd81d3000e19bc335825704a2017ca8783cf06f609ec13040858ef61b340ec86dd0dbe171400a8689053a02120fbc00902ad07d62298609001244ac016836c83e7170c0e9822a829f103c20a814f0836003a0f8c44f0059022604493ea82e72fa4604414394162c6423e8b24809315443bb8173009104b60a1812d1c020512068c0d1146905ce20a857a828704b40a18145095a3dfa061c0c302e5079e06184a88277030c09d41138186044a062c0c3018907760618270831b030c0c640e78186039a042c0c3010902e606180b881c7030c07141d9818613420eac0c30941074e06184688397030c1fa413181860c2205bc0c305c902be06181ca80bb005405780b70c7218cc007842100d217a48f881310455008e02e940b0046533c603416d818605b20e7c7831501072610e80051729053e32293e9029d04f6044840d005900ce0618032823b04f408e8a76837708241488aca8187030c0fd409b83ee0a74323820d013505ce2e281ab053a038a096c173025a131c25791be837344ac3738030823f49e41c7843f023d06d609b8a130a6629ba03cd0c300f23f3c2a082f9295a3cba0ccc59f033106b600482b8835700c412f418d8e8e0632006c60d001900e61f08038814708642cc81f70b1a028c109419f831e030c27a41998b4a07620cbc01504b106363a981ba829b001c0a64033806609920c3c04b23f905f622a8010801b10540064173825a050a09fc13f006105b625082e5029105160038f40813b08a404e86b5028905ae117803e82d318e413481a682bb4a7c193415788a600b2061c00719fe030a0a9c78125a50286a8480a1032d03963bd86e90d461a84a18863901c903f6227865a81b7127c96040d79ca20bbc72440318c1a00360038009021600b420584190bf618240a986550ca6170400a863b0c66113c2228453034e07ccaa880d708de0fd4062800d01b600c41d38dec81b7446c06d80fc82ab18241b540c5818a137a0a9c6090c1a0edc1d9800906c60ecc1db8bab02d505060a9855d03cd04fe0048415005904ee0e480e3270e067a09cc1710432003a099d1cf030d04be380873282371e0c78d41138eea170c39286310ca604cc0a0410b800a0522076c6eb01da195a01cc037007103ee00f93dc813f027c0f840f1848e0012033c2a500cd03be0d78524818f39f46f3823d1d8503062ab8734816b02d409240b18c520992038c501080d01be0038f2e80b311c49104055802a05b201fc1d309cd00ee21a803b233616d48cc403b8b5a16bc8ce402d807600b402c8087048e093410e80150e82001c085803f00de171403880b10ef60194336866f222e03040be805503a902c62e291fb289a1a4c2af81d50cda474a038c02d043a01641268247000e00ec00a8741010e042c01f806f0b8a01c4359877b00ca19bc077807710ea203442981d480e318ec348406f817e2e740b980fb10ea2034111403f849a02fc2668247043a10442828501016200fc2e2869123f61a4c3ba82250cda01c201fc06f007e07d407d886f10ea1e1c406922907d244042648f32817f02fc7e885b321e901be0378fde816343ac81f9229103221d464590f4813b423c7ef406f9fa63e546f18c8a80b74f2c09c403b80de00b402c824d0102016c20e86df000e1d040d1835d0d66091c00a80c7039e00ec0b981f5016248b42ea8afd046501be02c806f082200b40408247049a02741d3800701e101be31d8691005a0164126841d0a124acc321806f03461d043c082472522069c0e79263049205cc0fa80b100aa3f3a02dc77b00b503ee0fa95490161031e31c81a7053a09f2061c24b1a4102ae1738f2a80e30f3412e850880b300b402c860d0842)) (q (ReplayFast.packedGroup 6 0x502024c05703c5010e092811500de0e5c1d18a08807f191406540398d52066201ac039006900f60048074805f066c12b4029946a00f404c4027824a010c682802f0822106ca6494f9005203fc013819e805300140218417005e094402f84110092005401480ff1a0a009e00a86330c72068c03a803f004e059a024c015005202bc0fc81250322116408f8128805f105c0164027802a038c13c4021800e009c0108b72804f001c0138b57014a15b4017824516ee2bbc032804916e100be0048a25014a2bbc0538007268a2d849bd879d0f6600bc5b883a3022102960138b57000e01745bb856d16ce14dc05280ac804f00245128783000e009c02540ad815a00869a88020815b2d9c5b993ed15290296052839b16ed0296052805d07322bba052c77516e6002451292f1004f11f40138b6080cb05643b88009144a077c1d080652546064c2608b6680932dcc0048a25005e2ddc1d092f1254611f45b086450866093c239402f8c76152c37f80ac80432bbc5b38009126a1e0401085290a7a14cc9aa857b10fe2ddc5b881af0c7601241d880cd0c6a55cc336850100fe4a0c0d48119045900865b38aef152a045c052815916e2008401740a596ce2bbc54a80a516e2151443f8b57018e2ddc010c63b004102965b38aef152a045c0048a2503a2033c5bb863b261201242a88b570242115c052842703021ec4428885d0e7205e2067cb6715de2a5408b870f005d031e9af83a126fa05da05cc507019102de75d8de71d863ae476380c70b5e322c9029412816b140406440278c8a4c8401392128023113c00840838c4a18a405b407f8bf6020a03cc77b01d900de124800a806b00dc74280351e0101d6323864501a501963b581c710c9016e13d8078804b001c025400b804a002c0038fcf218608842a040258016009404785c923f6002c03a40258016105c00a807f0832002c20b888b062d002e02d81250832002c20b80150cb6171c012877b00ca001c0fe405b80ba106402d865b08a600440ce405b883203f2005c40d082e106402280b50016529402d83a72656057a005c0450832105c20680b5002a002ca2194c9024a13841d3805d0399002e20c8417081a02d400a800b0b924e1caea80c5074e03a205ac0c90cb501d60378a5905f20b8c7f3404b84de01d402580b501e23f5a03ad0ed01723f5c075808d190e201c3c480cf2222443403a91150d6a01da03acfd700ea42e4078c2e721b901d603a80b91fae43b407580cf2222321c40387890b6652f4aa49042819f0874002821e81733f5c046910d019e43b435f84b7094a443c88580b9011a033c35f910d21da129488584b7197e443a067c08d221a033c88a84b9094e443c885844f190a169a067c0f12216033c14a40f1811a4434251910f089e11442d340eb84aa01d47eb90dd05ce42e408183bf00ba475412140cf80ba061a05cc2892206444c30994410a16330c4028811085e02446428ebc811b0954108808d1e6902d6a5290b8811b01d4092805d190501d68658fd705e64372012c031011a06e2008c011005a012c2e380b5004a003405c8075294a1d0400a80f102d2068c68294c90cf61a44342812280eb012c110807481734e64026407588461d040d1801504ea01d4284829d0dbe341433d407581721422012c011005a102c204804b0b8e18cc3a0807528ee0594012812680eb18cc008802d0812102c09e80b50096171c222807504a6033c94f87130366040409240cf802a094c2f4822b0e8253240cc40758c66004401684090192102c09e80b50096171c2228015000e01d42f4901f019e03ac083822b0d0a19b407c828f07b6081410f84d5029a12e435a817280eb0044003802d0816068c3198409019204f405a85c7088a2e5403a930f051e06fc0b18363031606e205ac157002302d400841058062194c09740fb8492430a06bc0d71c2103be077935481932e7c07d80c9020a15ec3bb804c820b03240f880fb8062160c95995510362190c320875302a64b9c3c080150c72069c22784251a660014101819503fd03260be840480eb0134016844f027e001c06481c900ea438a064c1c9013d015609b81b50a7a0a32026c02d089e3efc43f80c9000e11142e38015001a5544319878126aa4acc20b84090a0201940d786430ac6013413180fb09361f0434882aa809b01540d290dd21ca436484090db009a38d2064c02d0c8e003495940b19e4a3c2413b8f8a81530504a7980aa81471834085407f8c6606aa036c0071e590136a09846303ae2052017c691249204940a240278276197a00dc0070efe08741e692c30366006c01381c9005e229c218821927f6028a017c1fb0281009e00d83c90efe4b0c00386dd043a009c0369436804f087400280a900fe05049e6830104b5006e3bf83cd035e0054017801b004e0dfa00dc21d000e0f24017801b0dba1dfc96180b101920132058c007005e0f2436e877f258602c418580c988620502058c02f043a006c0e7406d914e0502026c0050efe05b440b80b080370f24368877f079a06bca1b8019003604d45c381dd032d00be3bf83cd035e08740e4802f042a084c2cb80190036099409a402f879208740e491f10efe0f340d78005000e03240178219003604d45c3804d00d900be1e4821d039247c43bf83cd0366001400385e3005e481c0c6806d8846) (q (ReplayFast.packedGroup 6 0x18cc31c8009002a000c049825104e6021c03085e9019206ac00d822b0032001c02580210002014406c8013241a025c01f92e31a6600a402e81b6803318cc31c8015001a000c12885e9045609cc0d5821d0016001c01a8019003a00860c4866f009d007605f8009000200741f390f51d6e43c435d814724dd0076403878905f23f6c7ef86bb00ed006679c806d1cde3cc479e90bf0d760782006c00b0012000c210841d000a009c10e800d089a00d4003801d00323cc479980731e79007686390d100e6431200cc01905f23f4a00cc03b00e60be47ef400d8012002c210841d004e001431d8639001a02e406080a8801b002c210841d000a021c00182510102002401381a30c6618ec31c8015001a026c3bd800700be036c22c8cbf294201040c4800103d500360058421083a0024013863b0006001c348804e801718ec31c8003001a002c02f94a10031002e227863b088a18e400a800b005651542d080212aa20074012400b801600cc012400b88a6113c31d84450c66005400180c90042008c981800b006e14fc0d2930f23c601243818a6c806f000c0474033889e111420b801d0047011c010c0030a7e008402184170102008c222840d128e0034012844f0c760024001803700662b6c022810d00020492010c63b0012001c0258691088a000c010810a808f113c31d8445001a18e400480030346147ca2a8043000e0524010808c8087000c049400f8c6618e400a8003001e17a411580690c76142426c80430272001c10c94f3059e013ca64827e8087000c139402d881e000c00785e900d2113422a802d0a12136412b86330c720054001800f0bd208ac034863b0272001c10c94f305a2538c027402d80e24d540d98712803b4e6431d80090b8e105c00192670172113c9aa81b1003a00b401080b90012000c2c794f3000e05c40688e32805b105c22980071bcd007620480090172113c02180b50006499c4a3841708a60034016805501ba0384023801d046a044a023c4530812000c933824905f9010e00681a301dd00b60048453082e000c9338249037a010a010c409128e105c229800d0006024c0e18007004200b405b80dd143628748ec8a26806700dc02c8029000e0544019404580ae006201bc0bb02e5008e001800d00ca1d0497c8045089e068c20680c9002a171c222863b08a603dca2a8037021a000401181752235006600680031dca14fc31d869119b644ac3238019000e016a01dc2f91fa100de1d3858f02120312019c095219d00be8f5836501f500b620b802d0006014a016c02d089e11140018415081200bc7088e211c2a386470b8e251c3e1adc2d785d30122118c2f9886f0f0e20441f9842b099a142c28694951c3500be001802f0442035a017c02d05f60a04723402d88a6000c6f98de505f637a200ec07d011500662cf866b0cde550a008c60d002a17ec00886530caa18cc0f940118bf6105420d80150db600442cf866f007a030c15a81f28023170c03d80888007000c023802c800700ec3068009005a114c31d844500060d7c3c1938d28da004426e804b00361a4420b8409016e07640178019170e04ac1008062800700b431d803b000600dc0ec40038066000c016863b00220072019c03b048e00b431d800908a618343208647009a00cca878019170e04a2019ca61025207bc019405d9fca076a01dc03b0192141c016844f10fe0daa01dc13f005a00ec023c453089e18ec008819c807700b422784530c7618cc01d8445008e008c98182630251011e023802d089e114c01d8129000e06b41024047805a18ec227809f052e001c871403b8cd200b400886470372007600385c70151006e023801d06be0d6c31d801b005a004401d401d8f0618cc31d8031008e00243ec80070096197c322802d08a6113c008805d0d2202f400e814280bb1e0c0f291ed0d22028405e809d02e5015e525812c808f0f1c02381e50249011ea8a8015011e18cc0d58690807700ec9b3807880774d9c00286c7002a011c01d809f0c12109407e80091ef60a2c70180dd1cea026c058403b8d8e4d9c0028015008e1b7c373809f0d66015c2ac850b00ea020c02e8f271ee6515c408880500de00b401d88711ecd020e7028df71bfe01dc439945680eb112432d405d8d6601dc43a880d2a7201740378f2280bb0174037c451089e03ca02ec02d1ed209dc78040579e4a3c241358f3a808f498c0238057000e182434280750cb64f742188005001207c4025809f01be0a2a02bc35b00ae041436e80830bf221e406a40578306039434586cd01ce021403d811b083e098a023c6d30dce015c098805d0c76011a02ec1a104c5015e0928079052e01ba01ec057006200f202bc0a5000e002402e8099053e015a04cc40f082a181409f805d08361b9c052860d002a117c22d80990a121564087843b08720a4c0b5405d800e18ec02e8132814b4d9c3068154807b183411f82a1007a538434293f906d500f611f864105420fac0038009007a4ea402b403d800e08fc32083eb007a015a02ec05d002a1b7409281fd01e90266931836a805b0024016407d838a08ec11c8df080f307a408e404782621c0420f864300f900f601e860d03ee196a01ec18f008e079c093803d01320c5c0c780788133026c03cd36506d501d604d865a80cb024c0a4405f86da01e202bc0ab077e) (ReplayFast.packedGroup 3 0x1803d0001000e00080a3002202ca000c65b0006000432a8633002a01fc32981cb0062004477240018c6618e400a8003001a004c002809304a209cc04380610bd208ac000815b003e00fca52806a800318cc31c8009002a17a411594630c8e00042f480672a5a00e400b40018036000c3198015035618ec00380010481001e003802e800b004c005800904da18cc31c800d0006002c00281a3045a05fc0a98019001d004e00681a3001618cc31c8003002600740108005045a054c0bf800e8043000c009810a803b004c00680030216006604d800b000a00b2009c00d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32206 : (runProg 6 (evenMask 217) (s32206,get4 s32206 0) p32206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R (R Z7240 u82 82) u94 94),(R u1 Z3 1)⟩,⟨Z922,Z4751,Z922,Z922⟩,⟨(R u100 Z1799 100),(R Z5839 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2683 100),Z6742,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3858,(R (R Z7400 u88 88) u94 94),(R u100 Z177 100)⟩,⟨(R u22 Z1088 22),(R (R Z4914 u76 76) u106 106),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6108,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u26 Z2978 26),(R Z6905 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4142,(R Z7538 u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1306 26),Z5116,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u100 Z2273 100),(R Z6252 u94 94),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3154 127),(R Z7043 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4494,(R Z7732 u94 94),Z693⟩,⟨Z1499,Z5456,Z1499,Z1499⟩,⟨(R Z2504 u104 104),Z6552,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7159,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R (R Z7276 u82 82) u104 104),(R u65 Z29 65)⟩,⟨Z972,Z4779,Z972,Z972⟩,⟨(R (R u100 Z1867 100) u104 104),Z5943,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2732 113),(R Z6761 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R (R Z7437 u94 94) u104 104),(R u65 Z237 65)⟩,⟨Z1153,(R Z4962 u76 76),Z1153,Z1153⟩,⟨Z2135,Z6140,Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6929,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4196,(R Z7560 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1375,Z5170,Z1375,Z1375⟩,⟨Z2343,(R (R Z6358 u88 88) u94 94),Z2343,Z2343⟩,⟨Z3202,(R Z7071 u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z726 15),Z4550,(R Z7781 u104 104),(R u15 Z726 15)⟩,⟨Z1516,Z5505,Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6607,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R (R Z7181 u82 82) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R Z7312 u88 88),(R u65 Z62 65)⟩,⟨Z988,Z4845,Z988,Z988⟩,⟨Z1923,Z6015,Z1923,Z1923⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6802 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R Z7500 u88 88),(R u15 Z320 15)⟩,⟨(R u22 Z1196 22),(R Z5011 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2152,(R Z6184 u82 82),Z2152,Z2152⟩,⟨Z3094,(R Z6955 u88 88),Z3094,Z3094⟩⟩,⟨⟨(R Z562 u76 76),Z4322,(R Z7613 u104 104),(R Z562 u76 76)⟩,⟨Z1403,Z5236,Z1403,Z1403⟩,⟨(R Z2370 u38 38),Z6430,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3239 63),(R Z7094 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4666 u106 106),Z7839,(R u79 Z751 79)⟩,⟨Z1629,Z5683,Z1629,Z1629⟩,⟨(R u113 Z2568 113),Z6659,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3465,(R Z7197 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R Z7350 u94 94),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R Z4887 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z6064,Z1977,Z1977⟩,⟨(R u120 (R (R Z2911 u88 88) u104 104) 120),Z6842,(R u120 (R (R Z2911 u88 88) u104 104) 120),(R u120 (R (R Z2911 u88 88) u104 104) 120)⟩⟩,⟨⟨Z372,(R (R Z4094 u76 76) u106 106),(R (R Z7517 u88 88) u94 94),Z372⟩,⟨(R u26 Z1290 26),(R Z5052 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2237,(R Z6214 u82 82),Z2237,Z2237⟩,⟨Z3114,(R Z6989 u94 94),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z646 79),Z4428,(R (R Z7698 u94 94) u104 104),(R u79 Z646 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5290,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6508 u94 94) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z7131,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4720,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1712,Z5749,Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6711,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,(R (R Z7213 u82 82) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R (R Z7244 u82 82) u94 94),(R u1 Z8 1)⟩,⟨Z950,Z4757,Z950,Z950⟩,⟨(R u100 Z1846 100),(R Z5848 u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u120 (R u100 Z2690 100) 120),(R Z6748 u82 82),(R u120 (R u100 Z2690 100) 120),(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨(R u100 Z186 100),Z3863,(R (R Z7404 u88 88) u104 104),(R u100 Z186 100)⟩,⟨(R u22 Z1092 22),(R Z4925 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z2992,(R Z6909 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4158,(R Z7545 u88 88),(R u65 Z447 65)⟩,⟨(R u26 Z1311 26),Z5134,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6306 u94 94),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),(R Z7049 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4508,Z7747,Z697⟩,⟨Z1504,Z5462,Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z6567,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,Z7166,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R Z7284 u82 82),(R u65 Z34 65)⟩,⟨Z976,Z4802,Z976,Z976⟩,⟨(R Z1892 u38 38),(R Z5963 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),Z6767,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3886,(R Z7442 u94 94),(R Z269 u38 38)⟩,⟨Z1174,(R Z4983 u76 76),Z1174,Z1174⟩,⟨Z2140,Z6150,Z2140,Z2140⟩,⟨(R u127 Z3056 127),Z6936,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4224,(R Z7565 u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1390,(R Z5177 u106 106),Z1390,Z1390⟩,⟨Z2348,(R Z6387 u88 88),Z2348,Z2348⟩,⟨Z3215,Z7081,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z734 15),Z4628,Z7804,(R u15 Z734 15)⟩,⟨(R u22 Z1520 22),Z5604,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2540 113),Z6615,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R Z7185 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,(R Z7317 u88 88),(R u65 Z68 65)⟩,⟨Z1005,Z4853,Z1005,Z1005⟩,⟨(R u102 Z1958 102),Z6030,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2846 127),Z6806,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4042,(R Z7504 u88 88),(R u79 Z340 79)⟩,⟨(R u26 Z1236 26),(R Z5032 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2156,(R (R Z6190 u82 82) u94 94),Z2156,Z2156⟩,⟨Z3099,(R Z6960 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z585,(R Z4343 u106 106),Z7631,Z585⟩,⟨(R u26 Z1407 26),(R Z5251 u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2378,Z6455,Z2378,Z2378⟩,⟨(R u127 Z3249 127),Z7102,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4678,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5727,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2575 113),Z6669,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,(R Z7201 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7359,(R u65 Z130 65)⟩,⟨Z1075,Z4892,Z1075,Z1075⟩,⟨Z1989,Z6080,Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R Z6866 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z379,(R Z4104 u76 76),(R (R Z7521 u88 88) u94 94),Z379⟩,⟨(R u26 Z1294 26),Z5062,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2242,(R Z6219 u82 82),Z2242,Z2242⟩,⟨Z3118,(R Z7017 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z657 79),Z4452,(R Z7704 u94 94),(R u79 Z657 79)⟩,⟨(R Z1445 u76 76),(R Z5297 u106 106),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6519 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z7135,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4734 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1736 u36 36),(R Z5821 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2636 113),Z6719,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,(R Z7218 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7254 u82 82),(R u65 Z20 65)⟩,⟨Z962,Z4766,Z962,Z962⟩,⟨(R u100 Z1853 100),Z5856,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2700,(R Z6752 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R Z7409 u88 88),(R u1 Z201 1)⟩,⟨(R u22 Z1096 22),(R Z4931 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2121,(R Z6126 u94 94),Z2121,Z2121⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6913 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z455,Z4170,(R (R Z7549 u88 88) u104 104),Z455⟩,⟨Z1355,Z5143,Z1355,Z1355⟩,⟨Z2304,Z6319,Z2304,Z2304⟩,⟨Z3194,Z7055,Z3194,Z3194⟩⟩,⟨⟨Z710,Z4524,Z7755,Z710⟩,⟨(R u22 Z1508 22),Z5486,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2527 113),Z6580,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,Z7172,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R Z7288 u82 82),(R u1 Z38 1)⟩,⟨Z980,Z4811,Z980,Z980⟩,⟨Z1897,(R Z5988 u94 94),Z1897,Z1897⟩,⟨(R u120 Z2781 120),(R Z6782 u94 94),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z284,Z3980,Z7485,Z284⟩,⟨(R Z1180 u88 88),(R Z4991 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2144,Z6159,Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z6945,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4238,Z7577,(R u15 Z519 15)⟩,⟨(R u26 Z1395 26),Z5186,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2354,(R Z6395 u88 88),Z2354,Z2354⟩,⟨(R Z3226 u94 94),(R Z7085 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4644,(R Z7818 u104 104),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5639,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6625,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z7189 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R Z7332 u94 94),(R u1 Z89 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4858,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1968 102),(R Z6036 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2852 127),Z6828,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4052 u76 76),(R Z7509 u88 88),(R u79 Z346 79)⟩,⟨Z1277,(R (R Z5038 u76 76) u106 106),Z1277,Z1277⟩,⟨Z2210,(R Z6195 u82 82),Z2210,Z2210⟩,⟨Z3106,Z6979,Z3106,Z3106⟩⟩,⟨⟨Z590,Z4352,(R Z7668 u104 104),Z590⟩,⟨Z1411,(R Z5261 u106 106),Z1411,Z1411⟩,⟨(R u102 Z2388 102),Z6483,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3253 127),(R Z7120 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4694,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5734 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),Z6683,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3536,(R (R Z7205 u82 82) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3794,(R Z7380 u104 104),Z158⟩,⟨(R u22 Z1080 22),Z4899,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2022,Z6091,Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R Z6890 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4118 u76 76),(R Z7526 u88 88),(R Z401 u104 104)⟩,⟨(R u26 Z1298 26),Z5072,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2248,(R Z6226 u82 82),Z2248,Z2248⟩,⟨Z3123,Z7027,Z3123,Z3123⟩⟩,⟨⟨Z669,Z4468,(R (R Z7716 u94 94) u104 104),Z669⟩,⟨Z1469,Z5305,Z1469,Z1469⟩,⟨Z2475,(R Z6532 u94 94),Z2475,Z2475⟩,⟨(R u63 Z3274 63),Z7146,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4740 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,Z5826,Z1765,Z1765⟩,⟨(R (R Z2670 u36 36) u56 56),Z6728,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3594,(R Z7226 u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7269 u82 82),(R u65 Z24 65)⟩,⟨Z967,Z4773,Z967,Z967⟩,⟨(R u100 Z1860 100),Z5865,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2717 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3877,Z7429,(R u65 Z225 65)⟩,⟨Z1130,(R Z4954 u76 76),Z1130,Z1130⟩,⟨(R Z2130 u106 106),Z6132,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z6917,Z3018,Z3018⟩⟩,⟨⟨(R u26 Z473 26),Z4184,(R Z7556 u88 88),(R u26 Z473 26)⟩,⟨Z1364,(R Z5165 u106 106),Z1364,Z1364⟩,⟨Z2319,Z6343,Z2319,Z2319⟩,⟨Z3198,Z7063,Z3198,Z3198⟩⟩,⟨⟨(R Z720 u94 94),Z4536,Z7766,(R Z720 u94 94)⟩,⟨(R u26 Z1512 26),(R Z5493 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2531 113),Z6591,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R Z7176 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R Z7296 u94 94),(R u1 Z42 1)⟩,⟨Z984,Z4834,Z984,Z984⟩,⟨(R u102 Z1905 102),Z6007,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u120 (R u102 Z2791 102) 120),(R Z6797 u88 88),(R u120 (R u102 Z2791 102) 120),(R u120 (R u102 Z2791 102) 120)⟩⟩,⟨⟨(R Z294 u86 86),Z4002,(R (R Z7494 u88 88) u104 104),(R Z294 u86 86)⟩,⟨(R u22 Z1185 22),(R (R Z5005 u76 76) u106 106),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2148,(R Z6172 u82 82),Z2148,Z2148⟩,⟨Z3087,(R Z6950 u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z551 79),Z4250,(R Z7587 u94 94),(R u79 Z551 79)⟩,⟨Z1399,(R Z5215 u106 106),Z1399,Z1399⟩,⟨Z2361,Z6404,Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R Z7090 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4654 u106 106),(R Z7826 u104 104),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5656 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6636 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,(R Z7193 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,(R Z7345 u94 94),(R u1 Z104 1)⟩,⟨Z1023,Z4881,Z1023,Z1023⟩,⟨(R (R u102 Z1972 102) u104 104),Z6056,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z6835 u94 94),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z359,(R Z4072 u76 76),(R (R Z7513 u88 88) u94 94),Z359⟩,⟨(R Z1285 u90 90),(R Z5043 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2224,(R Z6203 u82 82),Z2224,Z2224⟩,⟨Z3110,(R Z6984 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z622 15),Z4366,(R Z7694 u94 94),(R u15 Z622 15)⟩,⟨Z1425,Z5267,Z1425,Z1425⟩,⟨(R Z2397 u106 106),(R Z6496 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),(R Z7126 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4708,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5739,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6691,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3553,(R (R Z7209 u82 82) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3811,Z7392,(R Z166 u36 36)⟩,⟨(R u22 Z1084 22),(R Z4906 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2028 u104 104),(R Z6102 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6901 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4130,(R Z7530 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1302 26),Z5097,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2255,(R Z6231 u82 82),Z2255,Z2255⟩,⟨(R u63 Z3140 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z4484,(R Z7726 u94 94),Z689⟩,⟨(R Z1494 u94 94),(R Z5436 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2479,Z6540,Z2479,Z2479⟩,⟨(R u127 Z3294 127),(R Z7153 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4746 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1789 u36 36),Z5831,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u120 Z2678 120),Z6735,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3614,(R Z7236 u82 82),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u1 Z4 1)⟩,⟨Z938,Z4753,Z938,Z938⟩,⟨(R u100 Z1800 100),(R Z5841 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u120 Z2684 120),Z6744,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z179,Z3859,(R Z7401 u88 88),Z179⟩,⟨(R u22 Z1089 22),(R Z4919 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6110,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u26 Z2981 26),(R (R Z6906 u82 82) u94 94),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4144,(R (R Z7539 u88 88) u104 104),(R u65 Z440 65)⟩,⟨(R u26 Z1307 26),Z5125,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2274,Z6283,Z2274,Z2274⟩,⟨(R u127 Z3162 127),(R Z7044 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4496,Z7737,Z694⟩,⟨(R u26 Z1501 26),(R Z5457 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2505 u104 104),Z6555,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7160,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R Z7278 u82 82),(R u65 Z30 65)⟩,⟨Z973,Z4780,Z973,Z973⟩,⟨(R (R u100 Z1869 100) u104 104),Z5955,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2733 113),(R Z6762 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R Z7439 u94 94),(R u65 Z239 65)⟩,⟨Z1154,(R Z4964 u76 76),Z1154,Z1154⟩,⟨Z2137,(R Z6144 u104 104),Z2137,Z2137⟩,⟨(R u127 Z3049 127),(R Z6932 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4204,(R Z7561 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨Z1376,(R Z5173 u106 106),Z1376,Z1376⟩,⟨Z2344,(R (R Z6360 u88 88) u94 94),Z2344,Z2344⟩,⟨Z3203,Z7072,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z727 15),Z4552,Z7786,(R u15 Z727 15)⟩,⟨(R u26 (R u22 Z1517 22) 26),Z5508,(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u113 Z2537 113),Z6608,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z7182 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R (R Z7313 u88 88) u104 104),(R u65 Z63 65)⟩,⟨Z989,Z4847,Z989,Z989⟩,⟨(R u102 Z1955 102),Z6019,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6803 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4032,(R (R Z7501 u88 88) u94 94),(R u79 Z331 79)⟩,⟨Z1199,(R (R Z5029 u76 76) u106 106),Z1199,Z1199⟩,⟨Z2153,(R Z6186 u82 82),Z2153,Z2153⟩,⟨Z3095,(R Z6956 u88 88),Z3095,Z3095⟩⟩,⟨⟨Z579,Z4326,Z7624,Z579⟩,⟨Z1404,(R Z5240 u106 106),Z1404,Z1404⟩,⟨(R Z2374 u38 38),Z6432,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3242 63),Z7095,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4668 u106 106),Z7841,(R u79 Z752 79)⟩,⟨Z1630,Z5694,Z1630,Z1630⟩,⟨(R u113 Z2569 113),Z6663,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,(R Z7198 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R Z7351 u94 94),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R Z4888 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1978,Z6067,Z1978,Z1978⟩,⟨Z2912,Z6847,Z2912,Z2912⟩⟩,⟨⟨Z374,(R (R Z4096 u76 76) u106 106),(R (R Z7518 u88 88) u94 94),Z374⟩,⟨(R u26 Z1291 26),(R Z5056 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2238,(R Z6215 u82 82),Z2238,Z2238⟩,⟨Z3115,(R Z6990 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z647 79),Z4440,(R Z7701 u94 94),(R u79 Z647 79)⟩,⟨(R Z1442 u90 90),(R Z5292 u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6512 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),Z7132,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4730,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5817 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z6712,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3574,(R (R Z7214 u82 82) u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R (R Z7245 u82 82) u94 94),(R u1 Z9 1)⟩,⟨Z951,(R Z4761 u106 106),Z951,Z951⟩,⟨(R u100 Z1847 100),(R Z5849 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u120 Z2691 120),(R Z6749 u82 82),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R Z188 u76 76),Z3864,(R Z7406 u88 88),(R Z188 u76 76)⟩,⟨(R u22 Z1093 22),(R Z4926 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2084,Z6122,Z2084,Z2084⟩,⟨Z3002,(R (R Z6910 u82 82) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z4160,(R (R Z7546 u88 88) u104 104),(R u65 Z449 65)⟩,⟨(R u26 Z1314 26),Z5137,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2295,(R Z6307 u94 94),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z7051 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,Z4510,(R Z7749 u104 104),Z702⟩,⟨(R u26 (R u22 Z1505 22) 26),Z5463,(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨(R u49 Z2524 49),Z6568,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,Z7168,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R Z7285 u82 82),Z35⟩,⟨Z977,Z4805,Z977,Z977⟩,⟨(R Z1893 u38 38),(R Z5964 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6768 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,(R Z3974 u76 76),(R Z7443 u94 94),Z275⟩,⟨(R Z1176 u88 88),(R (R Z4984 u76 76) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2141,Z6151,Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z6939 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4228 u106 106),(R Z7566 u88 88),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1392,Z5178,Z1392,Z1392⟩,⟨Z2349,(R Z6388 u88 88),Z2349,Z2349⟩,⟨Z3220,(R Z7082 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z737 15),Z4632,Z7807,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5606,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6619,Z2541,Z2541⟩,⟨Z3436,(R Z7186 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R Z7318 u88 88),(R u65 Z70 65)⟩,⟨Z1006,Z4854,Z1006,Z1006⟩,⟨(R u102 Z1959 102),Z6031,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2847 127),Z6817,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4044,(R (R Z7505 u88 88) u104 104),(R u79 Z341 79)⟩,⟨Z1261,(R Z5034 u76 76),Z1261,Z1261⟩,⟨Z2159,(R (R Z6191 u82 82) u94 94),Z2159,Z2159⟩,⟨Z3100,(R Z6971 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z586,(R Z4344 u106 106),(R Z7641 u94 94),Z586⟩,⟨(R u26 Z1408 26),Z5254,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u102 Z2382 102),Z6463,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3250 127),Z7106,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4680,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1655 u94 94),Z5728,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2593 u82 82),Z6672,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3528,(R (R Z7202 u82 82) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3764,Z7361,Z139⟩,⟨(R u22 Z1077 22),Z4894,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2001,Z6083,Z2001,Z2001⟩,⟨(R u113 Z2943 113),Z6873,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z380,(R Z4108 u76 76),(R Z7522 u88 88),Z380⟩,⟨(R u26 Z1295 26),(R Z5066 u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2243,(R Z6220 u82 82),Z2243,Z2243⟩,⟨Z3119,(R Z7018 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),Z4456,(R Z7709 u94 94),(R u79 Z658 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5298,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6520 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z7136,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4736 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1737 u38 38),(R Z5822 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2645,(R Z6720 u94 94),Z2645,Z2645⟩,⟨Z3589,(R Z7222 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7255 u82 82),(R u65 Z21 65)⟩,⟨Z964,Z4767,Z964,Z964⟩,⟨(R u100 Z1854 100),Z5858,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2706 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3874,(R Z7410 u88 88),(R u1 Z212 1)⟩,⟨(R u22 Z1100 22),(R Z4933 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2122,(R Z6127 u94 94),Z2122,Z2122⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6914 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z459,Z4172,(R (R Z7550 u88 88) u104 104),Z459⟩,⟨Z1356,Z5144,Z1356,Z1356⟩,⟨Z2312,Z6328,Z2312,Z2312⟩,⟨Z3195,(R Z7057 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z712,(R Z4528 u106 106),Z7758,Z712⟩,⟨(R u22 Z1509 22),(R Z5489 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2528 113),Z6583,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R Z7173 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R Z7291 u82 82),(R u1 Z39 1)⟩,⟨Z981,Z4812,Z981,Z981⟩,⟨(R u102 Z1899 102),Z5991,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 (R u102 Z2782 102) 120),(R Z6794 u88 88),(R u120 (R u102 Z2782 102) 120),(R u120 (R u102 Z2782 102) 120)⟩⟩,⟨⟨(R u102 Z286 102),Z3990,(R Z7489 u88 88),(R u102 Z286 102)⟩,⟨Z1181,(R (R Z4995 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2145,Z6163,Z2145,Z2145⟩,⟨Z3071,(R Z6947 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z524 15),Z4240,(R Z7583 u94 94),(R u15 Z524 15)⟩,⟨(R u26 Z1396 26),Z5189,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2355,(R Z6398 u88 88),Z2355,Z2355⟩,⟨(R Z3227 u94 94),(R Z7086 u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4648,(R Z7822 u104 104),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5643,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6627,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R Z7190 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z7338,(R u1 Z90 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4877,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1969 102),(R Z6046 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u120 Z2886 120),(R Z6829 u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z349,(R Z4056 u76 76),(R Z7510 u88 88),Z349⟩,⟨Z1280,(R (R Z5040 u76 76) u106 106),Z1280,Z1280⟩,⟨Z2212,(R Z6196 u82 82),Z2212,Z2212⟩,⟨Z3107,Z6980,Z3107,Z3107⟩⟩,⟨⟨Z591,Z4354,Z7679,Z591⟩,⟨Z1412,Z5262,Z1412,Z1412⟩,⟨(R u102 Z2389 102),Z6488,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3254 127),(R Z7122 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4696,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6684,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3539,(R (R Z7206 u82 82) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3795,Z7385,(R Z163 u36 36)⟩,⟨(R u22 Z1081 22),Z4900,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2024 u104 104),Z6095,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),Z6891,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4120 u76 76),(R Z7527 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1299 26),Z5089,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2249,(R Z6227 u82 82),Z2249,Z2249⟩,⟨Z3124,Z7028,Z3124,Z3124⟩⟩,⟨⟨Z671,Z4470,(R Z7722 u94 94),Z671⟩,⟨Z1470,Z5308,Z1470,Z1470⟩,⟨Z2476,Z6535,Z2476,Z2476⟩,⟨(R u127 Z3291 127),Z7149,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),Z5827,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2671 u36 36),Z6730,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3595,(R (R Z7227 u82 82) u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7270 u82 82),(R u65 Z25 65)⟩,⟨Z969,Z4776,Z969,Z969⟩,⟨(R u100 Z1864 100),Z5868,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2719 49),(R Z6758 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R Z7434 u94 94),(R u65 Z226 65)⟩,⟨Z1135,(R Z4955 u76 76),Z1135,Z1135⟩,⟨(R Z2131 u106 106),Z6135,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),Z6920,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4186,(R Z7557 u88 88),(R u26 Z475 26)⟩,⟨Z1366,Z5166,Z1366,Z1366⟩,⟨Z2326,Z6346,Z2326,Z2326⟩,⟨Z3199,Z7067,Z3199,Z3199⟩⟩,⟨⟨(R Z721 u94 94),Z4538,Z7767,(R Z721 u94 94)⟩,⟨(R u26 Z1513 26),Z5499,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2532 113),Z6595,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R (R Z7177 u82 82) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R Z7308 u88 88),(R u1 Z43 1)⟩,⟨Z985,Z4836,Z985,Z985⟩,⟨(R u102 Z1906 102),Z6008,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u120 (R u102 Z2793 102) 120),(R Z6798 u88 88),(R u120 (R u102 Z2793 102) 120),(R u120 (R u102 Z2793 102) 120)⟩⟩,⟨⟨Z300,Z4006,(R Z7496 u88 88),Z300⟩,⟨Z1187,(R Z5006 u76 76),Z1187,Z1187⟩,⟨Z2149,(R Z6175 u82 82),Z2149,Z2149⟩,⟨Z3091,(R Z6951 u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z555 79),Z4252,Z7592,(R u79 Z555 79)⟩,⟨Z1400,Z5218,Z1400,Z1400⟩,⟨Z2364,(R Z6406 u94 94),Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R Z7091 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4656 u106 106),(R Z7829 u104 104),(R u79 Z748 79)⟩,⟨Z1606,Z5658,Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R Z6652 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z7194 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,(R (R Z7346 u94 94) u104 104),(R u65 Z115 65)⟩,⟨(R u22 Z1025 22),(R Z4883 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6059 u94 94),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u120 (R (R Z2908 u88 88) u104 104) 120),(R Z6836 u94 94),(R u120 (R (R Z2908 u88 88) u104 104) 120),(R u120 (R (R Z2908 u88 88) u104 104) 120)⟩⟩,⟨⟨Z365,(R Z4076 u76 76),(R (R Z7514 u88 88) u94 94),Z365⟩,⟨(R Z1286 u90 90),(R Z5045 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2229,(R Z6210 u82 82),Z2229,Z2229⟩,⟨Z3111,(R (R Z6985 u94 94) u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z634 15),Z4368,(R Z7695 u94 94),(R u15 Z634 15)⟩,⟨Z1427,(R Z5285 u106 106),Z1427,Z1427⟩,⟨Z2401,(R Z6497 u94 94),Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z7127 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4714,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5743,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6695,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3563,(R (R Z7210 u82 82) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3823,Z7396,(R Z167 u36 36)⟩,⟨(R u22 Z1085 22),(R Z4908 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2029,(R Z6103 u82 82),Z2029,Z2029⟩,⟨Z2961,(R Z6902 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z411 1),Z4132,(R (R Z7532 u88 88) u104 104),(R u1 Z411 1)⟩,⟨(R u26 Z1303 26),Z5098,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2258,(R Z6232 u82 82),Z2258,Z2258⟩,⟨(R u127 Z3151 127),(R Z7040 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,(R Z4486 u106 106),(R Z7728 u94 94),Z690⟩,⟨(R Z1495 u94 94),Z5439,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2501 u104 104),Z6547,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7154 u104 104),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4747 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1796 100),Z5833,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u120 (R u100 Z2679 100) 120),Z6736,(R u120 (R u100 Z2679 100) 120),(R u120 (R u100 Z2679 100) 120)⟩,⟨Z3615,(R Z7237 u82 82),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R (R Z7242 u82 82) u94 94),(R u1 Z6 1)⟩,⟨Z940,Z4755,Z940,Z940⟩,⟨Z1808,(R Z5843 u106 106),Z1808,Z1808⟩,⟨(R u120 (R u100 Z2685 100) 120),Z6745,(R u120 (R u100 Z2685 100) 120),(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨(R u100 Z180 100),Z3860,(R Z7402 u88 88),(R u100 Z180 100)⟩,⟨(R u22 Z1090 22),(R Z4922 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z6114 u88 88),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z2982,(R Z6907 u82 82),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z441 65),Z4146,(R Z7541 u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1308 26),Z5127,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u100 Z2276 100),Z6290,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3163 127),(R Z7047 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,Z4498,Z7740,Z695⟩,⟨(R u22 Z1502 22),Z5459,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2509 49),Z6559,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3300 127),Z7162,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R Z7280 u82 82),(R u65 Z31 65)⟩,⟨Z974,Z4782,Z974,Z974⟩,⟨(R (R u100 Z1870 100) u104 104),Z5959,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2739 113),(R Z6763 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3883,(R Z7440 u94 94),Z247⟩,⟨Z1167,(R Z4965 u76 76),Z1167,Z1167⟩,⟨Z2138,Z6147,Z2138,Z2138⟩,⟨(R u127 Z3050 127),Z6934,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4206,(R Z7562 u88 88),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1388,(R Z5174 u106 106),Z1388,Z1388⟩,⟨Z2345,(R Z6363 u88 88),Z2345,Z2345⟩,⟨Z3208,Z7078,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z730 15),(R Z4622 u106 106),Z7793,(R u15 Z730 15)⟩,⟨(R u26 (R u22 Z1518 22) 26),Z5600,(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u113 Z2538 113),Z6611,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R Z7183 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R Z7314 u88 88),(R u65 Z65 65)⟩,⟨Z990,Z4851,Z990,Z990⟩,⟨(R u102 Z1956 102),Z6023,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6804 u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4034,(R Z7502 u88 88),(R u79 Z334 79)⟩,⟨(R Z1207 u56 56),(R Z5030 u76 76),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2154,(R Z6188 u82 82),Z2154,Z2154⟩,⟨Z3096,(R Z6957 u88 88),Z3096,Z3096⟩⟩,⟨⟨Z580,Z4328,Z7626,Z580⟩,⟨(R u26 Z1405 26),Z5245,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u102 Z2376 102),Z6448,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3247 63),(R Z7096 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4672 u106 106),Z7845,(R u79 Z753 79)⟩,⟨Z1631,Z5704,Z1631,Z1631⟩,⟨(R u113 Z2572 113),Z6667,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3498,(R Z7199 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,Z7356,(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),Z4889,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1980,Z6071,Z1980,Z1980⟩,⟨(R u49 Z2920 49),(R Z6864 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z377,(R Z4098 u76 76),(R (R Z7519 u88 88) u94 94),Z377⟩,⟨(R u26 Z1292 26),Z5058,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2240,(R Z6216 u82 82),Z2240,Z2240⟩,⟨Z3116,(R Z6991 u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z648 79),(R Z4444 u106 106),(R Z7702 u94 94),(R u79 Z648 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5294 u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6514 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,Z7133,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z787 79),Z4732,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5818 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),(R Z6714 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R Z7215 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R (R Z7246 u82 82) u94 94),(R u1 Z18 1)⟩,⟨Z960,Z4763,Z960,Z960⟩,⟨(R u100 Z1848 100),Z5853,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u120 (R u100 Z2692 100) 120),(R (R Z6750 u82 82) u88 88),(R u120 (R u100 Z2692 100) 120),(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨Z194,Z3866,(R Z7407 u88 88),Z194⟩,⟨(R u22 Z1094 22),(R Z4929 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2104,Z6123,Z2104,Z2104⟩,⟨(R Z3012 u106 106),(R Z6911 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4164 u106 106),(R (R Z7547 u88 88) u104 104),(R u65 Z450 65)⟩,⟨Z1341,Z5140,Z1341,Z1341⟩,⟨Z2300,Z6311,Z2300,Z2300⟩,⟨Z3175,(R Z7052 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z706,Z4512,(R Z7753 u104 104),Z706⟩,⟨(R u26 Z1506 26),(R Z5481 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2525 113),Z6571,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,Z7169,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,(R Z7286 u82 82),(R u1 Z36 1)⟩,⟨Z978,(R Z4806 u106 106),Z978,Z978⟩,⟨(R Z1894 u38 38),Z5980,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2753,Z6776,Z2753,Z2753⟩⟩,⟨⟨(R u102 Z277 102),(R Z3976 u76 76),(R Z7472 u104 104),(R u102 Z277 102)⟩,⟨(R Z1177 u88 88),(R Z4987 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,Z6152,Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z6940,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4232,(R Z7567 u94 94),Z512⟩,⟨Z1393,Z5179,Z1393,Z1393⟩,⟨Z2351,(R Z6391 u88 88),Z2351,Z2351⟩,⟨Z3224,(R Z7083 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z741 15),Z4634,Z7811,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5628,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6623,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z7187 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3727,(R Z7319 u88 88),(R Z87 u82 82)⟩,⟨Z1016,Z4855,Z1016,Z1016⟩,⟨(R u102 Z1960 102),(R Z6034 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2849 127),(R Z6818 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4048,(R Z7507 u88 88),(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5036 u76 76) u106 106),Z1273,Z1273⟩,⟨Z2189,(R (R Z6192 u82 82) u94 94),Z2189,Z2189⟩,⟨Z3101,Z6972,Z3101,Z3101⟩⟩,⟨⟨Z588,Z4346,(R Z7642 u94 94),Z588⟩,⟨(R u26 Z1409 26),Z5256,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u102 Z2383 102),Z6474,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3251 127),(R Z7107 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,Z4688,Z758,Z758⟩,⟨(R (R Z1656 u88 88) u94 94),Z5730,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2594,Z6675,Z2594,Z2594⟩,⟨Z3530,(R (R Z7203 u82 82) u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7374,Z141⟩,⟨(R u22 Z1078 22),Z4896,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2016,Z6084,Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R Z6884 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z390,(R Z4114 u76 76),(R (R Z7524 u88 88) u104 104),Z390⟩,⟨(R u26 Z1296 26),Z5069,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2245,(R Z6222 u82 82),Z2245,Z2245⟩,⟨Z3121,(R Z7020 u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z659 79),Z4464,(R Z7710 u94 94),(R u79 Z659 79)⟩,⟨Z1447,Z5299,Z1447,Z1447⟩,⟨Z2454,(R Z6526 u94 94),Z2454,Z2454⟩,⟨(R u63 Z3270 63),Z7139,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4738 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5823,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2647,Z6726,Z2647,Z2647⟩,⟨Z3591,(R Z7224 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R Z7263 u82 82),(R u65 Z22 65)⟩,⟨Z965,Z4769,Z965,Z965⟩,⟨(R u100 Z1858 100),Z5859,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2707 49),(R Z6755 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3875,(R Z7412 u94 94),(R u1 Z213 1)⟩,⟨(R u22 Z1101 22),(R Z4935 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2125,(R Z6128 u94 94),Z2125,Z2125⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6915 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z471 26),Z4174,(R (R Z7551 u88 88) u104 104),(R u26 Z471 26)⟩,⟨Z1362,Z5146,Z1362,Z1362⟩,⟨Z2317,Z6331,Z2317,Z2317⟩,⟨Z3196,Z7058,Z3196,Z3196⟩⟩,⟨⟨Z715,Z4532,Z7762,Z715⟩,⟨Z1510,(R Z5490 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z6584,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R (R Z7174 u82 82) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,(R Z7292 u82 82),(R u1 Z40 1)⟩,⟨Z982,Z4827,Z982,Z982⟩,⟨(R u102 Z1900 102),Z5995,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2787 102),(R (R Z6795 u88 88) u94 94),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3992,(R (R Z7490 u88 88) u94 94),(R u102 Z288 102)⟩,⟨(R u22 Z1183 22),(R Z5000 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2146,Z6168,Z2146,Z2146⟩,⟨Z3085,(R (R Z6948 u88 88) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z531 15),Z4246,(R Z7584 u94 94),(R u15 Z531 15)⟩,⟨(R u26 Z1397 26),Z5211,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2358,(R Z6400 u88 88),Z2358,Z2358⟩,⟨(R Z3228 u94 94),(R (R Z7088 u88 88) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4650 u106 106),(R Z7824 u104 104),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5648,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6628,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,(R (R Z7191 u82 82) u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z7340,(R u1 Z91 1)⟩,⟨(R Z1021 u88 88),Z4878,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1970 102),(R Z6047 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u120 Z2896 120),(R Z6830 u94 94),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z353,(R Z4062 u76 76),(R Z7511 u88 88),Z353⟩,⟨(R Z1282 u90 90),(R (R Z5041 u76 76) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2214,(R Z6199 u82 82),Z2214,Z2214⟩,⟨Z3108,(R Z6982 u94 94),Z3108,Z3108⟩⟩,⟨⟨Z618,Z4356,(R Z7688 u94 94),Z618⟩,⟨Z1413,Z5264,Z1413,Z1413⟩,⟨Z2390,Z6492,Z2390,Z2390⟩,⟨(R u127 Z3255 127),(R Z7123 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4704,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6686,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,(R (R Z7207 u82 82) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3799,Z7387,(R Z164 u36 36)⟩,⟨(R u22 Z1082 22),Z4903,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2025 u104 104),Z6098,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),Z6897,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4122,(R Z7528 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1300 26),Z5091,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2252,(R Z6228 u82 82),Z2252,Z2252⟩,⟨(R u63 Z3127 63),Z7030,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z680,Z4472,(R Z7724 u94 94),Z680⟩,⟨Z1471,Z5309,Z1471,Z1471⟩,⟨Z2477,Z6536,Z2477,Z2477⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7151,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4744 u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u36 36),Z5828,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6731 u82 82),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3596,(R Z7233 u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R (R Z7273 u82 82) u104 104),(R u65 Z27 65)⟩,⟨Z970,(R Z4777 u106 106),Z970,Z970⟩,⟨(R (R u100 Z1865 100) u104 104),Z5871,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2727 113),(R Z6759 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R Z7435 u94 94),(R u65 Z227 65)⟩,⟨Z1141,(R Z4958 u76 76),Z1141,Z1141⟩,⟨(R Z2133 u106 106),Z6136,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6921 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4188,(R Z7558 u88 88),(R u26 Z478 26)⟩,⟨Z1367,Z5167,Z1367,Z1367⟩,⟨Z2339,(R Z6352 u88 88),Z2339,Z2339⟩,⟨Z3200,(R Z7068 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z722 u94 94),Z4540,Z7768,(R Z722 u94 94)⟩,⟨(R u22 Z1514 22),Z5502,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2533 113),Z6597,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R Z7178 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R (R Z7309 u88 88) u94 94),(R u1 Z44 1)⟩,⟨Z986,Z4837,Z986,Z986⟩,⟨Z1911,Z6011,Z1911,Z1911⟩,⟨Z2806,(R (R Z6799 u88 88) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z4008,(R Z7498 u88 88),(R u15 Z308 15)⟩,⟨(R u22 Z1193 22),(R Z5008 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2150,(R (R Z6178 u82 82) u88 88),Z2150,Z2150⟩,⟨Z3092,(R (R Z6952 u88 88) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z556 79),Z4318,Z7600,(R u79 Z556 79)⟩,⟨Z1401,Z5220,Z1401,Z1401⟩,⟨Z2367,(R Z6408 u94 94),Z2367,Z2367⟩,⟨(R u63 Z3235 63),(R Z7092 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4658 u106 106),Z7833,(R u79 Z749 79)⟩,⟨Z1617,Z5659,Z1617,Z1617⟩,⟨(R u49 Z2550 49),Z6655,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,(R (R Z7195 u82 82) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R Z7347 u94 94),(R u65 Z116 65)⟩,⟨Z1063,(R Z4884 u106 106),Z1063,Z1063⟩,⟨(R u102 Z1975 102),(R Z6060 u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u120 (R (R Z2909 u88 88) u104 104) 120),(R Z6837 u94 94),(R u120 (R (R Z2909 u88 88) u104 104) 120),(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩⟩,⟨⟨Z366,(R Z4080 u76 76),(R (R (R Z7515 u88 88) u94 94) u104 104),Z366⟩,⟨Z1287,(R Z5047 u76 76),Z1287,Z1287⟩,⟨Z2230,(R Z6211 u82 82),Z2230,Z2230⟩,⟨Z3112,(R Z6987 u94 94),Z3112,Z3112⟩⟩,⟨⟨Z643,Z4424,(R Z7696 u94 94),Z643⟩,⟨Z1429,Z5286,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6500 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z7128,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4716,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5746,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6700,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3564,(R (R Z7211 u82 82) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z173,Z3830,(R Z7398 u88 88),Z173⟩,⟨(R u22 Z1086 22),(R Z4910 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2039,(R Z6104 u82 82),Z2039,Z2039⟩,⟨Z2965,(R (R Z6903 u82 82) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4138,(R Z7534 u88 88),(R u1 Z426 1)⟩,⟨(R u26 Z1304 26),Z5100,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2261,Z6242,Z2261,Z2261⟩,⟨(R u127 Z3152 127),(R Z7041 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,(R Z4488 u106 106),(R Z7729 u94 94),Z691⟩,⟨(R Z1496 u94 94),Z5443,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2502 u104 104),Z6548,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3296 127),(R Z7157 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R Z4749 u76 76),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨(R u100 Z1797 100),Z5834,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u120 Z2680 120),Z6738,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3616,(R (R Z7238 u82 82) u94 94),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R (R Z7243 u82 82) u94 94),(R u1 Z7 1)⟩,⟨Z948,Z4756,Z948,Z948⟩,⟨Z1817,(R Z5846 u106 106),Z1817,Z1817⟩,⟨(R u100 Z2689 100),Z6747,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3861,(R Z7403 u88 88),(R u100 Z183 100)⟩,⟨(R u22 Z1091 22),(R Z4924 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z6118,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u26 Z2984 26),(R Z6908 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4148,(R Z7544 u88 88),(R u65 Z446 65)⟩,⟨(R u26 Z1310 26),Z5133,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u100 Z2285 100),(R Z6294 u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3164 127),(R Z7048 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,Z4500,Z7744,Z696⟩,⟨Z1503,Z5460,Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z6563,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,Z7163,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7283 u82 82),(R u65 Z32 65)⟩,⟨Z975,Z4783,Z975,Z975⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R Z6765 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3885,(R Z7441 u94 94),(R u22 Z261 22)⟩,⟨Z1168,(R Z4980 u76 76),Z1168,Z1168⟩,⟨Z2139,Z6148,Z2139,Z2139⟩,⟨(R u127 Z3051 127),(R Z6935 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4208,(R Z7563 u88 88),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1389,(R Z5176 u106 106),Z1389,Z1389⟩,⟨Z2347,(R Z6383 u88 88),Z2347,Z2347⟩,⟨Z3214,Z7079,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z731 15),(R Z4624 u106 106),(R Z7802 u104 104),(R u15 Z731 15)⟩,⟨(R u26 Z1519 26),(R Z5601 u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2539 113),Z6612,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3433,(R Z7184 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R Z7315 u88 88),(R u65 Z66 65)⟩,⟨Z1004,(R Z4852 u106 106),Z1004,Z1004⟩,⟨(R u102 Z1957 102),Z6028,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6805 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4036,(R Z7503 u88 88),(R u79 Z335 79)⟩,⟨Z1235,(R Z5031 u76 76),Z1235,Z1235⟩,⟨Z2155,(R (R Z6189 u82 82) u94 94),Z2155,Z2155⟩,⟨Z3097,(R Z6958 u88 88),Z3097,Z3097⟩⟩,⟨⟨Z581,(R Z4341 u106 106),Z7629,Z581⟩,⟨(R u26 Z1406 26),Z5247,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2377,(R Z6452 u94 94),Z2377,Z2377⟩,⟨(R u127 Z3248 127),Z7098,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4676,Z7852,(R u79 Z754 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5726,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2573 113),Z6668,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3505,(R Z7200 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,Z7357,(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),Z4890,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1983,Z6079,Z1983,Z1983⟩,⟨(R u49 Z2932 49),(R Z6865 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z378,(R Z4100 u76 76),(R (R Z7520 u88 88) u94 94),Z378⟩,⟨(R u26 Z1293 26),Z5060,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2241,(R Z6218 u82 82),Z2241,Z2241⟩,⟨Z3117,Z6996,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z656 79),Z4448,(R Z7703 u94 94),(R u79 Z656 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5296 u106 106),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6516 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z7134,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4733 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5819 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),(R Z6717 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3578,(R (R Z7216 u82 82) u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R (R Z7247 u82 82) u94 94),(R u65 Z19 65)⟩,⟨Z961,Z4764,Z961,Z961⟩,⟨(R u100 Z1852 100),Z5855,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2693 100),(R Z6751 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R Z7408 u88 88),(R u1 Z200 1)⟩,⟨(R u22 Z1095 22),(R (R Z4930 u76 76) u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2108,Z6124,Z2108,Z2108⟩,⟨(R Z3013 u90 90),(R Z6912 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R (R Z7548 u88 88) u104 104),(R u65 Z452 65)⟩,⟨Z1343,(R Z5141 u106 106),Z1343,Z1343⟩,⟨Z2303,Z6312,Z2303,Z2303⟩,⟨Z3177,(R Z7054 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z708,Z4522,Z7754,Z708⟩,⟨(R u26 Z1507 26),Z5484,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2526 113),Z6579,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7171,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R Z7287 u82 82),(R u1 Z37 1)⟩,⟨Z979,Z4809,Z979,Z979⟩,⟨(R Z1896 u38 38),Z5984,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6779 u88 88),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z282 102),Z3978,Z7481,(R u102 Z282 102)⟩,⟨(R Z1179 u88 88),(R Z4989 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2143,Z6155,Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z6944,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4236,Z7573,(R u15 Z518 15)⟩,⟨Z1394,Z5183,Z1394,Z1394⟩,⟨Z2352,(R Z6394 u88 88),Z2352,Z2352⟩,⟨(R Z3225 u94 94),(R (R Z7084 u88 88) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4636,Z7814,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5630,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6624,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3445,(R (R Z7188 u82 82) u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7327,Z88⟩,⟨(R (R Z1017 u82 82) u88 88),Z4857,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1967 102),(R Z6035 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2850 127),Z6826,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4050 u76 76),(R Z7508 u88 88),(R u79 Z344 79)⟩,⟨Z1274,(R (R Z5037 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2191,(R Z6194 u82 82),Z2191,Z2191⟩,⟨Z3105,Z6977,Z3105,Z3105⟩⟩,⟨⟨Z589,Z4348,Z7647,Z589⟩,⟨(R u26 Z1410 26),Z5260,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2384,Z6476,Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z7117,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4692,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),Z5731,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2595 49),Z6679,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3531,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z146,Z3793,(R Z7378 u104 104),Z146⟩,⟨(R u22 Z1079 22),Z4897,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2019,Z6087,Z2019,Z2019⟩,⟨(R u113 Z2947 113),(R Z6887 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4116 u76 76),(R Z7525 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1297 26),Z5071,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2246,(R Z6223 u82 82),Z2246,Z2246⟩,⟨Z3122,Z7022,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z660 79),Z4466,(R (R Z7715 u94 94) u104 104),(R u79 Z660 79)⟩,⟨Z1452,Z5303,Z1452,Z1452⟩,⟨Z2465,(R Z6528 u94 94),Z2465,Z2465⟩,⟨(R u63 Z3271 63),Z7144,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4739 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5824,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6727,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3593,(R Z7225 u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R Z7264 u82 82),(R u65 Z23 65)⟩,⟨Z966,Z4772,Z966,Z966⟩,⟨(R u100 Z1859 100),Z5864,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2712 49),(R Z6756 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R Z7423 u94 94),(R u65 Z221 65)⟩,⟨Z1129,(R Z4936 u76 76),Z1129,Z1129⟩,⟨Z2128,Z6131,Z2128,Z2128⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6916 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z472,Z4176,(R Z7554 u88 88),Z472⟩,⟨Z1363,Z5147,Z1363,Z1363⟩,⟨Z2318,Z6335,Z2318,Z2318⟩,⟨Z3197,Z7062,Z3197,Z3197⟩⟩,⟨⟨(R Z718 u94 94),Z4534,Z7765,(R Z718 u94 94)⟩,⟨(R u26 (R u22 Z1511 22) 26),(R Z5492 u106 106),(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u113 Z2530 113),Z6587,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z7175 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3701,(R Z7293 u88 88),(R u1 Z41 1)⟩,⟨Z983,(R Z4831 u106 106),Z983,Z983⟩,⟨(R u102 Z1901 102),Z5999,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u120 Z2790 120),(R Z6796 u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u102 Z291 102),Z4000,(R Z7491 u88 88),(R u102 Z291 102)⟩,⟨(R u22 Z1184 22),(R Z5004 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2147,(R Z6170 u82 82),Z2147,Z2147⟩,⟨Z3086,(R Z6949 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z4248,(R Z7586 u94 94),(R u79 Z550 79)⟩,⟨(R u26 Z1398 26),Z5214,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2360,Z6402,Z2360,Z2360⟩,⟨(R Z3229 u94 94),(R Z7089 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4652 u106 106),(R Z7825 u104 104),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5655,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6632 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R Z7192 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R Z7343 u94 94),(R u1 Z92 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4879,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6055,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z6832 u94 94) u104 104),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z356,(R Z4064 u76 76),(R (R Z7512 u88 88) u94 94),Z356⟩,⟨(R Z1283 u90 90),(R Z5042 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2217,(R Z6200 u82 82),Z2217,Z2217⟩,⟨Z3109,(R Z6983 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z621 15),Z4362,(R (R Z7690 u94 94) u104 104),(R u15 Z621 15)⟩,⟨Z1414,Z5266,Z1414,Z1414⟩,⟨(R u102 Z2394 102),(R Z6495 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),(R Z7124 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4706,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5738,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6688,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3551,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3800,Z7389,(R Z165 u36 36)⟩,⟨(R u22 Z1083 22),(R Z4904 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2027 u104 104),Z6099,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),Z6900,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4124,(R Z7529 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1301 26),(R Z5095 u106 106),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2254,(R Z6230 u82 82),Z2254,Z2254⟩,⟨(R u63 Z3128 63),(R Z7038 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,Z4482,(R Z7725 u94 94),Z688⟩,⟨Z1491,Z5312,Z1491,Z1491⟩,⟨Z2478,Z6539,Z2478,Z2478⟩,⟨(R u127 Z3293 127),(R Z7152 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4745 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1788 u36 36),Z5830,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6733,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3613,(R Z7235 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R (R Z7275 u82 82) u104 104),(R u65 Z28 65)⟩,⟨Z971,Z4778,Z971,Z971⟩,⟨(R (R u100 Z1866 100) u104 104),Z5883,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2731 113),(R Z6760 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R Z7436 u94 94),(R u65 Z232 65)⟩,⟨Z1142,(R (R Z4959 u76 76) u106 106),Z1142,Z1142⟩,⟨(R Z2134 u106 106),Z6139,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),Z6927,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z481,Z4194,(R Z7559 u88 88),Z481⟩,⟨Z1369,Z5168,Z1369,Z1369⟩,⟨Z2342,(R Z6354 u88 88),Z2342,Z2342⟩,⟨Z3201,Z7069,Z3201,Z3201⟩⟩,⟨⟨(R Z723 u94 94),Z4548,Z7775,(R Z723 u94 94)⟩,⟨(R u22 Z1515 22),Z5504,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2534 113),Z6600,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R Z7180 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z7310 u88 88),(R u1 Z45 1)⟩,⟨Z987,(R Z4842 u106 106),Z987,Z987⟩,⟨Z1917,Z6012,Z1917,Z1917⟩,⟨(R u63 Z2826 63),(R Z6801 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4024 u106 106),(R Z7499 u88 88),(R u15 Z309 15)⟩,⟨(R u22 Z1194 22),(R Z5010 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2151,(R Z6182 u82 82),Z2151,Z2151⟩,⟨Z3093,(R Z6954 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),Z4320,Z7604,(R u79 Z557 79)⟩,⟨Z1402,Z5221,Z1402,Z1402⟩,⟨(R Z2369 u38 38),Z6411,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3237 63),(R Z7093 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4660 u106 106),Z7836,(R u79 Z750 79)⟩,⟨Z1627,Z5662,Z1627,Z1627⟩,⟨(R u49 Z2551 49),Z6656,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R Z7196 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R Z7349 u94 94),(R u65 Z117 65)⟩,⟨Z1069,(R Z4885 u106 106),Z1069,Z1069⟩,⟨(R (R u102 Z1976 102) u104 104),Z6063,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u120 (R (R Z2910 u88 88) u104 104) 120),(R Z6838 u94 94),(R u120 (R (R Z2910 u88 88) u104 104) 120),(R u120 (R (R Z2910 u88 88) u104 104) 120)⟩⟩,⟨⟨Z369,(R Z4092 u76 76),(R (R Z7516 u88 88) u94 94),Z369⟩,⟨(R u26 Z1289 26),(R Z5049 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2236,(R Z6212 u82 82),Z2236,Z2236⟩,⟨Z3113,(R Z6988 u94 94),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z645 79),Z4426,(R Z7697 u94 94),(R u79 Z645 79)⟩,⟨Z1438,Z5288,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6504 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7130 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4718,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5748,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6703,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3566,(R (R Z7212 u82 82) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3854,(R Z7399 u88 88),(R u100 Z174 100)⟩,⟨(R u22 Z1087 22),(R Z4913 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6106,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨Z2977,(R Z6904 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),Z4140,(R Z7537 u88 88),(R u65 Z434 65)⟩,⟨(R u26 Z1305 26),Z5101,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2263 u36 36),(R Z6250 u94 94),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3153 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,Z4492,(R Z7730 u94 94),Z692⟩,⟨(R Z1497 u94 94),Z5450,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2503,Z6551,Z2503,Z2503⟩,⟨(R u127 Z3297 127),Z7158,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z917,(R Z4750 u76 76),Z917,Z917⟩,⟨(R u100 Z1798 100),(R Z5838 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2681 100),Z6740,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3618,(R (R Z7239 u82 82) u94 94),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32206 ok32206)
