import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s28072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 972886383511781432) (lf 57349)) (node (lf 319523) (lf 85768349646872) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 98963563479092) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723052) (lf 7231925392399170682888) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 109960827576452) (lf 783715955024183312) (lf 109960827576452) (lf 109960827576452)) (node (lf 25841409253391) (lf 1135020364117164056) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 136347495825484) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130805) (lf 882782497342455820) (lf 16712130805) (lf 16712130805))) (node (node (lf 1187983) (lf 94568939651116) (lf 1187983) (lf 1187983)) (node (lf 1098979476296319124) (lf 1116978477548699676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 828743701672427540) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 8117513229723985657876) (lf 974943) (lf 974943))) (node (node (lf 10537361555) (lf 963849490866044944) (lf 10537361555) (lf 10537361555)) (node (lf 11658900734477227950124) (lf 1116987273641852972) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 6912794663) (lf 891820484734795844) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 7231925408891845099558) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3539297) (lf 1062960569982206012) (lf 1335435)) (node (lf 100617059360903) (lf 1135001672419213336) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458639373) (lf 100063075008566) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315731) (lf 990866690986704904) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740152582149) (lf 94568939094040) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433773) (lf 1135043453861691416) (lf 1433773) (lf 1433773)) (node (lf 135804116164759) (lf 1135026961187029076) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812229816) (lf 990910674673303564) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161207443) (lf 1116988376039227438) (lf 14161207443) (lf 14161207443)) (node (lf 828762948696850582) (lf 810742496564248620) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 778331) (lf 122608700391460) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 93462515236900) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 774698306382430224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 900815588623450158) (lf 1613893) (lf 1613893)) (node (lf 136354878750920) (lf 118761349439570) (lf 136354878750920) (lf 136354878750920)) (node (lf 3506479) (lf 972888581327110182) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000343173) (lf 3277173) (lf 990910678431400004) (lf 10000343173)) (node (lf 32438747488267) (lf 98961684070424) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893181585) (lf 981886979791339578) (lf 13893181585) (lf 13893181585)) (node (lf 139104933028021) (lf 666609714691473420) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 95118293049477) (lf 136350381572120) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929061901273753084066) (lf 783712103512260636) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 666607518017028104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 1098959680723779604) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 99516339626131) (lf 102265520750650) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 837764096207568940) (lf 12416639157) (lf 12416639157)) (node (lf 106994141370981130044981282) (lf 1062940778773078054) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 1098979471933243428) (lf 3383707) (lf 3383707))) (node (node (lf 778273) (lf 6715425569931664982032) (lf 778273) (lf 778273)) (node (lf 118211393167559) (lf 1116988373153251374) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 972854494452875272) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 8707746001783609655338) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 1098999269853921372) (lf 13355901063)) (node (lf 33538124898317) (lf 102262098051096) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361377491) (lf 113256140750924) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 8707610877302113878028) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892722831) (lf 878297596391964716) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286613) (lf 981870486714155036) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810525) (lf 1098953083654496264) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 7305739396888977145876) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159239) (lf 119859854442586) (lf 12282159239) (lf 12282159239)) (node (lf 102816283967642) (lf 927836088755142700) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876069) (lf 1004411580903374904) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 1062960569982205988) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 1134986279256686608) (lf 1237135) (lf 1237135)) (node (lf 13490512009) (lf 98961684267060) (lf 13490512009) (lf 13490512009)) (node (lf 138554371817644) (lf 118756382900232) (lf 138554371817644) (lf 138554371817644)) (node (lf 3424585) (lf 972885283597484082) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 9002956965054864048184) (lf 155659)) (node (lf 1400995) (lf 810742494416699416) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 1135006070466281524) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 202318730371182) (lf 828737102253850632) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 9597722763) (lf 837759150552727568) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 7516880920) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 47834326425623) (lf 113257214541902) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130745) (lf 1098955282677465100) (lf 16712130745) (lf 16712130745))) (node (node (lf 10805715085) (lf 810743601377476654) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 6715398563727063498796) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718491165) (lf 891794096455729172) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 1098997066267262996) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1116971880478343184) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 810743596075876398) (lf 516143) (lf 516143)) (node (lf 1892551) (lf 122610043617348) (lf 1892551) (lf 1892551)) (node (lf 3162411) (lf 7231952430489609371686) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3178861) (lf 129756868476988) (lf 1089541)) (node (lf 1035927981061849222) (lf 95662612267032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601153036) (lf 100063075106870) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2007157) (lf 972885280778911752) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 95662008287256) (lf 42334217805837) (lf 42334217805837)) (node (lf 11678351504) (lf 7379472334386467536924) (lf 11678351504) (lf 11678351504)) (node (lf 9076798002144061571222) (lf 136347495825492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 9003001976861882023948) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 98966986031156) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 810742498443296812) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827031) (lf 122609640030244) (lf 1827031) (lf 1827031)) (node (lf 2105593) (lf 990885382684229668) (lf 2105593) (lf 2105593))) (node (node (lf 88521223348365) (lf 9150359758868735950864) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 95663149383726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742795) (lf 120960775348316) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 1098997067475222566) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 9003002007648207601732) (lf 13221666949)) (node (lf 102816082665643) (lf 1135006070465789976) (lf 102816082665643) (lf 102816082665643)) (node (lf 13826064528) (lf 1116994970223247418) (lf 13826064528) (lf 13826064528)) (node (lf 9298276040563618513076) (lf 882782497342259212) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 774704907479523466) (lf 819744752848519196) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1482805) (lf 810733701276532764) (lf 1482805) (lf 1482805)) (node (lf 121510733439131) (lf 747672311309844488) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 7748380189865518874644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 98966516703378) (lf 1116994973108994106) (lf 98966516703378) (lf 98966516703378)) (node (lf 1531963) (lf 900814490990870572) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 122607492366386) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 14496006180) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 810727104206766096) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 1116988373153480750) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722466349) (lf 6124985639985762959368) (lf 62129722466349) (lf 62129722466349)) (node (lf 3547567) (lf 828760191998033970) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1140924423) (lf 3383707) (lf 1140924423) (lf 1140924423)) (node (lf 59927477723173) (lf 109957605818392) (lf 59927477723173) (lf 59927477723173)) (node (lf 1089990970954113218) (lf 119852807913548) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 7748398199865981878284) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 900814494413422636) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 1134992876326453276) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555816989) (lf 801717705861644300) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606910172) (lf 8117396136133673811988) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 31337759285257) (lf 138549404860512) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126002723126591642) (lf 94565516869676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852564549) (lf 122610043519032) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 1098993765584617508) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 1116971880478834704) (lf 1318945) (lf 1318945)) (node (lf 1646789) (lf 1116991671688069172) (lf 1646789) (lf 1646789)) (node (lf 7584211051) (lf 6789149491433807593480) (lf 7584211051) (lf 7584211051)) (node (lf 3293515) (lf 990910677223440434) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 8707854095871248138296) (lf 1204357)) (node (lf 6778363941) (lf 94563100622872) (lf 6778363941) (lf 6778363941)) (node (lf 8634058124478159274122) (lf 100061195894838) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 972878683709046792) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 89619862126608) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 1135024762163740696) (lf 11745452175) (lf 11745452175)) (node (lf 119311441748167) (lf 1117005965339394126) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283577) (lf 8117450174931155845132) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 107214061273134) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 783720898799976492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 105181121531399715726917660) (lf 122610043224084) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2056431) (lf 801731996492808228) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 6641530507245635469328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 9297969756748374245422) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 945864779774967878) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 882796790993616934) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 972886384317087812) (lf 4630585349)) (node (lf 3825524745) (lf 981880382318559256) (lf 3825524745) (lf 3825524745)) (node (lf 12322920488879339913230) (lf 102260219150394) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329169461) (lf 8707773004689676255240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017453136196747268) (lf 10939367448) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 63225878470707) (lf 7895981168451274506268) (lf 63225878470707) (lf 63225878470707)) (node (lf 14564376776) (lf 119854284406874) (lf 14564376776) (lf 14564376776)) (node (lf 16980598971) (lf 801722100888141844) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004497941) (lf 100066497495094) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 7896026213243641315372) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695200) (lf 129749620613156) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227907) (lf 97860561813540) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 7379481334988652527632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 109964384813188) (lf 1135002771931103278) (lf 109964384813188) (lf 109964384813188)) (node (lf 16846266603) (lf 1062970465587028060) (lf 16846266603) (lf 16846266603)) (node (lf 3473719) (lf 972878685990748202) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4765048839) (lf 3473785) (lf 1098997069891141706) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 981884780365135896) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 63228026200147) (lf 1135017065582264392) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135043461982748852) (lf 990868890009763852) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1140973579) (lf 85767544659996) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864371) (lf 819740899725983772) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 1004410478170505224) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 8707628896098669903892) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 113260637192270) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 963864884029259820) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 1004418177570586674) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 909834881834975268) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 819734302656217104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486430125394151096454) (lf 819754093865517108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623630434348) (lf 7231790284410349322248) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3293509) (lf 882803388063383602) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4899086345) (lf 3539327) (lf 4899086345) (lf 4899086345)) (node (lf 11068532857727317475340) (lf 6443073560) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8929206034056095482002) (lf 138546787287116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 801717703512834060) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18143082815497) (lf 927836092177694764) (lf 18143082815497) (lf 18143082815497)) (node (lf 64324987297813) (lf 981870486714220572) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605901) (lf 909804096918732812) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056887) (lf 118757188403220) (lf 1056887) (lf 1056887))) (node (node (lf 10330428896601853558792) (lf 702640708586242064) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064438813) (lf 963864885774172204) (lf 33539064438813) (lf 33539064438813)) (node (lf 2007269) (lf 108858027065404) (lf 2007269) (lf 2007269)) (node (lf 3359007) (lf 1062970465587003428) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 1134986279256850448) (lf 2214797329) (lf 2214797329)) (node (lf 14564270217) (lf 98962489638964) (lf 14564270217) (lf 14564270217)) (node (lf 7449927727) (lf 8707610875103090622472) (lf 7449927727) (lf 7449927727)) (node (lf 3408207) (lf 1062950674377441336) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1062957271447273532) (lf 1204359)) (node (lf 1368103) (lf 981879282806915096) (lf 1368103) (lf 1368103)) (node (lf 59929625469003) (lf 1135007169977614390) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662547) (lf 882780298319200264) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 1116982327450206224) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 136347495694360) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 117654187327572) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018073) (lf 8117477196528920117260) (lf 17249018073) (lf 17249018073))) (node (node (lf 10403094675) (lf 95668451147822) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 6715425585324827770924) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297944732) (lf 122607492284452) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 118758396182564) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 6641602564839673528336) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 819750797209681966) (lf 1614019) (lf 1614019)) (node (lf 16711983305) (lf 945866978798223434) (lf 16711983305) (lf 16711983305)) (node (lf 3359023) (lf 7748515307749944885286) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 9002920942854914785348) (lf 2483200005)) (node (lf 1400875) (lf 1135002771930857496) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 927843784262795322) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028083) (lf 1098997065461956616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95118293049483) (lf 10939531288) (lf 95118293049483) (lf 95118293049483)) (node (lf 100617462112403) (lf 9297933718055750565916) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794139) (lf 138546787516512) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 909808493555646484) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840616371656237074) (lf 100066497790006) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3825639449) (lf 9297978762848117375020) (lf 3825639449) (lf 3825639449)) (node (lf 942181) (lf 882796792805621798) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 101159096746020) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 783705506442493968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 963865983540953134) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 6789032397843495747592) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 990885382684377130) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 1062968273408983122) (lf 13355786375)) (node (lf 1417261) (lf 1135007169977434136) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222141603906) (lf 981894676372734024) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896951) (lf 747674507984289804) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154239495) (lf 89620667564060) (lf 3154239495) (lf 3154239495)) (node (lf 29140480991253) (lf 900805693018800156) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191345281055680184474) (lf 118756383383560) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 972875385979420692) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691175943) (lf 7516880963) (lf 3691175943) (lf 3691175943)) (node (lf 102816351084699) (lf 1116987273641558060) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 1099000916571226162) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 1062957271447273508) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 900799095949033488) (lf 1826977) (lf 1826977)) (node (lf 180324806475784) (lf 837768491838160948) (lf 180324806475784) (lf 180324806475784)) (node (lf 139104127590573) (lf 801715503818375176) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227975) (lf 1098976173398392882) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900799099506311300) (lf 107212047581200) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 113255335444504) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158341) (lf 1135026961187029068) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 7453313345080875483148) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224996691971784716) (lf 963864889196724268) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702322573461) (lf 1134992876326518812) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057749) (lf 990868890211549196) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 8117450179329202356244) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 819734300642705424) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 9150566939844758159404) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547845) (lf 14967046204) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 765703200144965670) (lf 3178789) (lf 3178789))) (node (node (lf 1319069) (lf 85767007469592) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 963869282746941492) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 7231889363602151653384) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 972885284000137272) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 972888582535069752) (lf 90117)) (node (lf 352291) (lf 85769423388696) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 1116991671688233012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723052) (lf 972875385174114312) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885787659) (lf 878297594512916496) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 117653516222488) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045589) (lf 138546787516492) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554777) (lf 909804095509331980) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731940489) (lf 107213927350316) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751380) (lf 1134992876326617116) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725718556749) (lf 1004403881905946644) (lf 68725718556749) (lf 68725718556749)) (node (lf 909407) (lf 9002956945263654748180) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 981863889643962384) (lf 10537361547) (lf 10537361547)) (node (lf 11658900734476825231388) (lf 1135001672419770412) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 13208400242012120989734) (lf 909834883244310596) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375401) (lf 7453286337776762372134) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1597579) (lf 3162467) (lf 1098989367538040892) (lf 1597579)) (node (lf 819750800901554310) (lf 810743593928343576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551661581) (lf 1135007169977679926) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315699) (lf 1062924286098374664) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957921293) (lf 107213926793240) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745468561) (lf 6420241642551826022428) (lf 11745468561) (lf 11745468561)) (node (lf 135804116066455) (lf 7516979284) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1062968268711362572) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 1135002774548742190) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685277862) (lf 7896017206044386557996) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778327) (lf 108858027065380) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 882798990016725028) (lf 8657969249) (lf 8657969249))) (node (node (lf 86322065875085) (lf 8043555114444149587984) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 900815589428756526) (lf 46734412161093) (lf 46734412161093)) (node (lf 16644882632) (lf 122610043732050) (lf 16644882632) (lf 16644882632)) (node (lf 3522863) (lf 8707773021182350671910) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 1062968272469459012) (lf 13221568645)) (node (lf 58827831894059) (lf 98962489376792) (lf 58827831894059) (lf 58827831894059)) (node (lf 1687752) (lf 102262098362426) (lf 1687752) (lf 1687752)) (node (lf 136905641205941) (lf 747674506507878412) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6346382602072256233604) (lf 774708756574732316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8929043885775664726162) (lf 9150368772665060474908) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 1004384089891045384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492541) (lf 6789149498030877360148) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 99516339626117) (lf 963872585778118714) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622839) (lf 9150422824656682041388) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 882798991828877354) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 107756703416356) (lf 3178765) (lf 3178765))) (node (node (lf 221207) (lf 7379508356586416799760) (lf 221207) (lf 221207)) (node (lf 113812943986823) (lf 1135002771931168814) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129722662989) (lf 8707493781512778776584) (lf 62129722662989) (lf 62129722662989)) (node (lf 3309885) (lf 990910676686569514) (lf 3309885) (lf 3309885)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 1099008065946943596) (lf 13356032135)) (node (lf 59927477723179) (lf 1116994970222805016) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410953375891) (lf 113257214492748) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 9002758782482003574796) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 810742501865848876) (lf 11745222795) (lf 11745222795)) (node (lf 64325524332597) (lf 85768350040092) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555817045) (lf 1099000913752653832) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527069) (lf 7453313349478921994260) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642887) (lf 119857707090010) (lf 14429642887) (lf 14429642887)) (node (lf 137451504287914) (lf 9150512896649229615148) (lf 137451504287914) (lf 137451504287914)) (node (lf 7852630117) (lf 1004418177973239864) (lf 7852630117) (lf 7852630117)) (node (lf 3473689) (lf 1098989367538040868) (lf 3473689) (lf 3473689))) (node (node (lf 1826967) (lf 963849490866536464) (lf 1826967) (lf 1826967)) (node (lf 14564270279) (lf 981883680853688372) (lf 14564270279) (lf 14564270279)) (node (lf 1135037413930598572) (lf 1062924286098178056) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162443) (lf 8117450195821876772914) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 990910677626093624) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 819749693805658136) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 837769592691966006) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202318730371180) (lf 7231952413996934955016) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 10403029131) (lf 89619861962768) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 136347495596056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672278) (lf 963883576398102606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775325369) (lf 7453367388276404027404) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187981) (lf 819750800632234030) (lf 1187981) (lf 1187981)) (node (lf 65424633258023) (lf 7379481350381815316524) (lf 65424633258023) (lf 65424633258023)) (node (lf 105181121531399715726983244) (lf 909808494965243924) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105583) (lf 8707854076080038838292) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 1134986279256260624) (lf 14698111123) (lf 14698111123)) (node (lf 1515681) (lf 810743596881182766) (lf 1515681) (lf 1515681)) (node (lf 1892519) (lf 990899676537126980) (lf 1892519) (lf 1892519)) (node (lf 3244331) (lf 972878685722312742) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3244397) (lf 134154915053628) (lf 872488965)) (node (lf 8486322024707295297670) (lf 927837185984806936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601103884) (lf 1116992771199860790) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727597867093) (lf 8707745983091911983112) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 80999653353768227677749252) (lf 98966985670680) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 774704902915325980) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 138546787516500) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 9003074034455920082956) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944596496403) (lf 98966986162228) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 9150395803058917769260) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 14496292900) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1062942977795899428) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 9297933711458680799248) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 95663954690094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 129756868477023) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 9003074048749571244070) (lf 3424565) (lf 3424565)))) (node (node (node (lf 882786900221427845) (lf 3408249) (lf 9003074065242245660740) (lf 882786900221427845)) (node (lf 129205167038635) (lf 100060658843672) (lf 129205167038635) (lf 129205167038635)) (node (lf 1638544) (lf 109956800544840) (lf 1638544) (lf 1638544)) (node (lf 1135043461982863540) (lf 909804095509135372) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 774704907278172292) (lf 837759151358033948) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538930286643) (lf 810733702350274588) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139083) (lf 801715506838388744) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 972868788909555732) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 98966046916740) (lf 1135009371618508858) (lf 98966046916740) (lf 98966046916740)) (node (lf 33539064487979) (lf 9298059827641410191404) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 882803389875388466) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 120952453562404) (lf 3375377) (lf 3375377))) (node (node (lf 778263) (lf 810727105280507920) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 1135002771931398190) (lf 118211393151111) (lf 118211393151111)) (node (lf 68726792233005) (lf 6567707497755597504520) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178821) (lf 7231952437086679138354) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1140924421) (lf 3441023) (lf 1140924421) (lf 1140924421)) (node (lf 59926403915789) (lf 113254932774936) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380672499858) (lf 6443139148) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 972870987395973132) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 900827139401121836) (lf 13892968591) (lf 13892968591)) (node (lf 33538661720085) (lf 927827290783072284) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398294605) (lf 76972189777932) (lf 51133398294605) (lf 51133398294605)) (node (lf 1139548161054703836) (lf 8707691946493453205524) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84626873552489231146975240) (lf 138551552344160) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064504365) (lf 1116987273641623596) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852564517) (lf 1098979471933562936) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 120960775323684) (lf 3440925) (lf 3440925))) (node (node (lf 2214830105) (lf 1134986279256752144) (lf 2214830105) (lf 2214830105)) (node (lf 13490495625) (lf 1135006070465986612) (lf 13490495625) (lf 13490495625)) (node (lf 7584211047) (lf 747672308961034248) (lf 7584211047) (lf 7584211047)) (node (lf 3342667) (lf 1098997068280528946) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 9003002001051137835064) (lf 1335429)) (node (lf 3557072901) (lf 927836086473162776) (lf 3557072901) (lf 3557072901)) (node (lf 51132458688581) (lf 100062001201206) (lf 51132458688581) (lf 51132458688581)) (node (lf 7718199347) (lf 8117396129536604045320) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 107212048171024) (lf 13624270987) (lf 13624270987)) (node (lf 16040452267) (lf 119853210615832) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415315) (lf 1135020364117311566) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712114393) (lf 8707745985290935238668) (lf 16712114393) (lf 16712114393))) (node (node (lf 5570207763) (lf 927848737299611694) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 783720899605282860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 990873288258060308) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 91263491948580) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 702640711807500304) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 819750794793762862) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 118760544133190) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 1062940778772791334) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 972888583340376132) (lf 1409392645)) (node (lf 3825508361) (lf 95663954444312) (lf 3825508361) (lf 3825508361)) (node (lf 13893198023) (lf 102261024456762) (lf 13893198023) (lf 13893198023)) (node (lf 112434676557187077582389300) (lf 972892977360420872) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 81000834017453136398098436) (lf 10939432984) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 92487031301390908245950482) (lf 774704904257503260) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16644776150) (lf 1117012562409160794) (lf 16644776150) (lf 16644776150)) (node (lf 16846315739) (lf 828743699055018004) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 981884785264377910) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 819749696624312364) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450695200) (lf 134148203995172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3252619) (lf 882803388063301668) (lf 3252619) (lf 3252619))) (node (node (lf 8117288054694580748428) (lf 783705505100316688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026930679425286276) (lf 927837186387722286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726091) (lf 5460866824533992112136) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 8707691958588081111082) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 8707854105766852788298) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 100062001020952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033483997203) (lf 109957605916744) (lf 50033483997203) (lf 50033483997203)) (node (lf 2023543) (lf 1062926485121433612) (lf 2023543) (lf 2023543))) (node (node (lf 1140973575) (lf 963859940924637212) (lf 1140973575) (lf 1140973575)) (node (lf 33538661834789) (lf 837755297698627612) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855771) (lf 909801897895477256) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 6789203541226405904404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691192343) (lf 113262784675918) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 981879282807177260) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 118759201955890) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 945863679390810148) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 9150404794865009737744) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 819754094670823476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824868412175078228012) (lf 972858892499451912) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3342661) (lf 909824986230259762) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899151881) (lf 95668450910254) (lf 4899151881) (lf 4899151881)) (node (lf 11068532865973856010252) (lf 7516815384) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 51132995625029) (lf 981902372551442508) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 7231925394598193938444) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 94563637493795) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93091568025198314593337364) (lf 85768350105628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398229021) (lf 945832893937762316) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 1098959680723976212) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345598984) (lf 774698303697911824) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860077) (lf 9150548925446248644652) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876165) (lf 111057050353724) (lf 1876165) (lf 1876165)) (node (lf 3440927) (lf 1098999263142838308) (lf 3440927) (lf 3440927))) (node (node (lf 6509830169) (lf 774704900767711256) (lf 6509830169) (lf 6509830169)) (node (lf 1646729) (lf 98963563380788) (lf 1646729) (lf 1646729)) (node (lf 7449731119) (lf 9002758780282980319240) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 1098979471933276216) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1098986069003108412) (lf 1335431)) (node (lf 3691372583) (lf 94564442800152) (lf 3691372583) (lf 3691372583)) (node (lf 51132458688525) (lf 927841585239539766) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662515) (lf 909801896486076424) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 1134996725959720976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 138546787385368) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415255) (lf 117655261069396) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249018041) (lf 8707773006888699510796) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013707411) (lf 107214061436974) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 6862999537914772619308) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553297944732) (lf 122607894986788) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 1062940778772611108) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 6715389541134645952528) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 837765193840148526) (lf 1630403) (lf 1630403)) (node (lf 136354878750920) (lf 118760812568650) (lf 136354878750920) (lf 136354878750920)) (node (lf 3408175) (lf 972885282792177702) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630683653) (lf 3506545) (lf 972892981386952772) (lf 4630683653)) (node (lf 32438747504683) (lf 819754091852234776) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165199) (lf 927843785336537146) (lf 13893165199) (lf 13893165199)) (node (lf 136905641320629) (lf 9003074032256896827400) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86321394720901) (lf 13087014936) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816485367955) (lf 6641611578635998052380) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133398278219) (lf 1135043453861691488) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 945837291111481364) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840614172431630340) (lf 107214598438966) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 837764093791649836) (lf 8120639541) (lf 8120639541)) (node (lf 876647) (lf 118758396649510) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 882806686598234148) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489035404) (lf 783705507516235792) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98530627489893313900199942) (lf 981880382318870574) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 630578718649188360) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 1062942977796046890) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 1098997070428012626) (lf 11208351879)) (node (lf 33538124898341) (lf 102259682131992) (lf 33538124898341) (lf 33538124898341)) (node (lf 102157552558725185994768402) (lf 1135017065582428232) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798647) (lf 7231871351402665394188) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 1116982328255512604) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412517) (lf 900805693824106524) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675162) (lf 122610043125768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 9002812830075578630164) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838921751) (lf 117660831187030) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 1135001672419475500) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 122607895019576) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 1098986069003108388) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 79170474967056) (lf 1269911) (lf 1269911)) (node (lf 13490512069) (lf 837768493180338228) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817700) (lf 828737101985251336) (lf 138554371817700) (lf 138554371817700)) (node (lf 3260743) (lf 7305793456577180106802) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900799099506311300) (lf 734172510832263184) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15906218125) (lf 113256140750872) (lf 15906218125) (lf 15906218125)) (node (lf 46734814781461) (lf 7516979276) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583224) (lf 972878683977482252) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1224996691971784712) (lf 981879287706239020) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134702591025301) (lf 963856088607408156) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332555767837) (lf 1062926485121916940) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007727) (lf 8707745989688981749780) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 837748699420622864) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 94565516967980) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 120952655151164) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 7231889380094826070054) (lf 3227941) (lf 3227941))) (node (node (lf 1319057) (lf 927827290380009496) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385855918146) (lf 963869283820683316) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911023) (lf 972870987127537672) (lf 16040911023) (lf 16040911023)) (node (lf 3342675) (lf 8117450199120411656248) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 8707773031077955321912) (lf 155653)) (node (lf 417827) (lf 1134992876326060056) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 1135006070466150452) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723713644) (lf 8707664918298619166728) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 5033271307) (lf 810737552788455440) (lf 5033271307) (lf 5033271307)) (node (lf 61026049810447) (lf 119852807913496) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 1135043453861691468) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554745) (lf 118756651532300) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731940489) (lf 1116987276527599660) (lf 9731940489) (lf 9731940489)) (node (lf 134152768102548) (lf 9298275991627431346204) (lf 134152768102548) (lf 134152768102548)) (node (lf 51132995575837) (lf 81370236289044) (lf 51132995575837) (lf 51132995575837)) (node (lf 115457138689183988937637950) (lf 990910675210174484) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 79171279847440) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 9298276000423524368428) (lf 516155) (lf 516155)) (node (lf 1958119) (lf 945863680263340100) (lf 1958119) (lf 1958119)) (node (lf 3424553) (lf 9002812839971183280166) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335443) (lf 3309923) (lf 118761349333052) (lf 1335443)) (node (lf 1035927981531652258) (lf 819750793317302296) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625468941) (lf 981884780768084022) (lf 59929625468941) (lf 59929625468941)) (node (lf 16309182643) (lf 1098953083654209544) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143965709) (lf 95660598911000) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433745) (lf 6641602571436743295004) (lf 1433745) (lf 1433745)) (node (lf 9076798002144061571270) (lf 136347495694420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 1098997065730392076) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 819754099167117364) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675685277846) (lf 8043591158634331406380) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778319) (lf 122608834625572) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 945849385739436068) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230805) (lf 774698307187736592) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042086981) (lf 9150485876150976970798) (lf 55531042086981) (lf 55531042086981)) (node (lf 16644866248) (lf 990907373118521426) (lf 16644866248) (lf 16644866248)) (node (lf 3162419) (lf 9002956955159259398182) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000375941) (lf 3342709) (lf 1098997069488488516) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 98963563118616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13826064528) (lf 1116994970223116346) (lf 13826064528) (lf 13826064528)) (node (lf 139104664461493) (lf 765688905285795852) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 702640716170477700) (lf 783715955829489692) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061900174174208146) (lf 810733699934355484) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733439179) (lf 74773166325768) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 747678906030800916) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 810733704834072708) (lf 102265520914490) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622837) (lf 900814488574951468) (lf 16711622837) (lf 16711622837)) (node (lf 1925349) (lf 909820589593149482) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 111055640952868) (lf 3244301) (lf 3244301))) (node (node (lf 221199) (lf 810727102864588816) (lf 221199) (lf 221199)) (node (lf 127008023060679) (lf 95665028595758) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930637) (lf 9002641686692668473352) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326269) (lf 1062968270724628522) (lf 3326269) (lf 3326269)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 109956263641112) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605092909203) (lf 1117005965339246668) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 765688906493804556) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706443) (lf 819749701120606252) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 85769423781916) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555817037) (lf 76972189581324) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609606975724) (lf 7748461254658811691028) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429905047) (lf 1117012565295038554) (lf 14429905047) (lf 14429905047)) (node (lf 137451504287898) (lf 963864884029325356) (lf 137451504287898) (lf 137451504287898)) (node (lf 7315693637) (lf 118759604346936) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 118761349333028) (lf 3490073) (lf 3490073))) (node (node (lf 1826959) (lf 79171280338960) (lf 1826959) (lf 1826959)) (node (lf 13490512009) (lf 98962489573428) (lf 13490512009) (lf 13490512009)) (node (lf 138554371768492) (lf 1098953083654012936) (lf 138554371768492) (lf 138554371768492)) (node (lf 3195211) (lf 8707746006181656166450) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 1062968271664152632) (lf 1106053)) (node (lf 3557138469) (lf 837764092583575576) (lf 3557138469) (lf 3557138469)) (node (lf 1053955576127045770) (lf 837769593765707830) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 7453313342881852227592) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 963859940119330832) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 138546787287064) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248573974) (lf 981897974907617358) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018101) (lf 7748515293456293724172) (lf 17249018101) (lf 17249018101))) (node (node (lf 1187977) (lf 837765199141748782) (lf 1187977) (lf 1187977)) (node (lf 65424633258007) (lf 783720898263105580) (lf 65424633258007) (lf 65424633258007)) (node (lf 105180088500219139439820828) (lf 945837291984273428) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105567) (lf 9003001981259928535060) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 6346382602065745772560) (lf 14698111115) (lf 14698111115)) (node (lf 2105529) (lf 810743597954924590) (lf 2105529) (lf 2105529)) (node (lf 16040911047) (lf 1062957271447494724) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 8707691956389057855526) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3260781) (lf 1062970465587003452) (lf 1409359877)) (node (lf 3825524773) (lf 95663149137944) (lf 3825524773) (lf 3825524773)) (node (lf 1695823) (lf 1135007169977778230) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 9002893888271801679880) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81000834017446539126980612) (lf 100066497314840) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284441139) (lf 7600833263271384809500) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 1135043453861691476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 747678904554389524) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004465171) (lf 1135006073083625524) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655861) (lf 9297969755648862617644) (lf 3825655861) (lf 3825655861)) (node (lf 1585337444088922204) (lf 14967046180) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3187075) (lf 1098971775351734308) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 6641611572038928285712) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943859833552900) (lf 95665028431918) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181262891) (lf 134154915053663) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 7231925411090868355114) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3424633) (lf 990910678834053194) (lf 1105927)) (node (lf 102816082649227) (lf 927841584031383576) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 109957605851208) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498612) (lf 945832893064970252) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 774704907479523460) (lf 89620667269148) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 31339638579237) (lf 9150395794262824747036) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733373595) (lf 1004403881100640264) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 9002758786880050085908) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 810733704834072708) (lf 10939531340) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064422427) (lf 927836086473424940) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925351) (lf 1004410480989077554) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 129749620326436) (lf 3408145) (lf 3408145))) (node (node (lf 516111) (lf 9150395787665754980368) (lf 516111) (lf 516111)) (node (lf 8486466157489772093634) (lf 9298276001523035996206) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110016824881924623630630956) (lf 6789068426640514777096) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227973) (lf 972878686527619122) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1677860873) (lf 3473791) (lf 1677860873) (lf 1677860873)) (node (lf 59927477723149) (lf 5637767192) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089988771729391762) (lf 7516880972) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 8707628891700623392780) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 94568939356204) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 927827291588378652) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605909) (lf 882782499154460684) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609204256988) (lf 9002839851673342902292) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10330320810210796666888) (lf 136350381572208) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064504349) (lf 1135001672419541036) (lf 33539064504349) (lf 33539064504349)) (node (lf 6778560549) (lf 1099000916973879352) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 129756868476964) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 963849491537641488) (lf 2214830097) (lf 2214830097)) (node (lf 14564270277) (lf 927840485727911988) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 7231871349203642138632) (lf 7584211023) (lf 7584211023)) (node (lf 3391821) (lf 118759604322360) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 909834881834975292) (lf 1597573)) (node (lf 6778429477) (lf 94563637493784) (lf 6778429477) (lf 6778429477)) (node (lf 59928551710789) (lf 100063074943030) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 8707691939896383438856) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 89619862257680) (lf 11476885643) (lf 11476885643)) (node (lf 11745419407) (lf 119854284357656) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748119) (lf 1117005965339525198) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114361) (lf 9002893890470824935436) (lf 16712114361) (lf 16712114361))) (node (node (lf 5570453523) (lf 95668451049518) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 783720900679024684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16913244378) (lf 1062930883168428052) (lf 16913244378) (lf 16913244378)) (node (lf 1958111) (lf 882796790993436708) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 702640712344371216) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 819750795330633774) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 990900776048754758) (lf 15503777959) (lf 15503777959)) (node (lf 3506477) (lf 1098969576328626214) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483134469) (lf 3441009) (lf 8117477227315245695044) (lf 2483134469)) (node (lf 162731479318564) (lf 95665028186136) (lf 162731479318564) (lf 162731479318564)) (node (lf 16040714443) (lf 102262098198586) (lf 16040714443) (lf 16040714443)) (node (lf 112434528969722038816768052) (lf 990910674404868104) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 86321394720907) (lf 13086916632) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 774704905331245084) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136354006221000) (lf 1135026961187078234) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315707) (lf 81367887282196) (lf 16846315707) (lf 16846315707))) (node (node (lf 46732801155093) (lf 100066497658934) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639543) (lf 819749697698054188) (lf 8120639543) (lf 8120639543)) (node (lf 1585337444088922144) (lf 134155384815652) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3260675) (lf 118759201587236) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084564) (lf 7600842263873569800208) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026930679425286276) (lf 927837187193028654) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 630578717038575624) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 882798990016872490) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 9003074068540780544074) (lf 10134560903)) (node (lf 8633913990596238000266) (lf 100063074762776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63227623530515) (lf 109958679658568) (lf 63227623530515) (lf 63227623530515)) (node (lf 8121147479) (lf 1098955282677268492) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 85768349704220) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834773) (lf 837755298235498524) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407790235) (lf 945830694914506760) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792886373586534460) (lf 801722101559345172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838675991) (lf 7516880931) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 94564443062316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 122610043469874) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 118760409694244) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 837748701165731856) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 819754095744565300) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623227781164) (lf 9002677715489687502856) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3162439) (lf 118759201669170) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110510650499207) (lf 10939531331) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611234445) (lf 136347495530520) (lf 11611234445) (lf 11611234445)) (node (lf 64327672045651) (lf 117654187327564) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693423836756623476) (lf 828739301277106188) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10035172900632860393480) (lf 94568939421740) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101716973740181) (lf 85769423847452) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718605853) (lf 118756651819020) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 7748515297854340235284) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345582600) (lf 783705503086870544) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570860061) (lf 981879283209945132) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 115455096930364) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 1099008059235991588) (lf 3473695) (lf 3473695))) (node (node (lf 6509830161) (lf 783712100156669976) (lf 6509830161) (lf 6509830161)) (node (lf 14564270217) (lf 1116991671688134708) (lf 14564270217) (lf 14564270217)) (node (lf 16040943823) (lf 6789167505832317108232) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 7453367412465659838520) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 118760543928380) (lf 1597575)) (node (lf 3691307015) (lf 94565516541976) (lf 3691307015) (lf 3691307015)) (node (lf 59928551710733) (lf 927841586313281590) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 945830694041911304) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 89620666875928) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 136347495825432) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164807) (lf 119853210615892) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956054201) (lf 9002920912068589207564) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 95668451278894) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 7379508371979579588652) (lf 101717107859607) (lf 101717107859607)) (node (lf 16913244316) (lf 14965768228) (lf 16913244316) (lf 16913244316)) (node (lf 8658067553) (lf 1098969576328445988) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127537679366701088780) (lf 7379472327789397770256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 837765194645454894) (lf 1663171) (lf 1663171)) (node (lf 16644882660) (lf 990902975072010314) (lf 16644882660) (lf 16644882660)) (node (lf 3440943) (lf 8707745999584586399782) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 8117513256112264724548) (lf 4630814725)) (node (lf 32438613270539) (lf 900818886352863256) (lf 32438613270539) (lf 32438613270539)) (node (lf 16040714383) (lf 102261024522298) (lf 16040714383) (lf 16040714383)) (node (lf 139104664576181) (lf 666609713080860684) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95117487743109) (lf 10939662360) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213631667) (lf 783712102170083356) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033349713947) (lf 1135043453861691504) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 118757188206612) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83418980840616371454885892) (lf 1116992774085738550) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279119897) (lf 837764094328520748) (lf 66524279119897) (lf 66524279119897)) (node (lf 942183) (lf 122610043371558) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 118759604289572) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 9150368766067990708240) (lf 270359) (lf 270359)) (node (lf 98531217785703672605851654) (lf 95663954755630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 7231754255613330292744) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 7453367404769078444074) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 9003002015344788996178) (lf 13355835527)) (node (lf 24741897609229) (lf 102260219002904) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 1135017065582559304) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 7453232280287582666764) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 1134996726765027356) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 927827290380402716) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029609626) (lf 990866691188293640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 828743699323617300) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 117658683834454) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 927836086876094508) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 882806688410271800) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 118760812396580) (lf 3375385) (lf 3375385))) (node (node (lf 1269903) (lf 79171280273424) (lf 1269903) (lf 1269903)) (node (lf 14564270279) (lf 900818887158333492) (lf 14564270279) (lf 14564270279)) (node (lf 1135037413930598572) (lf 74770817515528) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293511) (lf 7453367409167124955186) (lf 3293511) (lf 3293511)))) (node (node (node (lf 109960357789828) (lf 774708755769425936) (lf 109960357789828) (lf 109960357789828)) (node (lf 129753983303820) (lf 113257214492696) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135158293) (lf 136347495694412) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693423836756623416) (lf 8117396131735627300876) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1224996691971768328) (lf 94568939520044) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101167217918100) (lf 981870487116922908) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725987057741) (lf 81370236092436) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007711) (lf 9002893894868871446548) (lf 1007711) (lf 1007711))) (node (node (lf 6107127827) (lf 79169937670160) (lf 6107127827) (lf 6107127827)) (node (lf 68723570745373) (lf 1116987273641721900) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449927751) (lf 129749620613180) (lf 7449927751) (lf 7449927751)) (node (lf 3260709) (lf 8707628905994274553894) (lf 3260709) (lf 3260709))) (node (node (lf 1335331) (lf 85767544340504) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 9150548929844295155764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040714415) (lf 8707628889501600137224) (lf 16040714415) (lf 16040714415)) (node (lf 3424597) (lf 8707746009480191049784) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 972892980581646392) (lf 90119)) (node (lf 1368227) (lf 783720896249823256) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 1116991671688364084) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 9002812823478508863496) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033517067) (lf 819744752043212816) (lf 5033517067) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 6443139096) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262509879316) (lf 113256140800078) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130777) (lf 1062926485121630220) (lf 16712130777) (lf 16712130777))) (node (node (lf 10805715085) (lf 1135001675037114412) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 6641611587432091074604) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 882786897200971796) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 1062968269248233492) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 79172353589264) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 810743595539005486) (lf 516151) (lf 516151)) (node (lf 2023655) (lf 118760409915460) (lf 2023655) (lf 2023655)) (node (lf 3522857) (lf 828753594928267302) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 120960775323708) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 900815587817930776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249052438445024641036) (lf 981884781841825846) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9224480056519836713138) (lf 7453367386077380771848) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42334217707533) (lf 95668450738200) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417361) (lf 6715389547731715719196) (lf 1417361) (lf 1417361)) (node (lf 8191327264458147414166) (lf 138546787385428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 8707854071681992327180) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 837768497676632116) (lf 14161436819) (lf 14161436819)) (node (lf 1107986675685179542) (lf 810742497369554988) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827035) (lf 111057050353700) (lf 1827035) (lf 1827035)) (node (lf 2105597) (lf 118758664650788) (lf 2105597) (lf 2105597))) (node (node (lf 121506572230797) (lf 774698308261478416) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 927837185985052718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925227) (lf 1062964968028889170) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 990910676418134054) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 8707854102468317904964) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 1116991671687872536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1687696) (lf 1135009369001033786) (lf 1687696) (lf 1687696)) (node (lf 1135043461982863588) (lf 76969840771084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 774698310208405636) (lf 810737553593761820) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929061901273685835922) (lf 810733700471226396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 122604673597448) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 7231871355800711905300) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85771907383428) (lf 102265521045562) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475188) (lf 900814489917128748) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990885) (lf 1062942977796333610) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 115454224334884) (lf 3293453) (lf 3293453))) (node (node (lf 778267) (lf 810727103401459728) (lf 778267) (lf 778267)) (node (lf 118210990497927) (lf 1116988373153349678) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930605) (lf 666607514057605128) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 8707854088174666743850) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 33538124849165) (lf 109956800512024) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361344659) (lf 117653516222540) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880279) (lf 7231889365801174908940) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 837764099630121004) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 1116978477548535836) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057755) (lf 765688908842614796) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 972878684514353172) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 963870385950048390) (lf 136350381572192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 137451504222362) (lf 94564443127852) (lf 137451504222362) (lf 137451504222362)) (node (lf 7315693605) (lf 118759604609080) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 990907372917112868) (lf 3375389) (lf 3375389))) (node (node (lf 999887088542466190) (lf 79172354080784) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14564270277) (lf 98963563315252) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 6272640657369000624136) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 9002893911361545863218) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1098997068683182136) (lf 1138821)) (node (lf 3020201989) (lf 900814488306286616) (lf 3020201989) (lf 3020201989)) (node (lf 1053962173196812426) (lf 927841584031563830) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 7748461248061741924360) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 981874338628845584) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 117655261069336) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038389123694614) (lf 113257214640206) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956283609) (lf 972885281047347212) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1204243) (lf 95668450983982) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 7600842279266732589100) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 105181121531399715726983196) (lf 118757188689940) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056439) (lf 765703198936973348) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 6420169578360718196752) (lf 14698373275) (lf 14698373275)) (node (lf 17181376672) (lf 9150395804158429397038) (lf 17181376672) (lf 17181376672)) (node (lf 16040911015) (lf 909835982755938374) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 9002839861568947552294) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 1099008059235991612) (lf 2483101701)) (node (lf 2617548809) (lf 963865983540641816) (lf 2617548809) (lf 2617548809)) (node (lf 12322920488879339945998) (lf 1116992771199991862) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528305913909) (lf 972888579313844232) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 81000834017453136398098442) (lf 102265520603160) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32439284424723) (lf 774704903452196892) (lf 32439284424723) (lf 32439284424723)) (node (lf 136903762043081) (lf 981902372954128470) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599003) (lf 765693303332306964) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496389) (lf 837769597188259894) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772813337) (lf 819749695819005996) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585320401457348640) (lf 120952655151140) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3219847) (lf 828760191729549348) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 6715398548333900709904) (lf 121506572181645) (lf 121506572181645)) (node (lf 125357748953282) (lf 1116988373153185838) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040960235) (lf 134155385634932) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 828755793951522858) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 1062968272872112202) (lf 4764803079)) (node (lf 6862972516324592599178) (lf 100061195714584) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033618231379) (lf 109958679593032) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513980596) (lf 118756651335692) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 85767544397852) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 819740899189112860) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855819) (lf 882780300131205128) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 6789167512429386874900) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 98966516703364) (lf 10939662412) (lf 98966516703364) (lf 98966516703364)) (node (lf 67624059232299) (lf 94563637755948) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990887) (lf 909824987639660594) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 134148203708452) (lf 3440913) (lf 3440913))) (node (node (lf 778255) (lf 9297969740255699828752) (lf 778255) (lf 778255)) (node (lf 7896134315035445444742) (lf 819754093328646196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110016382146554406048989228) (lf 666607515668217864) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3260741) (lf 9002839868166017318962) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532865973856059428) (lf 119852807847960) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1089990970752647314) (lf 136347495596108) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 9002776796880513089548) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 107213927055404) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 963856087936303132) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398294557) (lf 891789698409218060) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 882786895388966932) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345598996) (lf 138549404860528) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860085) (lf 963864884700430380) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941733) (lf 107758515421244) (lf 1941733) (lf 1941733)) (node (lf 3522845) (lf 134154915053604) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 981863890047156240) (lf 6509830173) (lf 6509830173)) (node (lf 1777865) (lf 963869282075836468) (lf 1777865) (lf 1777865)) (node (lf 7584210991) (lf 972868788104249352) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 990893079265771576) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 118760409694268) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 963864884028997656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336231399437) (lf 1116992771199696950) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 9002839845076273135624) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 107212048302096) (lf 13624369291) (lf 13624369291)) (node (lf 16040452263) (lf 7516979224) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 1135020364117442638) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 972888579582279692) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10134659219) (lf 963865988708352046) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 9150368781461153497132) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832844956) (lf 91265840758820) (lf 14832844956) (lf 14832844956)) (node (lf 1153058960071049438) (lf 909818389160312868) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 51129237020685) (lf 702640713149677584) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 819750796135940142) (lf 680003) (lf 680003)) (node (lf 16711999689) (lf 1062958370959122502) (lf 16711999689) (lf 16711999689)) (node (lf 3522861) (lf 7453367402570055188518) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 8707773037675025088580) (lf 4630618117)) (node (lf 162731479318536) (lf 1116988373152940056) (lf 162731479318536) (lf 162731479318536)) (node (lf 13893197967) (lf 1135009369000869946) (lf 13893197967) (lf 13893197967)) (node (lf 112434676543674628493180980) (lf 1062968268442927112) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 95117487743115) (lf 119857706909720) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619602099) (lf 9150359765465805717532) (lf 102816619602099) (lf 102816619602099)) (node (lf 16644776136) (lf 136347495825504) (lf 16644776136) (lf 16644776136)) (node (lf 16846250203) (lf 882786895388770324) (lf 16846250203) (lf 16846250203))) (node (node (lf 46732801187861) (lf 107214598307894) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136281) (lf 9150404810258172526636) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 801731999512805414) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 1098976173398310948) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489084556) (lf 783705505637187600) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125357547602052) (lf 9150512897748741242926) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 6272523563778688778248) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 118758664798250) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 990910679370924114) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 1116992771199516696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026183699) (lf 963880277863219272) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147447) (lf 6272640659568023879692) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 89620667432988) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299827) (lf 837755299040804892) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675210) (lf 1004418174752014344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 7231925398996240449556) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691175955) (lf 10939662420) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 94565516804140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 1062947375842844722) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 990899676335603748) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 900799095412162576) (lf 1319055) (lf 1319055)) (node (lf 40136939708425) (lf 9297978767246163886132) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 765686706262540296) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211591) (lf 1062947375842558002) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79174032212100) (lf 89619861536784) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906218155) (lf 138546787221528) (lf 15906218155) (lf 15906218155)) (node (lf 51132995624981) (lf 119853210615884) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515448) (lf 7231952416195958210572) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224988445433233416) (lf 94563637682220) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025331) (lf 1116978477548601372) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555767885) (lf 122610043158540) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056831) (lf 972885281584218132) (lf 1056831) (lf 1056831))) (node (node (lf 1269787) (lf 810727101253746704) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 981879284283686956) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676933) (lf 14496292924) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 6567806593440074252326) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 819740897712504856) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 1135006070466052148) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 765686707470549000) (lf 16040943791) (lf 16040943791)) (node (lf 3195219) (lf 7748515317645549535288) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 118760812396604) (lf 1204363)) (node (lf 6912663591) (lf 1116987273641295896) (lf 6912663591) (lf 6912663591)) (node (lf 59929625468997) (lf 100062001266742) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880243) (lf 118756383096840) (lf 16577880243) (lf 16577880243))) (node (node (lf 42332338626571) (lf 94560953065496) (lf 42332338626571) (lf 42332338626571)) (node (lf 1071952929991475342) (lf 138546787516440) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 119854284357716) (lf 118211661586583) (lf 118211661586583)) (node (lf 16711884985) (lf 9002956940865608237068) (lf 16711884985) (lf 16711884985))) (node (node (lf 12013723795) (lf 107214061568046) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 810742496027377708) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 107758515421220) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 828755793682972708) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 774698305845559312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 837765195719196718) (lf 1728707) (lf 1728707)) (node (lf 15436906696) (lf 1062960569982378058) (lf 15436906696) (lf 15436906696)) (node (lf 3457327) (lf 9002893904764476096550) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9002956971651933814852) (lf 9463472261)) (node (lf 58827831877675) (lf 98961147199512) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092016033906830) (lf 102262098264122) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 6789068428839538032652) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95118293082253) (lf 13087146008) (lf 95118293082253) (lf 95118293082253)) (node (lf 6863008549520194945170) (lf 783712102706954268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104575551798932480008470554) (lf 630578720997998600) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2072701) (lf 1062930883167944724) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840616371656237060) (lf 1135007172595253302) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639513) (lf 837764095133827116) (lf 8120639513) (lf 8120639513)) (node (lf 942187) (lf 990883183862710310) (lf 942187) (lf 942187)) (node (lf 3482023) (lf 1062950674377408548) (lf 3482023) (lf 3482023))) (node (node (lf 270351) (lf 9297942718657935556624) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 95665028497454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 7453115184498247565320) (lf 15772246187) (lf 15772246187)) (node (lf 3178813) (lf 972885283060613162) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 1062970472834891868) (lf 11208417415)) (node (lf 59926403964965) (lf 102261024309272) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222074355730) (lf 113255335444556) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 972868788372684812) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 783720904101576748) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286629) (lf 85767544733724) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956382669815962) (lf 1062924286098661384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 7231952420594004721684) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 1117010366271782998) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 927836087681400876) (lf 138001260044443) (lf 138001260044443)) (node (lf 8929278100447367282850) (lf 1004410481391730744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 990902974870536228) (lf 3408153) (lf 3408153))) (node (node (lf 1826971) (lf 1116971880478769168) (lf 1826971) (lf 1826971)) (node (lf 1646791) (lf 927840484519936052) (lf 1646791) (lf 1646791)) (node (lf 130307833233580) (lf 882780298319003656) (lf 130307833233580) (lf 130307833233580)) (node (lf 3342663) (lf 7748515314347014651954) (lf 3342663) (lf 3342663)))) (node (node (node (lf 109960827576454) (lf 878296495001272336) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433647) (lf 1117005965339246616) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 138546787385420) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693423836756607032) (lf 8707691942095406694412) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 9731956877) (lf 107213927219244) (lf 9731956877) (lf 9731956877)) (node (lf 134152768102578) (lf 85769423945756) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555702301) (lf 122605478903828) (lf 53332555702301) (lf 53332555702301)) (node (lf 974959) (lf 972892978165727252) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 79170474541072) (lf 6107389979) (lf 6107389979)) (node (lf 11658617006051033448476) (lf 1135001672419639340) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7986798663) (lf 134155384815676) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 801731997163995174) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 963856087935844376) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 9150566944242804670516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1076488969238724782) (lf 801715504489578504) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3359063) (lf 9002893914660080746552) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p28072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e6c2428eca9d8f3b1c76484851f313b1e23e84791d8d453e0bc819ea07b11f481e514d8e42148c8a4844f100e2024434885d102a200429881bd0915452e27d914103de20840cf876f8f921dba8a4c17f0d52113c26051478d620d8a29ac51f0a6945162c585a0a2872064426c84f1099450628f81ef09f614c289fc58b0b39417602b804100ed3a7620a84231d394126786904908f6417209dc391007604ec3ad83aa88db18942364fa5830602e40d84ecd9d9a3e9423d8f9e88db049c236513da27a2c0427b8ae6a27b13ec2828c7ca27704742375139802a007403b5137803201da89ac529096544ce293852908d144c62c9858f0e2d0ace10282b2a25f0e7c08e846ca25b1ac41b2512b8e4e0e3a894c39f08d9449e020807ca24b081c2c58224a10f03541c385ef0e4643743048799a10e1e62891c0d505193a6e35883669d3306140db45fb8b7e026412a45f78bf617dc2af43a787220e9a748c2030106091a745ce8b1d323a4420a8ea69d333a2c74c84131d253a6620c8e8b9d363a6420f8e8aa2431c6c36850478836105c823511f8aca0eb23e8c8130fa11d6640987588eb71f4c3e3875aa23b15342a786bc8e8316543a0511b826e067a88cc56f0b16033288bc7270dd144562f7838901aa0a2a889c85b10ba20ca888c5ef0b8e181a299c51f0e4614ca376c0bf01721bb402d80268e77158c017873aa21f158c36385d2a21b159c2d5820301064314122910b8f121de2884c0cd0e4a1c5a883c6890d361c5a882c29f012603ac2065103810e09123d2c8570f49440688085c70b9231fa880cb550b8a2dfa7c4cf89046608c478a4f899f1208bc79d50ffa1fe15ac2b3904aa1ff3d642b18f5a88e3049c2384313870e0c4a87ec0310751089e1038063052e089a87dc08f081543e629485e5004e06040f350f790d21e6287ac51f0a660674879c8170ed321743b450f18cae42aa877d0870fdd033635686ab0abd0326064800f019943b61038226a1d7023c2064741840e1d02874c5bb081a102401086b30abd439e2b886950b3943960e280f8a1c71abc28986e8a1c305ec26150df8bde182286ec5ef04360a3286dc08f081d436628986eaa1af15bc86ac5b30bbd207640f881ca1570e1c10d85ef051a072418a50a58d5205fc1aa482b8a4e1aec38b47338c4a049c16141bb8c2a157c330864c837306e40e981ba8ac3158479e856f201a15c480785731ff200f43998fed0e7707fc39bc2ed04d2085a399cfed0efe1cec3e8877d0e6e21043bd8733105615cc7fc83911e7a00f42b8900f0ade40342b086c704d242ac1d685d3214a16a480150ab8ae2403c2b98ff90ade403479e85610a92151420a90ab083e400c80590a5081e42c4262860f200d42a679e90a9201d434e08580c6a1a312e435f851aa19f42cc3bd50cd8ffe21a43ae50a5890a11fc23c8ee72016401c08e90a4a1971cb43e550c984b63fb2852c5490a8e11e485250c78d8a120c31b50c583fe00d41358216a18716a42e750b9807e42e2860c1ff05da096c10b50bf821a01da85ec10500ed42ee06181a30352079a85cc105018d42de1d485d3216b1f34859c847105517562ea9002a1630bb4857c6c70c6d42b680682691fd942ae20a84232006023c73d509f807e427a854c2ed1fd9429e33781650649429680384c508dd1f8e3f188570f9501ee00b800f00f5428e3f188570ef1428600b800f213f041403c509d88fa044c09e509b8ad60bc410b50998cde059425450978fc6215c3a150958d021a3438b509382aa19540b9867d21231d9440f8852a11b0e1c0a98657062a053e33e87ad10d221220a4c6af09b502060a78011029101fe040800d00fd1a661f7859b0d0f1a1c34c87168bab0e7484645d18b160c7402f82288a6f175429b85d0a11f422c0a2508d8b7e0264206508b8232045c0f350698a5617f421f4f2984c63ca2376c1a3035202e40f3811720d11bae37587070dd941a610380c5004e068c0d49068a00b082c17c90048fbb204c3ee43b187320ec2844c7050c12219c843c86910611f5642b87e28e5b1cb43ea50858236052a3c4c8570f11420e1318f4287630f9c1d847f98e6e1fe2840c11d028d1f5e00f81468f531cdc3d4472f8e5e1f5a83fc39907610ed61cc83b4a0fb174c3f18857105141ee38d8608a0f315cc1d9c39907d20eca1dbc3990af20eda83bc11b02991fa639d87e88f4f1e9c3c5c8470f1541d60f9851f00da14cc839c0fd20e3206c3a8c8390ea117960af8163004d17862f285450bc141be0b0815d004d41ae357818709b51d060318228839b07340e286a706ae1b4c3db886910b11cfe2f787230a4203540fa8533102a206c3a0873f100e1d4441b84c301f21074303501581220a4412b465185ea046c161464b8ca2151c32550058236186c1614ffd83aa076c0db4ff58306061c2074f2f9e5e40142118ff49e5f107420b8ffc9ce3108c80a42cd83ae07740db42cb85960b3483542d19ce2391c16d8e88859b0b447a782cd1fb10b2e79782e305960b7c79b506d8e0e06141b242d185a20b9c798506ba0d63cbe83682d705da3cba836cf4105a63f3a835cf391f920b6c7f9506980be079a833c047076d38f6022814c9b67419c6d9802b005e38f26d9d0671b8e00d46d95067805a00cc01c8db4a0cb4194751842120bd4196211841f1d41) (ReplayFast.packedGroup 6 0x47562f98246a3a707e474c51d19fea10fa8e7c0370161473635c836697ff2ffc0db51cb81aa17bc881477786ea1dda8e4c0d501f1471e38e915ea38b206c41b90dea38708e488a51c189c2445a8dfc23b06ad46f603780faa3772fd45f451b9a2ee181a8dbc535236b3ea40b951b3808e41fa8d8c173235f1d843a751ad8f021f4a8d5c06f01fa46a683885348e9743dc3a551a78d520fe426151a5a0de0c9a8d1c0db0861468628090b6a33f1aec26f518b826605ba85bc1ef014645748c5881b038a1d4407c47778d4e05e41c285010e3a07bc28f8815102e1edc3b4884106ae0d540cf81a10da61b4485b80830b56184408880a50b9e20a43c487a50a820914159865b0be21dda8c2c5ed2309219602280c48edf1dbc432519d9cd609ac7e2519b82fe130a079c1c501e5466602b90eca32f162c87651958aee0eba8c8c18709b9433e2b3826b218a433c2e9518b83de462a8bac71b2322457242cc6a710da17bc11d883121ee1edc8ba8246839b1a9c36981cd10b2464e87b82468de7063c35d84dc8c1704cc0cf46058c161bcc3025191902e206c4208837231f1b4c37d860697eb13dc5fa518d903a14d28c5d15d21e606828c4d15f230f20743d0518581ae10ba8c1c75101f546062b885a0a2ff05e40d0517d834243cc8af517b8d5e13728bcc0a90b9209ca8bbd1710a6945d60e28356a2e717b43045171903a20ea8b7c75501f545b6086807ea2d717cc146516981f6459e3aa8608a2cb1fe43e75163a2be453636991499082205a891d15d20e203ea88fc81d22bd2ffe0c38bfea23301b405180fca223014c02a81e68e731ce43ba510d8ade1672882d0e5034141ce839915c904b0744412510381f2181c3aac755107943f601f80c321eb005c03b46358ad218d2878c56f227d43a61e084aaa1c3035c07d50c78e3a4306280915ea177049c31282c4829b003400c814ca16f1b442b186d28ddb011437650b1808a42ea84dc391216d1cfe272873ea11b19548a6504783de43d2438c39d220921be19a90f08a631c84298486d8e364442435c337211921a62b190c690cf15ac858485d8a42452242dc41d208d215e1c49122909f081c88c48478722447a41cc26b2219207e1c890fc902716b488147f38a4243823e4c0392135100e2b590c085170e74874424787120a2a101c203048d0916101824487ff0e542014315870e0c52146c38905190a1e1c4828686230e541ff430f870e0c4215ac387061d0a261c48288842f07fc10b4205840a0ad21d4c39107510eb61c883ac87770e4c1dd43bd87260ef21dfc393077d11661cb845888bf0e5c22f445b872e116a25fc521097d130e29084c2885f149421747b58f921ed23d1c7c90f451e5e3e487968f0f1f243c347558f921d520e8c81f03a11db640f876c8f8f207c3f94753903e1d4a3b2c81f0ec9002e3e3800a8f8b1f1c3e247818f8e1e023a4c7c70e911ce640987388e8f204c3a34837907220da3cfc8390f3d1e4e41c87928ffb213c3fe47ab909e1eaa401c84f10051f8642787e09083217442d480990ba20223f6c85d0fd91ee642e87b88f2321743c8477790d21dda39ec8690e79201e43488068fff21a43ff47ef90d21fba3dbc8690f6d1eb643487ac905f20bc420480f905e203a3e0c82f0f812036423880c8fcf211c3f34745908e1d122a0c8570a811cae42b872a8feb215c3fa470590da1c12413c8710e0920964378704904721ac382477790ce1c122c1c8270b05150641185408eeb20942a041d18eee07423b9c77503a11dc63b981d08e7b1dc40e8400b8e7a002a39cc73900151cd639a800a8e631cc4005472b8e56002a39bc1ff0ac61cda8b0c04907650d561c2835486af0e141ab44c18a421302245c5230915123e291848e891b148c24644318a4a10c21fec39507f910061ca840087f70e541fd445d872e11728afc51f0a6114b628f852c8a5f147c29751578412455a0c6c527031905262938148a0cf0e64833513b873e44ea8aec1f50a6543ee1ce90fa88e3189423850db873a436a862c567218942961c290a4a1d70e74875506b8a2641aa1d8c049076110fe295843e849f082412742538412094a128c20904a1135e29384d6875f0e641d74411873a1042205c39d081510261ce84088ca3082c3284469873e11a2114c2070451089610382248457081c11542558412095280ac20920290afe10582be8587082c161446b873e11aa111c20704450f4e1cd83d2895b14a425644ab8a5212aa254c52909510b1e10582c68583082c16042c584160b1212bc20904ad0f461cd83d0879b0e6c1e643cf87360f3a206c39d0819103e1ce840e88df0e7c23744a58a521292253c529094d137e29384de89b7149c26d44d98a4e136226ec52709b93fd61ce8ff4a2670e7c89945fb841217ea84cc52921311cce1058732a0f3011c83c45d1840e17428adc049076d45660b78fa990321d8642787609e773cec2428f40844f16541134ec99d923ea2766c03b07551d6e09e875b07551e164278784900b207c40247af909e1eba421c185036118d631a83ab0fa2210a763cec71d99455e148809104a5455687b8782a2a7029c83a51518eb2210a0c6c18d0291039e07380e3004d0eae1c883aa803b154400e90ec9dff3bfc23e84791ded3bfe77f848520753e6635785130dcd11b61cf846c9d93)) (q (ReplayFast.packedGroup 6 0x1c8c9a1852ea68b0f542585343a2e2181a9a0c035042d4cfe30d811b05f20b12970c56d25c14cf64268822a2a301442c083bca13b183c8a8909ca6771fe439a53398a520f9c258533783e61c848af9335a28619f2999c15503e61c74998d15922bd4cbe19f9092a567150c959532d8aee4582995c41707594ca61d691ad25c14c9e30d82c4a64b005c06153238a52149c238532188420eb28a8d1510c6d475606d91d4a63f07bc98ed31722bd4c6e089860f0e714c66391915d262f45c4304531580ae010485f53138a52149c08e846a88e30e7c23853118b661022987c6bb031e0d9a986c51f09f218ac29891430cf14c2e13587c8a61309746fe4dcb9b960b6c16e8dc69b97372c1788dd8a60f16241e8530585da099c10b44d78d5e135a981c5b50bbd4c062d9840ca5ff16fc20752fd851e43b2978c5170a3a1abc97886e4a5f7021420e80aca5f314540c3851ca5ef145428e92f5830e137a979c4b70cc612c2978c725096d4a7e35f929e862302142d483109d2316ac1328e90a5df0c5c11452ed8d621b92188c41d06214bae21183a8a5d31c3c38492e78c8a1b92922c66f24894b962a2854308660f44971c01708194b8601e8216a0fb02142d4841d20fa0c4210fc035005e36f2102c11505a6081410f8216a44b0be491252df803e032a96ec61925b7131489d52d9803e031a10fc7a50ef10876100821d043e1ce296bc10b01914b5637185750c9d4b4e20a85a90ba54b460048204a59f107c42352cd8a8a155432352cb84f6031a964c72b0ead4b1e13d85dea58b005c06352c38a9e151c2d0528f807e4a3a960c011003e0312857c47d0c1e42ba95fc011003e042c06247a786961e9a95ec05725514aee30c9128a573155412b52b78d26166a95ac7dd0ee94ace2a685e28ee31ebc3b852b18a9a176a957c5750c8e15542ed52ad82360b1a955c105255301041f88078a54f42440b752a5a4d21e6442b52a38b6643aa950c5750dc6191a94fc1930a3919262aa8648a53b003400c814aa53715342bd90eb085a0ef294cc08301594a5e2df809904ad4a5600883b2a5271534206518da31a1eca115c59500c608aa948c5b321b54a3e03c928d802e0312945c5710b3d4a2626290daa50f02140585285892212c2833c57920cd4a0e3d9876502dd4a063be882f0c6549fe1f483aea4fb1864323527b87da49e62b983aea4ef049c31282c6a4eb16cc2ed47458e8a02b23d3c003000a080c3d38204904f17bc14487a3104d1d163a2877aa4e706bc71e5271892244ba937c49107c616241e9526d8ae64582935c619227549a62f7860688cb1194256461f8c46187a369c6a70da5476606d91d8a4cf01bc714526582aa1c84931c1f302de1d8440c853481bb037406f8026a4c305e43538354a4bf1c74273915ea4bb07d429a525b8cba056c18a525982aa19542455257855618a418152558ada0eaa929c8191036213441b867d0dfe1802410c7b5104149462f68606a497195c19b8676a203492c8808b7aa0a70cdc829524f866e054c926c6570629492e8808cb90b9631ea924c6552482214c40e88050a6a491e0de848aa48b0594256524383e605ca920c6550cf12cc60a981551661414e0a991b6a06b06040d841259d16216c81a842320a50486092812103cd48fe8278ea3082e410a91ec5c90b8a2e1291dca210b8a287291cc5c9153d48de7d4816aa0cb06dc74c818304a90fae832904080870fac021523587e6168a919c4fd09fe13dc57c5231942a13ec4f951b78e4244860f991b689db1a942769120a45f06140f3522d830a0d9a8f6c06f23d948360ad920ca4570234914c5b504a5466e354919aa44f061489652258c3619322d2c1ed0e36029452345a38b46150c2d251058e3613e48f0476d83da1d4c3b69104a4471c8c27d91e0a18f431c910d07101f1487e0fa91a9a35203ea90ec7710ec205aa90dc1ef218d486635286d2a42f010403c521582ba0c82852c2ad214945268a49120a42705942555211a2921b420e6c23b0399458e38e9162a41f06140da520d8cba0c4a903d20702e5482e0ad865d104948263b6819ea40f1d843b851758b8e45d2902c76f0da1480e3c28236a4031d243e951ff8d72092c1b351fd8082444401351fba0563bc42429016a3f3444403b4043808641fa8fbc59107a547d62a285550c9947ce4018818a3e31ab412a51ef8ae219328e4d0712391301e4048816980707c45ffc06d01f52fa68d683aa948f17148e547ff8ffe205429a40bb817643e24e6cc03148e27325c7c5ef21ba2cae3cc8606939b2fa460389cd18052b360c08183004d273639189cd03f647bc566810b054a0a9c5c78b2b0bde1724303883b103a457c27084e517fd47be39184ff22be206c41b82a5054e2e3c59585ef0b92181a523c1f3148d47b60a98172a3d7061c0db51e99f3206d48f3c619225d46ee3a887728fe320243f84bfd80e245a25fac1851d35273660191bb088e112c15480eb0bfa2fa45958c0717ea17244e680a70e4607d48ae8819102e206c40187ed0ea220dc21480f90c0e0fdc0e486ff087e0ee41e0848d17f9479629a8fa902e946ee15091ba8e7f05fc354873ea3c71c2438786e8a3772e3c6018c070e4627348e291bb22b947868e2915ca3bf04740a551dd8cce1c5a8edc3f923b317cc21751d78d6a0d9430fc61f0e2d) (ReplayFast.packedGroup 6 0x51860ed83248197003400b80caa8630594a188328a8bf01143eb80ca91d70cdc475545d8e32516e27e915ea8b316e4128545782aa1954a1bc33d286d23ae38c88eaa8ab171c2e48bea91d707ac099862b289923a647588e90abd496e10d925aa6631c7499854538b0a167a939c11b24e551462308626a89f153c2aa85fea89b054c32b92a6a8970c94191816121d94e6e1b1939b06c94f5638e81310a024f520cfc507033d51261ee84aca23705e41b6911aa66307cc09a84f92661511e7d4915ea88b061415b8364a887081c1058322a883450c33d53d583d6457c40c88170ec21da49ea816ea87f1c4438586e4a87b16142ce537b8b5e177a2fcc5f926f550ee27d81330a5e4b267d4816ca04340849649018a87340347fc84231cf550de09a862f254d50d60228146a8670e7c1cd84a4a863082c1cf86250abd228e45088a30abd23fe47e88ff0abd50be0d380caa85b0bbc7b7542b85ba3cd28acc1f3026645648a054298d5205fc2604175826a05d2a13c1350e3e05d63178174a84b4eb45048a15026e27ca75cc5e5095519fe75b8eb9082a3afa33dc67f0de219eaa11c71d283d50863188137090d507e27e852c96b713dc27c8b5aa6d74dac297541d884a3a3aa02c4ab280a1292a0dc09104a51fc68d387f123b5506626f81db09594e2e0a9938aa82f04d40998aba8edf07cc0a9940c8da318ac3168a40833f1b443b7819ea82b18c44e646d58a0618c436a54138a264642953d2a70cf1504639083790b9618b427e86d4a81f1c8429a540da2b214baa05c165065150260ad848a9597502ca048acaa81704c40998bf2a81304d457a53c38f5a493a9d6d3c3275a2a929e1c13102662c829b5d0f326d5372e6e593c2a80f1c7427c915ea6ff07dc9bf4e7982a60cdc73c8f508c031c7c300540582be11baa01c1532241500615b912ca7f702a427f93faa7ff076c19453fd82a64e429fdc1ef22ff0dc48bf518d8e4246329fcc655091946360f9918ca7ef1c8c29a53f582a605ba9f9c7230a594fc63d78314a31b463492753ef807a0eb29f6d08b02cd4fae38a871306520d640f350918cae0cdc33e4f2f96da13f45a74e7f878217fa73cd09102e539de7978e7f1cee105473c53e98b020efa9f3c415108d4f960c7818908dd4f8e39093e182e6424433c53df82ca0c9a9eec01900f103d683880f4829f053c92d53db824211ba9ecc69f0b454f5e098816a9b97372c6ea82d91c0d4b9e388870b25cd05d633f88530eca05c60ba81bd02e14f560e1819ea7a70bc42429328a7a300041d449d393a64f444bb833112f14f4619b833d1381274e4e989cd065e26229e7c05f04514f3685d83289ec33d6472984171ec14f2e63685c718e14f26390933498a3171c2e48c508f2f1e5c41e40b381663d847ac84131ee14f1e03190eca78b107c72453c39b9637929e0c62d24814d563169354a77f195c98643d380c212641e953bd8e3218b433c53bb8e424ee60f98534a64b003499253b7805a377a9dacb2d0b8a2c7a9d9c13502dd4ec608d82c2a75f2c845b6862d16d54cd699a8534a75b04d45574f5f8d2e12da7a8c6570cf902ce0598f5708323d42059c415083e3d7a057c0b3000602ba9d5c2f503610f961f28059260d4ea61f9807ea74f450c29a533da67a19f2300c6010cfa213441a53a5906e180214dc29b0bfd3a0e74184151d01392e7258f51083a3922725c423082a392a964c4171d0d415604680c6827b4b2409e504b8c6218bc5c24eaba096415420b8eaaa74707dc0d853a1886a43aa9cfc155224102c602c83d0801304f400480b0a73b005c129539b812a094a9ccc5470a860c5c9778019058d1bb610386eca13b11f484e42058c2608128f2c1f323c946ae0f891aaa23307b488c509b8aca426a9abc08326ad42be17790aea61b1c6498652a58bde4a928f6c1f123d921661b98858a71316149c4537983ea4de2994c56d26514db6274936ca65700dc995530b83fe4c2a990c03726414b4e2b292d2a3b7036c8ed51a782fe469a8d0c37d234114c628f8530a1bb0e2486e4f158ada3c52930c2652731087e01e821e88cb199c232522b86ea49823e4c1ff0f9109e613c922aa0d7149c8354f15807a0ea2756cf1d1d5a121478a536788fa4d9a9ccc0830b5609129cbc4c5081d484e3379212a72b16142c38716a727186c17b864ca5fb162c97e53918cae0c4a9c7c01f002204240d680c4a71b061c26d538b80e60ccc92153898b5e15bc2af538780ba079a9c2d3851db20b4c75e538585d60b5479a538385ea06d29c0c61f05894dfe29580e103cd0bce15682f2a6fb16fc04c8513081d4dee2fa855ea6f30354910915ca6ef171c38d86068863035c2f68430a65300f49945375811a09529b9c4e522b94dc603689a0a6df07e41c753198bda4c629b6c17b26d707bc0d053698e4249029b3c03905e242723ffc72103e61ffc92c536585be35e2885c08d051e093a409c1ff0f92442c40947dd8fba1dfa9b1c057007e42f29b0c31705860064977535f85ea42129aec11b26b701140a553598d2e44d2839c1f520e54d5e130819b01614d563178caaa6a71f541885351808244dc0a54d4985da352296ac61b05f24b52900d2010751115e39584570a814d3e29484b0a69b0fc48b6534b81ae487a03ec04100ae01f29a4c11b0589352616d8d48a68f))) (q (q (ReplayFast.packedGroup 6 0x1f5aa95c5870cce157aa94c5250a3e321aa93c28f278d000e29285210005549623f8da8aa47120c68755218b66157a2d6c0372a161f8c1d440878a4a148404385ad07fd547e2a685deaa0f5434a839512aa3b049c6a9551b89223662a8cc019028d4b2e39d8d6ea21f09a488747e7a0fa18c486247d9811e011496543fd83260322001c7d90e5a1f9c3e583fd00060ea2a85c5250a42542aa89c5210a3e544a8b2c47907564594a8bc5210a46183c22c5515811e009aa88c5210a4611e43079511108d544e362850aaa23459422c550f8e5a0eeaa86c5250a4216a41fd550b810a0ff21d3c03b08f60e9c8b295098a42148c089845aaa0f1f544055505823a009a8f9c04f077512369fb91f3091904fe06d813eaa07086c7a882350f0e2152a80c6390c7e17e2997c6650e2d4bfe0f8806d265d4b6604c92fe947b004496c49c3947a01b44e154ff80e601c44bb54fd8cd612aa2d0c54d0a8a1682a7dc61f0581505631594148c3b188430e8716a9f311d47a94f6788f23d9a532c58b0451275e532806d13ad53de30b86150e2d53d60f6837d01460682908c71d09f218c435392110a5945ae06d916a8e1b1c340ec838e9ad335a40f354f38ade166a330c13302de4334245465f8cc2197c2af54798bae51e2a78c729068a4dbaa77c6550cf94fe60aa93f8a9db45dc86f54e98b2e53a2a75c72324b953a62cc80cc8f331c7c06a90df0f324372a73c71f24ba206440d884d106e19d437f8608a9cb008420754e3841a09caa70c6630955119e23384dea9bf17bc06a8bfc8b23164438b54d781b6535aa6ed3950b35536e103829ea9b317ec14f54d78bde181c3cc828ca9ab1c7c30454d38476532a09fc5f323b204fc14654d18a9e166aa67c1dd036941fe024907e881316ec20454cd8cf6214c40e93baa79b05949099099278e4f32a65d1d523b204fe3e387a0827304fc0028138a99315bc2a685b1220e1672a63c27726054c7e391931ea56f044c0888fde8b0b161495b54bfa5f24e8c28e54bd890a2fa29b3c56b26cd42be2b190aea11b138c846429b8b720a6aa55c1af2955525e2e09496a7fb0cdc9fe51a38be6468aa09c6af28254f7e33793dea78f16549e353a18b6e4e82232c15f08c9115e1cb8456904f0e244134b8f87122e3aa36d49327ed3a868208ea1082e4132964c1f325913a1e7228e86a86351b413e4b11965e086c5884e45a86209b413182691c8950c6a188e4704be3992a18c26b297d3c96a1890989cdf16142ff4e698782484a726c50b101b20343e644f389e613fc64e4e499c9239a479282611c9a11e472a4e6984ce096c73484791cdd52b672182611e1d3926724825b04ce399a980d3011c8d3aee75d94ad1d813aee23c84851d7546768ce94bc8c03195c30053438e464d0c9f9546b854e51aa2c7c58f0449527e15b91468537163c14d546ba8d61c44385949f0c821b92a4fd49f0b4553161338e6ca93f5314a358f8d25ce50f27c6c3ef293d37c66f88f3f298e378a6f8cf8d298e08b46f84f8d9c2a08bc7c654c7846608c478d54c5a8d61c44385858521ce1b92a5fc26504da3c826dbd4bf1b6d530e41c8dfaa98308bc727519da33a3c9c1328e4ea97f09941358dd6a97b3f14751825d1ed951aea3594a4a977163421c85fea81b07cca064e499e4609847244e5784ce096c72b4f2d9d0a3d2412e8fb69e4b3cb479184791e494c067a184171e8906360c69300a8d711049bd82a528d546b60fd912a9f1f08cc1178f8e9e3b08c478e4be9a5c215b401e8be89dcb3b7c77684791dc904ee089847b02753c5697091ad1e2952e6182948705fd52de1828317060552d623c8634a967163c87654b18b1e0a5c87654af806218d2804c5d925cd3fde7fb848508f640227fbcfff08fa3fdaa56c47b1ed152ae0229080a5bf004496f54a98c1e18daa53cf531d6e11f47ad536b89fe07bc9b554a58b0a528e2b7859ea943051c1814f8b9c223cf41178f8aa63b1c8c98e486b843621aa6dbcdb704be36d2984cdc32612378a8cec25f2339527e385871328e152767ac8fc104b64062a4dc25b20514166821906308f24162a4cc03b090a18d2093c625024d374601c8dd0a92f159487f54958b7217faa49c723262d52462748c68a89b04cc0f591b9866e51327ddc72303e646e2743ce871f7609747a6548f824211aa780c23b23a93be678084791df1523632b830ea9174fcca44d1710c09521e08d8146a90b0c54a3e8288a9071c8c8dc54718c821a8273fc2c706051eae2c68e7e85e71eac17953698e424e9c9b450378b6e10d42044e8b8e2a16e412b94710122079a0e1d39103860d5242dc1f529050496745812510b610942109036a907029427f917c8c17141c30550c18e3243029eac33d27a952062e286d2a8ff0f04256547d8f3e1ec2623c37b188d51ee2d785daa8f317642af546190821b3207ac0f522bd4cd639086552669049e093846ea7d30adca30836480a301449f44079807e01e29e4c1f5279151de1e58064818b004c01080c487870f0c032528d801a4a32a3ac1d5064d51ce0a081b0a8331c443899418a75706149d58364a8e30254a3653e383e64f8aa37c1530569037e06f8064a8db16e412b546b8a8651aaa19c62f0da22a3275cd4331d7151ae2a285fea8d316dc2065467811602240f354658b72094aa31c09503cd) (ReplayFast.packedGroup 6 0x9e4516823b14ba0a2411c81fb116622d46808e9b228e077c89586b10e4e0d1c15e831b0e2e4e2438a86e49a03056c4fe8a4106ee2a2412c828915162a3432594330b8e40bc959910c851307ec3948d01054a29041448a8d054e2854106815b13fa0ddc13c823903f628b411d8a5d1d36451c895818906860b0c527854f04360894789428985122a0a369c71b29010a2654486d30512464a369c5c70e3629040ad89fd06f61e3c13c82390da6486452e930f150929e6394879783f60e3a144c5ef10c220dc9bb427995060a945168a890bde09e4546871b0f1e0a240fd815b13fa0df42e38797071e1ca45438a8b03de180c41d881d0a611e5e1a08a41041a09ba13cc2a5051207ec13c834322551c5638a912a84f32a2c54482a7142a0a2451685ef0e3e056c4fe81fb22560d045208377041a09e4137c26f0f2e180a144ca8914f22a341538a150e4e293c0fd8f991a022904196820d225a45d437f919304360a248aa8234a25b1c9c0fd8d0114820a9c15582ad14ba1ac489691472256077c04a82a528ca48a438b86850dc945d653c8a8d1f32293c39381fb1a022904196917523270a9451651758bde086caba82889f332a2c53c8a8d0e3e293c32b8727054a28b42f7821b066a521414481cb0f3a43dc413884d10621a8c33b86030c5217043724a7994f22a0e1538a148f1f056c3c789fc94f32a242e3871b149e0a94516821b0bde2cac14448518e5234023c7c50914d9056e0ad8a888da30894111854d2739056e3688a8b29e229040ad8a8d14da1e3c2e282a1142a17841bc820d1e9920f606d8b8e8f6b0de48ba470d8e524dba368c15b151a29e450a86d114ba0dcc42882a512fe2a24543917509fa29b2368c85114f228540ad8a8d0da22a0c9b78a890b8e1c1ca228a4f20da0aac91681f90e1a0a44917833502a218149c887b51079359ea44915c95071b4453c8a151512056c54685c70682293c19587190c0a20d44268f508da329e450a815b151a29041bc86d10ce6192c1068f4e83870dbc0e14a7985422146536878f945a056c5468a890e361714934883b103a507c54342878e5255120adc1f902b62904143897f054e0a9450a8a2d151221442f78a6d0b921e3c52e8d6709c22a1c39193470c0e06fc8c988308f1f17bc106836b04de1e3c3c890f70f6e20cc12381c506ae1bbc301428783f21c9c07787d9150a44ac5448f99145a2a0c2f78a4f06860a1c5458a790e3e29b430490ef23b53e66536815b14820a8450a820d03f2029c2e48f9914ba2fd46b3823909c209c4543879503ea447e391911e9f3308341b582730f2220cc30247d9830e504c28990e3036a1f640db4a8383f22a240778727145a0aa410d80d50bde0a3453687a1103a2a0c54281870a26438c13d81b695072a249b98a8690a308e411d8bf514b90a1e54381f5151207e4895832b0e4e0d0c5459335150619bc0b2828721d2168a143ca8b150e14ac25b94e72ae20f043148a2d248a3e642fe80eb0c3a4f6a0adc1f922560cac1a094f1149e2a2c32b815b05422854544871f0cfa214441b860504f31724536415ba9e22a2c0fc912b0682293c516815b054e25fc3cc8a8882b70a1c516872703f244ac13c8a5d142a08ec1a08a4f043653c4545865706562a2438f85ef290a0a240a8815b21ee2a0c41885290c064eac7224287945a1c9c0fc912b04f2297450a823b0682293c10d94f11516195c195809d021625fc06a82870f3a1e843d78753062a06f407c53ab849e0244a3142798d622fd491393ab05ee09e43725575a8fa0c3aab9c4ff14d91d2e10d80d50bde215c3a580fa8e2b1c4438a870b272a439aab8c5ef1fef1c8c98b94ea9dcb3fdc772556f8a9a1554162944aaadb0ce419f89ccaad7049c92255698b66103a9f6d3ed03cd39b6729825b1cd9559e90282feaacb15bcab085daa00f3fe4803847b1dcd558e2e485cb195548f691e8b810b9632f2ab0c54d0a8a1672aafc5510a921672aaec5530a961672aadc5590a96176aa6dc20929b5556690993c727bd555e3328324aaab2b340d851818d264602aa9c7d107aa0eaa2e9c5ab0ba5554656f8c710a0231aaaa7c08f2171553634984b6aa97162c87355498ade17729aec97912f60ab44bb52258226117623e860f08b945f62bb927483870cc415686570d4e070c42493bc8f7707e40da41c38f5a1edc0e142f3855a48ac09b82f30f75359e91381851d324d740da48098cc61292400c809100134061a2838e992707dc05f81b692a707bc8be49518b120f322bcc5250a3e321c576895312a2148464686290dfa071c0e086f50266489434a8d670c32157c2bc8c930c822fb404083391a01359e291851f0a4a322c84c8c1b0666359a2bcc57906fa0dd45af8c3904964c3a912c5250a3e321c6488523191618a438081c103961bd4099954906560ccc6878c1b244a429aa8ac03f2a29552609992a69a0b35ec6b784811a09551e2ba85daaa8b0d0c9b75543831e1aec1b255419b4e11ec6c6553f8cc612bc87452058a96157432345798a0e481430543af8af20ebaa9ec5710c8d54861ce85752a4154eea918da8aa73361c23c847f1b4213146d451c3a1ee470aa72d4e50abd54de0209080aa6b078425655338d5e137a8cfc18f233d54c635986b70abd54be2488d08a2cb15a48b2552d802600940a347d7801e)) (q (ReplayFast.packedGroup 6 0x44e6391921e897b07d48e54015802a0fbc25e511f843637a2717c65d1c5d434e067843ea0471c8c81150518dc6178a81cc1d5071d408e06b91a89b6f36dc9844fa98cca0c9a7aec5ef263d3aae1f784429d4b1c3c3734e9d9d563a7481c841d1d293a86390852c9d2f1c7c8c94e579cae52b2747c1f50b02029c8e44e2f889e50224b5c72323c125860fc81852705256e19a93c892773ea4298493790b602941709046923f07cca2e491b86ea453a489d461102d2446196925a92071ac437348ffa23e20ea070c0e1087d23be20b902291c307c4036874a917f02949bc48bb8cca1a8244bc1df0e2d224e1358f4891071994191487f830a0d8222fc5230a42117a005c00b0fd60ffa43cc2ed05d63c222abd23f0aae40cc20e8e8e8ab73a842ad903308363a3a3b9cfcd05b6403a2abc4150aad00563b9810d00291dce89c80148def3d7420b8e4e8ab7104c2108e968aaf108c74b45518b5210542e745499f3608bc7aa4015802a12f62a485510b3d0e7e16d8634873b38a471784151c6d0e66752841720a1008e38787070d4100763929470802b00540118399054e225c4ad891f2abe007439488bf00da37bc10d893b068619941cdd475071d0e6600a8023054e0e641ce839f11260e6c2ab86f50dee1c6c4ad896b1236035445d8c0300da24dc3a88e331c5e1dcc0bb84bd2a0a25822abc3991126256c48d85ef01aa182441d8753180622ea1cdc1f111750e6600a80230e460e64a75853503e60a9c43c43998e460054011881b0ea220dc30486050bce17bc2f6839908820a8c489439987320e6c1ce8447274a10fc4888883019e170c2e281f501f241f421190328047256c47785490aae177c481855b073215441ce88e10bde008c08588ff024a1c8c2709316804723842a485571206156c2a8887f2ae223fa00ac259002a52048ce80230aae256c1294015804600548694eff9dfe4114784847b20b554ce38786e4aa0b0e741cf9532a9db07d407c549f83ea4886910915e839b0dcc0e6495b854a256aa40c5490aae177aa31ced51db5503ea0781b0a2d31c7c06b85ed22d1511618f822892b74e94223493787360e7c0a98155126e49144ad54338b82181aa0fc1d3071d4c5e98b852ca81f0614163540b83f244aa9edc71f25fd4f562f69482a74b17f41cd839d01d610fa816c1db03aa06d27e3c1d7053d3ee682b904108f24182794cf29205a3ee412f8f4a9e533f1c7948f709f8f096c1348fc6a73b1a4c8f7506981d641a29c1c36706c21c1c9c1936ea7230bb479a416186861994192832303c60584a588716a64306040a081b4a60b188423452e58b8a4d1a7b0c1f3218220849fe4e4b9c963d8296dc50715c54b462ba85de9d633ac41768eda9d634b4476082d71d614b4616a82ef1e6d4ade38b84cf0155477637086db0e2d146628c812492a705e427f83710152254a578c4e509fe13dc57851638a0207bc8b151758b5e16c438b512786f64f52792c3c50cde3c9276ccf091d7a0b6c76c4fe385ce0b7c8154fe19596280c09b8a448c931514324463f8c7218fc2af4fdf8cc619bc1a34fdd8e4e4bb2783cf07090a418a7edc253049e16f41b240ad810a02b2101c34b25a2080a7e5c6e324e93eb637195469daf301c2964d4d82f645d23f0c4ff268d1ec62b0859c87b34fdc40c87e107b11d0e39194ec8b0307d4a07445d8f621b32204c40900e201cc4b94409933a01b450742658cde502a041c4c5024d01f603e842322360fbc7f0407d8846446c2128fe3083a3f7403e8ed701063e042c5859f0a8a4774799826b0f921de43c487f504ca103c9cb84b9256e11747ef4265883a108c88d8fdd002e02648768fad04fe4982100c5bb0996103a041c423223645b404140ab8c3a11ba041ce0104623f2c9ec8fe080fb01f40414093812610dc2054083a236108c7c08d4d084a3f8c20e8fdd0106132c05585a30d0e3f82055c4350885020e041911b084612dc7f04083884a108c88d8fe30a2a170439280830e1e1a0437240838846446c20e8fdd084a3f8c6a690370a2a1c9496d8fdf072e4b647d685ab0106099428b819304021c5c2dd86d90812103c7f38433002e158c3078fdb0b02112c2a080ef224e1d0c700802b01554b6e30e92da80fb446c211807d1c02168c211911b1e663f8434f82331f950ed69728433076a0034007929307a149a630c9219898a11ba8eec5710ae63f9a76ac2db05da0bc476a4edb9db60b641758fd89db73bcc1698eda8ee3054c3b893fca32707b405291ca834305e41ba81a0a2eb07bc2748533180e1302896c5450aaa193a88dc57324fd40be2b785da9f3311fc9904d018a524772545c61f058d2a16282911a9507151c2ed4a5d852a43b2527c56b260903f6020950481ef03dc0df80fc8987457c60384c282b7056c544478f8ea2206c29742798df20d520adca8704f225fc0ad89fd03da1e3c50a8a4f0a661c8c15091c51459293e0ad957313f91e3e543827912fe056c4fe878f14d922d61ee843e8f1f172438ac4ff1acd0af6118867c85131ac488b427995060a941448a8b04f208e40ad89fd145a08ec52e930f15122a1438f85ef057a1c54546878f06fa22ce2e392190f634e944304715951217bc1448a8b0e3e09e411c81fb0e4e527c35891472256293c15582f70656086c32b86e5061e17049d287b0857b) (ReplayFast.packedGroup 6 0x3c6c12d8f7c90e7083c103821b1f250da6107830b0bde03e4153820b041221cc1b4887f10ee24cc464893f11ca13d41be871b116521ce185854b0ab203e415385dd10e624fc472890d0b8e220a439c20f061617bc07c82a70712082c103826510e6241c45088e711f21c6c35385231136241432a8823109a0cfca77489b8416081c487485f8a96081c2a982091ef23c84116885f1f5d21ce2a5855901f20a9c2ee820f040e0824453894b0476226c7438f791e422424439489b81f20a9c105889a914f152c2ac80f9054e1774185820b0b8e220c44dc6cf104a0d04ab34883840e08247438f931e9a040c1178e228617152c2ac80f9054e1774107820912de2404185821b127221dc4a3823b06e63c844848e8710e708b4081887290ef082c103820906c60d8438793fe8617082c10382090616251c43f88d906fa0c8e7bc8f1304be3e4a185c20f040e082411d83731ef103e610788a701f2226cab8896e847b4714a7540f98646229c07c8895047a258c1b489472aba082c41288bd125601b419c836f1bfe21cc1568938847b07d410780d50a3e082c2a582070aa6167441288bd125601b419c823d1bd2220c10d8938847b24ac45e85530a96167410783890416009400990e70686372c49c8129028a054c90e823d02fe251a07cc8a7061603e445b820f0bde21dc0f992e5111522de27e888a81f3083c2f7871d01aa07d48e2915d2436497c2708607013a459c07c4607841e03542f7820904fa1704303883b0ea6300c45b889d122b07e48f5490f8686220a486c93f06e624ba485c20f06fa086c4644909840e08247bc822f1e4123ae2ae854b0ab2154c45148c5843643748aa8236818b031413e48a792d2229c46288df9252231e412955c918b082c104836f06f6251443f88d6914f224400d82070026229c44080771bd5220644888a70036004c44080771bb9229e03688b89103083c00d8013043608b4117893500ee21ce2a585531c12217e1a1859c8617083c13f82a8841f083c152830a90bb08c478c4825a9e22092425c1f100da408a412c20b068a54b417e4801900220944738377119520961b5836d11852006471892706e2231a367c6cf11c6249c1b9892c8d9f1b3c1b7837911cd1b3e483836b12950c86105820910fe504ca788287116e22bc45690a511550c2e1078321088d0c261a9830906162092305c4fb11e90c8e00d801300ed0c8607585fd29b50bce400885c84f3152c2ac85de847f01b40b8423d8416082443f420f923a083c3918918841f083c462823f114e087448581531232456448a420f841e237c11e8923054e2204453891704f2006c2a98013281601dc03690e71c4908f610e890b122e09e4475890d0aba082c2a586bf047a2424156864f1fb108f648b820f11be08f4462891d0e3609e4475890d0d4e0bcc367885f114e0a9c44081f1047e087448594f1274a2482179c5c5121d08f6475890d047e229c48b817903d608f43b4860b122908fe10e890b0666229a11ec84b043a242c4538279047a08fc484834512421c64925423f843a242c48b827911d624341798914847b083c46f88a7122e006c00982a7110201dc0368e08841f229c10e890b122e23ac48688730666083caae8917068a2a14484420f8416081c1048f391f923ebc1078f86843b08741a1955c843b082c103832306421c2481c42118e36171c367420f847e08f415882af0422083c10e4917914e23ac4868edb12120dac46f891d054e2204902832b04f2082c10381f100da518448582650686245c490865502aa1c7c9f0546191d6243476d890906d6237c00d8013054e01dc440806d240a09e41058307055a0d1c34a8e069db73b6c902c8eb121a082ca30890905fe0bf4a3a892306ea2314a789204a8eb502ca96546191d624341b6836f118a502c4914279841618a413c82cb05fe242213cc27912123b6e1a2955c9dab07c4036816a84f309e4475890d06d60bb416b88df054e2204105801b0026229c03b806d1bb12a1610688eb121a082c1a18eda84f32a144848279118a23ac486820b1daa0a9caae88df050e083476dc90b055a3cc276aca851212082c00d820700263b5416d8f7f045e01dc6ff4ed59102006c00988a700ee01b46ee4a8584f223143b5c54b0aa653c42ce4279aaba24543148edb121223ac48688a704f207ac542890e84f31d9c3db876b0f5e2424475890d02f2064c0128013114e051476a832b0686242c0a982ad04f20c4a76dc20b068a0bfa76ac20b040e220c180890b12120cbc15681311da523ae105820910fe231476a836103a60d8c383838f114e081c0ed870f0652242ca308923068a248447589149dab082c104887f118a15742a58909228e0d8449181d303ba077c1bd8ed528ea193c1058edb1e9d51d6009908ea8e33e547a7822f1c493b56462890906f6082c0128013114e05140988ed51d690da60c78368a8c3082c1049146a8bb0d049b7541f83d648ac28087bd103a471aa04c70f0e12507c1b253c9826604d45624f518e423d429d2c65702a61d843d7884d02de4ff433c92578252495a9c1ca450b8e292298fc6830d1e1c5a98bc1af10cb023c4325309a5560414850805500a642c291fc1d7299d4786018909a86d3082c10486bb06d103d60f784ff014a03d28e4c4df09b21abc28e51a9896e484a8a7c5690755)))) (q (q (q (ReplayFast.packedGroup 6 0x6e061801b0ce6557200dc02101f21c9c0fc87d901b2006c0f888c100420a1c456401b804203e439381f90fb2036400d820900260564143815700ee22b4169834b00da375a0acc20f01aa0e24105820712ca24f4290817f04ca257c46081552376300a0abc02101f21c9c0fc87d901b2083c06a940b0656082c00d8013050e01dc456806d01f637643a782eb0ec205c206cc015041e03542ae85530a961564a7280f90042502c19582ad01b20ab41078389041607f410382090436437469b8f771e223e0c3ce87a1048609041a6821504260e543d781d1061e05640ab865b0cb21ce206cc20f01aa03e4010940b065606f410d90dd28fa0ad2061c20f110a035449580f90042502c195821d01862492062c7230979030e86e879d0f5e083c10d80ef0036004c03b88ab01860d2ca3740c3841e081c104821b00da379a010c20b041203e48a3820f0712081c1b4802101b2030c15380c5128a235c448834d069607b41b6821b01aa24a469b882512ce1dc445c40c5818a0084141851f054e030c06c83690416082407c9147041e0e244a388d9112a0d341a5836d01aa24ac412896d0ee222f2062c0c50e46083c2f78021050603642e09347047a0a14466819b239508f60108283054e083c2f785c1268e138413d872309fe1394303887a818708f406c820b041203e48a3894511ae24d41b680c3125108f606c80210416082407c9147050208f44a3893906da24ac061c341018508f63918021041e0a9c10e823d110d0a0610582071192236444d82a704ca1c8c44e88db10f64bfc46940d98042087406c82810416082407c9147125e23240bc82a7110e24e4391885b12610a0601080d90416082407c9147041e0a041538889210e251a140c20f0416081c1858f7f055a0a042f788c712550a06105820706163dfc156836906a60d44107802101b20a0c28f8389055e0a3414087a10f3e07441868704855f008406c8283041e035406285c1050a0a9c43d87e111290a16153888a818b0314010428383ea07bc153887a85031c84391896d104a24aa06cc021043a24d41b4820f0416082407c9147128a090446b82810506090c43a82590d7e006c103801304f6086c7bf8f131f260ac415782ad01b242f46f540d98ace083c10d81fd005e085c3bc877b0e56150485980d9009e17c432d85cd21ba1e8c2c14283841e081c10d8e588503253405282a7112100861b487a711fa008428f88c303de082c10480f9228e239c0bc820f071220041a5834f104a2284482872101860cac1a088e50cae4e943b882851045030e07c820b28ea0bf2010c7a711fa147c46181ef0416082407c914711ce05e41b4820f0712081c0108f131e620a0c14089010e460c2410e88e480431e9c47e88c303de03e41078021018607ec480912b0bde1c8c195860b10d61e8414681c90aba152c2ac855311ea4564451486b903a217e0f7853280431e9c47e88c303de0084061c20f10ee082c103826511f2226c4508905045a08bc39090928043004c01080c310fa230c1038e59014a23b23d3c3690416082407c9147041e08ec4a2885f0416082407c91470a96154c10687a7124d217e42f820f04760084009886b0216030a435c20b041203e48a388cb1c8e02a44a0485f8416082407c9147041e08ec400825b104a2524390885f11123a3c4a0485f8416082407c9147104a252410791ad06560d04a81892e8d9f1abc88b436986d2082c10480f9228e217c15386cf128a235c435836d11bd21ae103820911023de242fc20b041203e48a3820f04fe081c154890103f617bc895886b10023de442f887784362392435c32b041e20941a088a1120a21dc47246cf8416082407c9147041e0a9c3678947111217bc391911521ee20c4a1980c48d9f006c0098077041e152c1038553041221ac6f38dd71bee086c1168df50b3a0d0c41286ce90d7083c105854b040e154c10489090b3a209444d86cf04363ddc156888500da22aa367c8c906da2492062c2a7041203121b4c20b041203e48a38369128a0964105820901f2451c1078021002621ac06188891c8a1b3c4a3486b84b2082c10480f9228e083c0fd894722561c8c4598801104a0d04457894910d624ba459c20f040e08244598f7886d30824103836906e23de410788b384360824790854b0aa6083442f88a7924a1e9e412859c86d30da412c820b041203e48a3820f11b217bc3d38801104a46b41a0889d11b60cac46488778436054c32b94848f4f083c10382091ef2086c42f88c886d30964105820901f2451c10780210026030c1b488d710f61e9c400882511b63a3c46648738412531479547a78412399405388cc8d9f17bc3918b2b22290da610483711cca028c054888a8617086c10742058c261e9c10240f9841e082c01282070412004c07c82a706d20c2c483821b0d9e21fc46188c711d6238c1bd8131028a3b12367c0f9054e0c2c10783690436082c10388e7118e1b3c4718323855a3dfa185c3690616152c2ac80f9054e1774107820704120c8c2e38883043621da191c32306d2152c2ac80f9054e177410782070412252c10d823b1ef23df41348f0e86470da42a5855901f20a9c2ee820f040e082410d832306d203e4153854b0ab2177418588730416082443f88dd06ee231c49648738416082443f8307040e171c439890b10ef) (ReplayFast.packedGroup 6 0x3484440847907ae52ba0ecc52b11320762295c1d90a56111c0ef863507d2362231ac52919b634b4017822f1a7a162c8738daf021633dc31a877f0fa2495423c84851b464c4c6884635848235e2294c3d503bd149e6638cd1007a18d20f2c5470b39078e694931319fd077e295844283b307940f181d903be149c1ea85288a4f07640f181e503be149c294d34f1ad1149e0ec81e3114621d40f2852903be149c6b483e71abe21dc6b691350ce62232451cd1b199a07940f1852903b2077c6b484b31a064c4c6b1802f10ea19cc34983e3076235b46b08d5f0c1e0f5ca5a48a187de1a8244ecce319ae11e4668488da932183430784691ac5221e1f785a28c6b21d4668863519c521d643a8571111a1a54443939326b2355243ac8751b5e223444cc69f226921d64468529113221d46bc489985da223429488751a59223644688991ada356c1768d1a9137007c12a4899911a07940f181d903be21dc6b44887911a221c16b82d31a6a346c34a91351a59221e1558899110e347244cc88d1ab60b2444ac695112315c4447d1ef0a9e1672446c88d10ee4d94696488d911a34d41718d1c911b0b9c16f8d7e9117097c2e94889821a4ea2443cd491afe0b4c6ac48858b16167a102c34b0409220e147827505510f8e294852b07c62542440c60f0c2234a49918d1890fb0034a8c487b8c1a183c30891331aa121de349913490eb1a7c259486b90d613e42718c7890e70554931486b98e2139c634485b90b613eca48485b95c2138c56f484f8aaa151c2ef4825801a4b12411ce571ef2396412e8f129003469c403881528450c961a0940927d20c9438390388fc31ca481c95568f730d148d647a7801e43d23d1c03f23f118ee321863b055d1e7e9e392128ee3046c17c814a8edb18442b186c70b5618dc41f87890f4a080a3b5d30f058d16462c8815f094d1cfe0c786bb261e0d943038733233d1c1612386fb237d1bb605190c68c131c8c30446e989fe22fa32fc76929e9196e2b8864e8cb301849c3463f8b32165c157460b814a1db2303c0990b7e094a2fcd291081e16ec37445f79e9e0b7479845f183f21c9c0c3906b0a2647a22f2c0e9004d17360bd81ef098516b60fa91228b23129490986670585163695a83bc8b0b154c2c5858900ca009a2c1c6af0dc9157e27e92e48abb45bca6a45598b1a1642227c65509c6113c923853085e70bcc7174015802a18fa2a0c01528f103f600a80fc89e70054a8a44bd802a54c2233c0152a550f0e00a95548177005405d43b5802a2b321b4c01529d10d4e00a865e86a300548d2434f802a54021a6c0150bf10c8e00a938881bb005406e4321802a17da187c01523f90c3600a86ec861700544274309802a442217ec01521f106ee00a81ba819b005406642b5802a41ba158c0150bc9009e00a8026855f00542af428d883a108c7cb42858e36291a141c65712b505863948160850307cc3a14279882e16b2121c5710b09090601a8a4e847b15a47cc418b8316119a107c3db0769039e00a827f041e039a10ec1eb287505d619e817483fb0cfca1341258e42492207cc50509e503660f590c081870604a39402581d20f0a010c25f1bf5006e012801b041e081c1048021018608ec10d8f788187008406182a7004a006c107820b040e086c7bf82ad118e238a010c02101f2030c15380250036083c2a585530412239411d8f21041a229a061c0d90042009400d820f0416081c3b5892b043a030c49c40d98042036407cc2872ab9036607c8021041e03640fc87270fb20094092893312621cfc49a4125802a15742a9854b004203e40fc87270fb21564a7280d90ed6083c06a80f90042006c09290dd0f421e6c3cc87530f7227346018320824b009400d820f0416081c06140d9804a008407c81f90e4e1f6444786a9112a006c107820b040e1dac06c8885110e030e10d8322804b030c105820901f2451c4a389410036152c2ac82a711ce177c2e488828037006c085801503fa082c10480f9228e0094473823d069623b42ac854b0bbe008400d81f7041e15742a98013024a138428983b311ea539447d87f111e2110447483a31cce3f0420e8fbc847b07f401288ed0ab2152c2ef820b041203e48a388e70042006c0fb820f0aba154c009823d024a138428983b311ea23ec3f888f1088223a41d18fe500fa39ca11ec10b003500960fe801b041e152c2ac80250476177c08582091c8a21ca012c02503fa006c105820901f2451c2a585590bbe25042e4810b10e6096c1308e52804b006c085894f03fa008400d81f701f21574012854b0ab2004c13c81250a2611bc1d981fd0042082407c85531202255ca0590e71c9104960dc81b71fea04948ad86ea83fb0a9c00d41598a26324a0abc32b2815006e00d80c3841e082c10480f9228e222406a8947018624bc86e87a10ea6300c45740c38042082c10480f9228e081c1328287128625249ed88ae8037231c07c802128160cac39381f90fb2083c1c4820b040e030c00d889512c60354290817f02ae24e4132895d117a05540f8806d240d055e107820b040e154c0ab401b81f20084a05872703f21f64061820f0416081c2a9801b111e1aa406c888702af0ab410d8f1105da439c7c240d9804203e439381f90fb2223c290820f0bde502c19583890416081c1328287111a226432a871f2679)) (q (ReplayFast.packedGroup 6 0x2e1ca800a9db31c6c22e493789fe24da766c71f24a519860aa86609d8b1c7c8b94e9f9e4a484a747c36f24213a1e33793cc914f16bc4534e858a062c0a741cdf71cce2bca739c2eb05da3bb2738d041208a120c77b49df88ee277c81f4e6d8a9a005c8764351a8860d42735ce0b08463852733c5050a12329a15dc2bb06c1399680f9029082a405a16cd3851de23d2416c8fd49caf2b0406d8aec9c631bac2c1851689530ac42544def89fa37ba6dfce311b7e10546e14e318846105c7184e49812a095a4b7d04912de40f44734df7a46637da6fec121015537deaa884f909f62ba26f7c71d229a508a489c71d1226457a6f5c2ab245525b64b6852a9bd31b5c295440b812e102a6f3cb5b16cd02ee0b180ba9baf2ccc10d8b129b971c843179441228136be45591ee9b471abc2954d89944213f45084d5f8436357c9274d7f83d6462a6bcc1410286009a6b6cddd1e2a38626b4cd69046608c47894d699bba08b46f54d639f12382a6b0c233045a37ba6afd47d22d5356e26585148f3f1e7c1324b5b96b63cba45fc3b5117d35662368efe9aab0d7409182c69aa315d432342619e5a0984735825b1c9d098613082671e4d25264a481e69a6b15d469a4d49a81e0c0a69ec8c90c7534de519821b14a52bc610d916a89df216c63b8c6b09de2b8a42dcaf110b534d645586468bc715542f14d2d803600543724d1b9bc6346c6fe4d299f5e3ce412f8ff0896b46a425a4d259a4a375c1318ddc9a4b097c1348df69a433a1c736826104ce3caa48bce4f122e3a1268ec5430a9e191a68dc25b1c453466a4d8fc499af0ac415a8cd69a233ecc12d8ff09a0716f41284d018b7a14aa67fce3704663db2487d029121e3db267bce83083a39c2671c5170b06147266dc8770449335e2c3867099a3188c17f47f19966324462287f1178d33360f88996998f054c941924e9987025412a46b58d721ad431f4cb98ade177a656c89d21cd19f638f867c994b1c8438c8cb89927505c4fa8137144515b62b4856d292e3dd263cceff02b531a6047843e98bb13fc5014c518826413a627c7130e161a825a5c58929f92d162538670965723242ee40bb816a02ea582ca9702622bfa4a4c01712912b8630e9128959b2b2c7f08a888fff1ffc4e64a8b91ea088a542c1f70365293e39288a2948f4b7c71e422990ee08a24f0c31f0a551646399859093bf1204473496f91ce1214824496d9a0219ac157490d9db22434a158f6e92d3155412a45e38a8e178a400c4fd1001259e25e945092cb11ec2428e9e92c7172c91c495f92be12042418ffe92bf3fec242901292bb11fc774495b994a32b42808af692af2c1427c8b008ab31214241904087a315641e846698cda19a4157494f84aa155416345bb8b7614aa4a5d2c927711a4678390428d0b1a14348852a9293007c0b347ff948a2fec3ff8c008d3b187c328449b8936059a345c68b0d3a14aa251c4bd0c2e1af2030c0610945251e2f186ab055d25162c99444928724b42ee408b811650ba4a0d1c90a2d24fe320893d8e4a1b9249cc1ad034e079a49ac9df13b618ac4f04933808e4152498c57520a124be7f982f11db924b61a98308925710fc223422b862e08aa494d44f06450ba61748f4e924f22b40634925811e031a3acc11b004d041e08380ff03cd1d1e3a3875912ee04dc4b84759826604d44c8474792fe271c098899480670b941748f6e801300cc3ac87470011248e08f8166815b00d405643e384d60f8a0a7c657029d2486178902a923b187c16144118b761042269c4d3112d0d7e1af825489bb12f426e491986be095a0c8c6af0321245e134890f84ce3a8a486ced905e20b647f5490b9e6a0b3c75e44a3894647da484ce1f07ae4072483c673282a13e4830414f84360cd40a74905a61e049a1ecc1f300e60f622fbd4630bee3ad2233c4671d710c9615b83249203093498748fd8ada4fba47dc0e7053d23e6147860691eb017c02d81e680eb015403a88f180a621ea476c5691d9923ae00f814a91d3068c0f348e791ce23a4781847f1de923a623984751df9239e77c8f0c91cb0cfc33d48e383f2210a46ec8dd16922d142e28b4a91bf0bc4a5e48dd98a2313c2e58c5c91b70c2c81748d98aea44b42ee4659a9a2191a0ecc1d90cb1235e0ec91f88f4707643d1455983b21562469c1d9261123360ec931e91970764a7d48c983b245d2463c1d9256d02ae0ec80aa918307648ee48bf83b24fb2343c1d90d0d22f60ec93aa9173076454548b783b2523a459c1d9270122be0ec94dc915b0764a33461d83b21872455c1d929ed229e0ec94c891470764997489d83b24e5230fc1d90c3d22660ec922e82430764090430f83b20c3a446c1d923ad22060ec911090f70764858487783b244c2186c1d9061921d60ec910686130764184474583b2425234cc1d90d311c5e0ec908e8c6b0764845452b83b21c5a0f3c1d903cd14a60ec81a3211d149e0ec865907a1077e01a80331d6507660ec83f303bd0fb610d813e87c7431401a874483c7153c2a3859e83b3076466d913510ee4d3c339852903b221d467183ed19a2078c9899323198621eca4c41e383b2338c2948cd7113a183c29341d983b208cc6968cc7226a078c99c867310ea34841f186931a4a34d41eb88812931078e89a8673198e21d467f81e307c61a4c1d88d251a6a) (ReplayFast.packedGroup 6 0x2e045b989a903ea4fdc0aa806d103237847148e390ec2237c0b647f3943628744b98a1103ea4fdc2e2881510362884403883728161c9c30485830dd627cc37d8a1909c21fca425d051067e2df45c089a910962d8a828ca1b143a25cc50981f527ee17b4a494d11a0a2165c44183df1a2141462da88830b161ec41ef92131f653f1e26981e69f673ecc50f833514153e2e44e82ae91070c847c545b5910600842da90511cda3f1c13045b5804241442da88829f8f2cac627802320b616d65958c4f0ade006c7e38fc50b6a250a88ec573227d441e9148260a1cf4c0c9bd829ea19346b42f050c7a8164b5a828c32d1107224c085905111061dca826c5fd218d220e44183209f6f105482647738ee6346668c826904be3eda3b9c7731ed9431e075829ea17b47341574e6d851e1b4419282511cda093a858d12b03a63a6a368c28f0da1416e39494f11146299489282a52649032e06480cb054a465a7e3c72914f20e3c7e382a89e3f098c1348f1e9267042c499503f806200ec6e64b2b8ae21a04346864116553f162d18f851f8a552279fca730b8e29da793c63f1ac316e42de87449a2340fc8634bd59a223cfa4e0c10b1105242e80e82c691ff1f5c12a487b80da07c48b4485d866a294a010c02110ba422c43d485d8042217447f890b148a0c8489f856f216233fa485c02110f523fe010956d10f7158489f8f8a90bb21740108321227e15c47f1485d841a3cf231cd34905950cb6ab08cb886130234103c29328c9058647f8604804340c42cc859702c218e4190820710ba299489293cf002e006402d8297051e1ca4152891d065a1a043a283090bba270467f919d00424e0c43d890a865b40c40b08639064221745329125052e1ca4152828f00b61d04103859900461a841a9832d28164c948ce85b312550cb64e0832d148625dc5229383291253aa196c32d21ce294a4e0c339066627045e98bd517ae2836a759171212921760b090310c720c8433287290d4229e41548221052e0a3c7f285dd10b90086119802090bb33fc69282330ee73c9c1318f488c73165c2cc8f8b1e7a1dcc892828f0c711dce1038665217a1dcc14b91068ee71a341848b2b20a118e68648fb082c3058482d81612062165c2cc8e111f16081c5329125052e006432d8f3d0e520a9448e877309cf2824036899882c340c42cb85990cca510c88e87290d42448c53c81610c72283418443219ac221720b0c6650b321ca45958cff0c5244b45048a2112e628740fa9571140e139c3a281610c360c82896c3391e062ca2891cb270672286a88ec6652886165c2cc8f8b217a29e415482970cb54456761822f1b99283619082a889cf28742cb85990d461ad425e8a0d14320dbc273914924bd444670b91099f1e3d02883ca79055143e647a9196a1eb465c00c956ea1cf0cb439488a30672295452c85c721ce25e48d0870d13ed439e15291250bc237c2863c741279e5382860c87317e1196e34686810cb542f639488baa163172451f50a58ac24292856d0990e8212942538593279d3e1e1178f86a14b167c2c58f8a8cb70c24455865a84230de41089376a12b171c30242118df60842849c10b1125423e2f79482a11755b450f833b141141be2c4859ea0b7416c19c832d1415217642e8de08247048c1b3505b94120ccc58c4fe39fc63d241718f6e925f24bc79c5055a03a0b12828d0ad1e79413e98790daa063112c53c85a29fff55b419d8ffe9f3722e4163854728f5031e08180c6922f1ad41b1490fa06245447cd4893921e224c48b4ebb9d76529a824c8c9205d235e02081ab034a235a07cc0f915e540fe25792129c8b12bca70489384da224a690ce451a41250e2b78597128504de09b813513f13f9e81f82ed05a63f9a81fcf5b05ae3cca758c1f3246e14ca2fbceb10bed40f6391871b194d12fe0bd84be8b9b076c2e640c7807e1e9c0634a3b9476273281cd56b096540a6162944f11653ece19f8333166d1d6e01d875a9e573cac2f049df9f6617824b7c6350295239e4b788e70906277a51dc33f147517762ba88c90dae1772811d3970aaa4862269c4d31bf9407e5f28be7147e0a045c3501d8246047c0f350138b6e103a7ffc32d14ad19267d686e30c91368e3938da28b77513c45545b78b6e16ea7fdc6492a8d3fce0fb884282e305c40f994469fe344b4aa34fe5914608a2586cb5516ae28441408b0c9fc30ce40ad4a3b866a28ea7ecc54325613f267c2902e9f8b0d4c00e4fc19f0a32e2058c433252602c27dec7250dcd3eeeaa192d89f6751ac4604faf8a2606e27ccc8a719713e5e1ac92b9058d3e2625990a7010649127c2c54d0a8a167a7c1c1851c913df696c9543252d3de61408b349eef195c0a993e29e9f12ac252815f24d100260ca800883cb153c0f24f3588e6416a798d069088d3cbe78a847f1edd3cb62f78fba9e5715d436e88c90bbd3c9688e88769e33150ca8f4a838aaa2a0a788c011226d0ade15b83629e1f0bb478a45cd83aa06c203ac01700e913a627485cc9e1b141ca10476d85ae1db2469c3f111a53c1e0f993b28787006c1e1466183d61982781d4552769399e27f8e6691b716c446d488b8ace222a652c71f1949240e39389029df31c848a047e186861f826aac6231aa9062e359818a9deb13142a2840f003e151c23745798ae215e276dc5232415))) (q (q (ReplayFast.packedGroup 6 0xb4474184170c4e0b6c7e9466986f60db461b40c38186352232ecca50e3a1c8c65e45e581ca179231ecf91045e3862232c7091d49062e0c5869508c906360c6931088cb062c2ba888f0316006c1c692af0dae18f444e854083170a9c22582a103150e667b284791edd062e453801b0dee165c2a0860d04ee062c5fa86ab0a261b6c35f868907be1a6c33491250ce63dcc7a584e1111209ec12c85c110ea24a481b84410716232c45b90e908ca076c0d8814b00520e647ea90c88c4f23bc74443999faa15241cc8f8117c9062e37b85970d121aac7b986691e961384444801b04ee09ec12c832b0a3a145c35f85d70db6150498788750c1a44942b786730036170449484350882062c15f89670c4e02042268db30bee432432e8f81a91615241cc8be69ee71a7c37b48b7803609dc2ec86db0a2623045fa843d069a232c45b86269ed315bc83741ab835606940f34f67868612da334c3430d56559400d85d90bae1b6c3708669287a14aa77ec2eb05da3bf2475c00f11d53cce132909d248938067008f81045e3cca7a5c3450def1aac2b7910d287a229c2c388c08ad708bc6fc43a58ad63d2a1ccc3990dee0e947a5d281042d3cd618189051dfd3cbe44e910c9e4b006c2ec80cd0dcd3a0e7a18fd105b6406a275c62324590d760f3835d20a90bce27582f29c6b3c948764a6794ce3da471a48cb857e232c160901d087a513a727c61d225d13be2778fb89c6b53e47ad4a679ee63d9c7ab44ef89de11fc7a544ef9e6a411207cc85b01f213ba4b3c3530c7e165c4b349d994ce01b44ec46219c6a3dac1178fa686c74c3c093836306c218849f24d5989de13ac2828afc89b3061c26c48e79d0655423d5c6b111951aae444827704f609641c582a7071a1eac1648341068a356472788e70606559437386ab0d5e44ec79786e70e1e156c7e38097036e1f5a797cfb91e5e0f542254e2d9eb638b41178f9e9c9f0b2415082a704f609643cc85a3224a0f5472785498a9238a2743c00d00325282473c2f5120a239a6acc7ab0b270d1444344d3a78e0894545858f0b26076c0ee84d309591eae15087ab209227341c6801b04f60d1c6ac90392aca17642eb86e7120619a435586af1d0e4c1477f808126923ff48788328a0732fc45f9872320b535668248347071a006c25984b72aca176437380cd0d5e0f1481c90f104c91eae82482a1071a0e2c13b827b068e40ec3d595650dce240c3558e871ab24d247ea47ab868e12cc25b866f20a20994464909d11ce4914040811b0f563a64459509da13a049a81dd049068e0a9c1c5827b02b644742d1856f03ca558489f95651d3e240c81d84471faa156c21b9054a23b0a848248347071a0e2c00d827b096612dc0b2866f20a20ca4ab285d90dce033435783c5207143265e88bf117122fcc4e3821b0e464a92824c38d054e006c34490490dce42f61b4844aa1530fbc9ec505b82b62fc45c4905b17e5427698790baa0b747149dd5051a78e0c5c92285f7023a02040a581b7030e0b3400694b31bf935561128a8b1aaa21da7b4c47f08e63da26eccde505ae37625ecc0a501ed2b165f58ac506ea2f6281dcc6f18da276c9ed8c66914f229c8174b0396060dbc56b4bd79722273c6048c05210e2f5a7eacfd5205740ac16b9390a0573fac1698f6e9fab40ac7ea82db1e913f1e2ad86e70d5e404a3a0d04d0e8241a2797cf2f208a3d2e23a903a9c9f2fa472784211ed5241648292769ab335642fb47999752276c6088c6f0f3231b2330cf4b1d6a065c723465d97a62fe45218ac90cba198235cc1650cde3f1c92242b78d720ada0c8c22510ee1ac41128223151621dc00b8019032140c657980a313c90d7e04a835e913716f41ad889b1171409625e84de9fff26940528ab29fcb27740518ae28ddb07d4376488d9bee4b6c63f46758e424e9c3908674849722341258d248c6f172c31b4fe3819a1b92692c88d21790f3e08d88b2879b0f341e7854d25c51af61ad86bc9a37550c28a4cd19a4a346a4afc5b721b5058e0b1895e98d333445b94089811231a27e2cdd3090a38e24afc0e928ed25764af8edf12ba3bb2680cd0126e939ae7358db8969b0bbc5a64f3183da261278fc1f503de25c251dcfff147537be2e586a71bdd34a6018803d1bb52f565ea8f1f1a510d4606080b906a1344630e846899ff40ac80b84792049092e12582ae96e70bfc95683049213242480b4b4d8d8e4272598c6e30bc12cae59580a9014e2652595cadf0146276a35ec5bd0d79250e0d780c89097407416147f39fc642a2030c061087d18ee1048d610c76196a2ffc52b113a17fa3bbc5fd20d203aca6c40218eee486a00ec02121920072010c7f3004200745958c4f055215bc00d8fc5128616cc1ef8f308fe70cb400e47b18b3e162c441401d803a40c22dacb55169a032e9dd91711d8900763d88a7907be0fa401088830f6216642cb8d1107aa16d400d82c9055253c414b844720d20fdc06587f310960ccc00e8b31165e266c553806d043a2cca00ec2210039212ea1c84a28fe753c450d8a1d24622844a4583eb0fe6190428e44a39e7a3c547fc401d8cca007439483251fca16dc25186a08f6316d46888883223a162c3d883df227e15c4ab0884b021611041529197002e10342ab8b59067e2842425ccff0b6a0f54154884b20d20fdc3f9833f16fa) (ReplayFast.packedGroup 6 0x12dca2484b289132c442444e5f882e3e72724c7211c9124262de8252916b242445a4e498e462e026f3c41920651eae392943f0f5624f26dfc0a902623902581cb031e85037e1e380de9a37558c9e54b538b9a22f42e6889892d30c644b481e696a3397ca608dc092c7258c79f4ac5956a14145b440df8562037a35ec61f0d7a14aa1b7c36f15892cee0ca8e928a97168c7c2854b0ade52947e4835311811be689d944f0155188e9138d1a8aa72d4459d8b5916a62d548468b4e85470a8c2a9439987323d5229ac6f90ced0d9e29a93b10c461554129836696b7108c82c487d90fa379a04ac09503cd24662cb949510e9225e6df8b5a881f450c33e4097812e103c44b4095812a225c2de89188aa7392413e430188da0c022a5c5530a96167a744cee51d8e08b475d4e83aad6429a73ac3e7236539cea0a904b165938ce36f86d9112d15b62b690fe89ab09b46ee440f89aa103a4a7c095203a0d644a749e1852e27824b4c09506b225a482a44cda03a1332713cddd1bb3376416982ed1c0d314620f8c50899b212ca27891c881713342054cf799ee3a741768e4a99ef33dc81045dd8e1e1c1c2ee4e0f98fa3b1463042059f86409c7f4905f1ed6415c2d582049b6721d42d14d59928a439a6a4cf171e3610747214c4783ce407462341239096506c0914d3d841a0ddc8bc4d2583d63cc2415c82b0636550a5f5c25f1f692d6e7158e27083a36f22c8d2130b21252606481ad124d24be7ea865110f124b67f38e8290fb2d6c2818b7e8913122450a46cd82923e62347c1490bc11a0e10d918c8cc30ddc33046498a3e148c2928c8a8b771c64366454f9a3a49f4812427784ae39240488948845708ac5f88c050a062f92115c22b17c213e45f5422b89ee13f45fb414982920fa40c54149829219b4ab286d70dba3cba0a4c1490036165c394854f0e520e3c0ea81d3029253c415085970ade09dc00d830505fe21f408d91971f5208aca3d8d251f35153e3408d3c8457175c7c6892c829316ec115857500361a0c3248ffb0bae44aca0582a103a619340dd854f0c32186ca258149147603e480546838456006c3948ff10bae005636b889d002916ee115801b0d060a847fd85d7225607542ba864d037616ec259861928fd1a0e115801b0d1e1a0c7f886d70a560d3c223422b803608ac394892f0bae1764450492f84561ca41c781d71506166493a892e91430d4c4504d2d80da05b265ec7d721020524ab44ca1a55e551c3478683119131a627284fd194118e631c82de840b096c10244f3a51a13ca623c0951f2d05660c3815881630f84058476d84c61db214cc05b05310f1633583c497f709ec96b4759817e3fca14ec5b90539082e10587588b1b1c8c8e243938726163232cc5710cb114a60e985288bf3023c2fc4b45870e3b6a102c2d304092c963928d2c961f423c9ea8b0e82e31c840b8423f867e08fa0ccc9910336066471f4b1b86ee0dec5b642c381462b22091c2c302460b024c8cedd1fde065c73a44eb82364ec427582be925f006c1918920913702944d0476f913614aa336c22b065918960f98f1e89132d9c597918d16d50f6e0518b1e85e7029c4c8429d853a506a174cb1b16462c7c5908b2505e62c62171ca09164e1dbc58c422b84565592170cecd0a590b7e1ed82df05c20ba475a42e185c60b8476043db925e39cc7a082ef1d6508ae11583db188e1c9c13d81b90db63cba1edd40b04575594312857707b609dc15085c1045644ac0e981d51d3645841f384888c4b55940c583db04ee0a842e085d92256074c0ea8e9b0c4a0fbc244c59d227e07942c38b4b064e28ec16085f70911189604083db8c4a062c1f3862504562a0c1a08fd9071a062c2bb85db28f6311c1ed83028c4b559489581d504ee42c42ec86250e1e31a489f83268c4b44ac0ea81d304ee42c42ec87270542006c312854116e619b443b83268c4b1b9c17f861f289e153c312801b086a409428b4921888e240e1ef843e91df44fc44142e58bfa111a16fc2e505be0b9c77947ff9c2e382c23c8e0e8a6b407415f422b83160f9c5a289030bae311c0c585770b820cac150822b10f212264e688ef0e4214d42c088191d9a200c3ff8bfb148a4fe4244879f80da4482115ce9f242608ac3cf4879924221e4a168ebc968b0d1c481cc47197a1c9c792854f12060d040c58577168a0c0a65ec6db0e4e3cba1e2c3c50949026e0c1809a87b745f413b83da968b4a5416343db8b620f6c49581dd03c20d9c46492771689248677889211e91311e996818a925724ac22542998532088a495c3db125530de00893dc96073bbc178901a89e7006c96084f281db1c6c5c7405d80ba03b21b2c6b506c92b4e36b86dd115d259e71c84791c65256e156946e92af1bec9a3453593963b344c88535139124a60fc83c28cd32c0c1b68c468a6b07bc29a450792b6255c27d850719750dbe334836e917f050c45f446988d23bfa477c9cd17162b246008be51d2e272233cc7210cf1232e17a9542916f06dc74c8e48916b3d245f490169027204c81948a7806200ec6e3488f91d617da42dca831fb215d4a90947b087d009e05c80c1004d0d860228e3d20ee04641b045bb8dba16ec32640f990b6356407c46f780da28ca355c8b5088d189e0ee81d703610d7618c831b06ba225c0f3436f95d20dbc56942d1a602)) (q (ReplayFast.packedGroup 6 0x10e434c405780ae427a2f2c5e51112381a355c2c9148e17da2f2cf3704663f3c8548fea8bb30fa455145d787de00722cfc4c525b114a60a68053001a14a40d488808b0b23d453245438ae21a4c455953c8157404c00f80aa837714ac46691f5037515061ee84b6876b1aac225435186a23ff419342539f6e417a0d3c10d11ad056615381488183056413d8159018202fc0d3825311220d4e17d940a8183056405f81a70182094e00d86810e4a112c2238369069e14aa060c1590182069c2b880b9003655842d1943d0b3a22ac81683f303021eea0d6c7092a65069e86c815904a60a8cab090db04a60a8c0f283d502b21bac0d381ad017e1e8c88d856d035e4364a1f80c10036096435f8193088e221c1ef842d20d210fc87c85e50e4e043c372870f08d221e445a83830f7e1cb4487875b17d23af2151c01b1d8d094e74d8159854e05642b78571287e0a8c12983b4854705642b785450a862c9435883530a820a8c9d1454182b21664225435382b215bc2c2415986a60a9c0ac859d0b1250f41dad40b04fa558455490d925b2111c21f8fdd20290d4e88d818b281505661da911b00361c943ac85d703160d4c0ac81490b3e078ca29889d0bb21abc2a0415980361d642eb83532236062c39288a10d4205641da854107de078a2a0c5d700361504191913b0c7e162446084b11ffa12b2450c725003600523acc3b50b0b09f4a0582a129e21a54475893d1fba1ab412b43b583720ed42c2810d155a2aba2c2c3b50e4a06e488d801b0b0a175c0c58fad1142152a2c2d11b00960ed439285cd0c4e006c13e8ab103ee4e8c3ac8fa5206a0a8c2c28d611fc52ac61da8aafa816006c34a90bd12790ed60dc85cd0c4e3ebc88d801b0b3a44fca1e85870b12230413e923525b2012c21f8065076a4e8c2234aad8292152a555c6df0db2190444e859c91571b7c36c88ab1f152aa644882fb03721b7c553c6d9195911a6a028468954b3bf4581418183ba06042c24aa38ae622124f9c5230a4231ca4c6c8fb0551203640683ac822f045c08340bb803602ec7fe46e78a261abc39386e692df28240f993350ce6422a49dce051bfe1b1c703406183c20182497c6cd0895226e44d8b4e85b73e5478982db1efd24662f685ef176d230e89484ee8027004c38b4873821a0072425c70b26dd0d761ae884a8e87151c2a193608df31c7427e91528c6b1b8c69a43d982061e8a1b3c4c71bf9032e4f98ab51566032c55c83d906ce2aaa1ecc2a5156a2acc0f9874315450f1640d81c923050cbe0a9832f1e0d032e065844b01960f6455b898d00da1c9c55983c511862ad439194eb10361d4460181c922420ccc553836911450f6619f80cb131a01b45598721029f46dc0e4921e81972acc5578ab50e46032c55493b91032213431a8ab7096e053c8488ab1154e484c1dc83d88c6b032c5548ab303f62ad43918851154a4eb4039833923c9032e5598ab50e4607ec0658ab710a22a949d68339054a498c439815315622a9c269c4af09a5032e2208aad1566032c55a414f95662ad439181f328ae2a9415291ad06822a8c0a78aa68bcf4494199911e89a70d0caac43c593e60f1455944ab8e4645dc76243c5956a07cc2f3946c86cf263417ec4fd05d31c740fa915f103620dc2e2860481bf16cc96840dd802607ec255896e80930434009801b05d20374153838d054a07ec06f80b5030606dc0f38165151601240b280b5068e0bd417d90a90b46110417e862309421be426284c70136516429542fd878a188c936910d2ac2094469085b5091215245ad8b5081bf004c00d82e901ba0e3415281fb05fa0d9c0a5834109a6037c2d142e983f60ba2255c2cd01010f460f9893b02dd0d9e00981fb068a052c174c1010c690b8e00981fb12dd01261a2814a80270114007800d002601241ef82a5054e0b8c4848f691a410b8e1c683d1087236ca024c01300920f749ec804884a70f7c2d1404980260f7c2d18343068a0a9415382e880270a9c02282a50022003c00681fb0026076c0f090a90092094c1a2834306ce059c7ed866305c60ba60f1869509550b8e6908f8503c65524a528da32809094e00990a90b46012602282a7054a012400784411f320ba415380451f320a9422081e103b6003c0fd832b068a0d0c48c869506ce348409480811ffa13847ea82e28027004c22093d900260114220800f04a6168a45fd1071125094e15382a5068a0d0c7c281e31f821a541298d21095724bc58343eba9164cdc50e4013854e01141528049001e42a47cc801306860ba6ab08253081a34842ab85b480270a9c7cc81fb0202079c8548045054a0124007801329c22d2c2559561068e1674974825325f234841f585b480270a9c7cc81012152011444982a71f320e340248045002600340fd82e9068a22fc17d85b519c60faa174c1fb03ce0a9c1c682a501020d1c2668899030e1a547ea82e89233094c2de89188b6b2d645ab85b514212e9e86f8ba69d9b186c15745ff8b6e17fa763c36912793a5674a86c71d013aee01b9201239d2c1e5048b0716520a045934e9f8672490a1f5ce9f07d517662d185d90b3e161c392852b0dae1a82251c4a31d4b096400e4e9f9d3e50748214ea3a0e203da74fc421083e3a8a74ec62b2882501a74dc10b08953a5e34983ef0cb13a4e18f8224833b07b4052819c9623) (ReplayFast.packedGroup 6 0x3b426a865d03e6141c8af8815103643dc41b8489179232547808c488913246424493771909135665b8bc71976216447640ed868229e2024c06108820a94153804909aa440411b8cb7178e30ac6488cbb01b603b226ac04907d6018422082a503f621448d68c7d196e2f1c6158c91065617240a9821b01b645ac5c7879d0de24fc2024c3eb021613542fa8507235a1384024913d18de13fc57b404982160a9415381fb037206dc0248183096622fa283c4e10a0e2454300ca5d10d517d6a7887b91bed13561f5806108820a9411b81f309aa12245e48c2f192a054c199821b22d61e743d087af103a0c54378915e89ab32045d78c65182e14cc06d918721b912262e48919268d0fae0308441054a0a9c11b85b507d646b41a084d516fa2e0458b8a1f16c62cdc0f987230912036c8c490dc89ab0fac8d6834100c20a9c22082370b6a0a942fa84d50c3e1c7c300848989ee122230fcb1516f61a0c59a44d5854e0a94030844107d646b41a085f50c3e2dec39084d48c3f0a9c152806108820fac8d683410bea1c7c26a860196262ccc2a390de8beb28745098a0714163b142a3c58d10610fae03082a7088208dc2da887d07d6286c50e8ab929150fae1538061088208dc152854707d62df45c081f3161d0fae2a382a70216018422082370b6a21f42f0810d054a0fac1a0801d07ba0f9c19f90111f1239da1f5cca51f660fac0df84d516f62c4c5c78b328b1b43dc3d6886e8a8f01841538441046e16d4086923d2202329419f93bb103221342eb834109aa533484886c5167113569dd881b106e2064426833f266e424437f94d516690fae1f58b0f16262d7c5bf8b3316fa036c38c8b8e87d72e041f58b7b16be2ccc2f6860087d70fac587865716690a066da84d51bc5069617185f6824703743cb40618886018425b854700c30a9c03085e121260a9c091806111ba0a942c640618246042c15282a703f61c9c2fa861f05020694030919c85032d1c5078b4905022c2a30fc1230bea0a9c4c885c102160a94130858c8beb07ec854912a8b1b2d1c5078b491e5a2c2a0d2c1fb22563f747af90928247168c3948123034a1e5c854909280c3181c45e8d0328b201842954547a15229e211bc34514f1048e2d1812302160a941538a7906560d0c1a282370a8e138427f80dd0cb108de5bd8b1314362ccc03982370f061e1487b87ad106a2eda2a3c54703e614bc40c876127163de45844547943a281c2c693f28247069415284b50a8e048c80f4547868a168a25ac10d054e007453c8886834b0a9c7e04123854e0a945868101021607ec6908123054e0a94303838d0202042c0fd835d01c212d400980dd11d606947ed41239a421c44a2c85f5273625a40f18122896b0e3408081fb08720d742fb85a30d2e0b62162c1fb108640d41c682a5054e40a4459843903f640d442182bf06860b142a393272176189c92284410c3e12d443c891c95af3484464c8c91971088e05a81a3056a041a0a6cc45068a0d0c5ed820d14be2b5c5ed813118160a945ce821b1e263ad40a68222988b2b5c1bb8a79068a2f6a11bc333043608da5dbd0ab0de2437a377cc8f0b920a9c5af45358dde14d21d9cef50766003c008902296b3159c3fd87f50f0220fc5ac821696b7045ca1a4b598b9652a25a8c513024d2d2e36f851c96770fc403c4637a5e2147436f86d925e614aa08cc045035e051c08bc119022e4b0223ec2f10ac6183c23e92250ff61fd43c0883f0c6e1f2255cc963247525462dc89508aa315942a84a5d89ee31a218dc4f915710aee389831a80b7016c52e40618e2601820c4c18905752c8e0f78d2491d306a4474465b8ae2196a583d0f52249216eaad885a8497006c125436580360d92581c337198d2b4e1b98dee922f006c48b4ab983e6471a55bc3c5236d26462b794c6833306644c88e7d032a3ba255ac15908960a9c559c5e11f3246b2446c2251045073638d81cc8c1303ec3aa86088aab09d48ab446f911a239a090d289098a1554049846f271e048234cc6991e112ac61ee8aaf8866110a34ccec107de4d346ea93d9155d03360668698955f08cc7764aa384f62a8a556c68710ea0072554c03f12492a8e2f0810b17f62636225896f8d9a502a2bbc57724fd1e8ea0c92f5087e1c3ca9a407980f24a3c02980551271017e946805b00be24e232cc1b90195191e2d586cb213515160d786ea834f1a4c32c40778082043403f8077034e01d432341a7834e01fc0a4827d0352068c3d141a7834e04343d3854504ea474c15082568c8f010408687a71e2241740d3864723a6151412a4647a6de1c2c4c645458aaa1514a05870d0c8d0a762ba8ad28123024414e890910e918ee6b0863b087225461498e6e928f224c48e43938c1e0e4a2b5c56b1ef524c659d8efa8c3f0d744b4937b1a410d7630f835c925324a413582691cb124a67c982671cc124764e68b2712de2c8a487c4f7268523b66158325188907362f785c7039921de387870910ee3a4a032c62712521734032431b8e120c6c48e48d79f5608bc7ba48c187f246148778ec491771ca41a188ba9157052445548b5909a4242455c6410545228632085e38e4a38c22d7c6e31262178c95985af254215d446685b1128d093600f800f049a23ea3dfc48511d91d660ca80ca8d67162408e9271092211ac2a386b312a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46c15d838b0a0e0c64171838d04920794ab0934906b60d6429581e7087a39ba28cce551b8a08bc73142e392d255848ab409185ea024417182a88493092414983ce8a0f079432844cd83e607ac57144bd8262036a09bc193097a29b409b8a3e897b04c40998be0896b107c99443cd88660f3224bc2d32681036e06d8dcf269a3bc206dc0db1d6910be033801c87f34d4c3bc43ed88fe1a6206dc0db04663b721f5d1ad05510e5e02482a8867b0cf49e0432d9656226c065431da09e09f2183c6e319410b1632b867885171b1c867426587ba12c41ee8443087610e455884910932125c132894104df07e40f342659c664be212dc26504d2096c76842659d7e098c757406180c25272128c397022604f2123c9d700e201cc4be422587de361a101cfbb0bf507ee94d859c837f07e40d841a59ce2156424090608157131481b80aa8117022c0838948832309fc112414d8b3a062c78c40ed8d8e158c2d585d310521e243d286110405036e8548ef080cb0c74545406180c209a45f54061a1063c8a024c2a700272acc03083e9096a01941c68013009201842208101054a0a9c0fd80ed068e133434a81a505462f9c5ef8b87179e1c8c781883c80cb042c0808049096a0e3417180610882043415283ef07be012c076912500ca036a076c049054e01841ef83ef021604041c682e308820a940fd8343242655844a38e6f06ba0b6206dc01b068e1a2434a85990b2e0a8c06d85ff0aad036e25e828b0a31004e03082a7021a175c085810100920b8c15282a703f6004c5198bab17162c4c06d8dbf1582042c080804905c60a9415381fb16a63e6469040db86ee0dac56088431739004e085810100920b8c195806108820a941538013191e31845f686ef16be17bc10680db06863244a6a871f106a20c43c2884d21ee08d4a7782190322322c137824704ca0ddc1628e5681b70184153844100262d7c0248bed041a318408582a51836086c1288d210c0e1b446a4401382160404024838d05c6018422082a5054e07ec0a6821b01b6004c0df83430d2a13342fb8bd2802707ec63d80ed0026534c4218c42837f17cc0c891d529961e843cd90f707ee1f1c3c888311d8a383c9bb81bf23b632eca098cb2832308e41968d2081b7053410c80db0be60cac02482a5054e2dec6eb834316fa535438f8835107620c442687c721ee53bc8d1824716de0ee411c8f32829b17cc19580490202042c15282a722d604fc3ce879b21ee1ebc3c8883101da3b140a68b2716aa2df450d83f906862dd439f8b3312b62cfa0a6c2a702160404030804901da3b1422082a526ee06441f581bf0686145c128814d051231fc1fc8cb484a32644183414d80c2053415281fb071a012422081010686133415382510d2a1baa1f5c10b02020124171806108820a940fd8843037213841f587f11c1d0fae08082a7054a042c02482e303f62d4c1a18d21060f3c6444641918216040402482e303f606440c381b083230e3402480610882042c15282a703f606fc1a18307132217840c88822860f018415282a700920d0c39f814d03f60e342208101099a094434a858284a344046168c050cd20ab47eb41bf939a383c69e8b0081db07ec5bd8c7b07f232c4009818705c606c2009cc0103f62bfc0098b0506ee02a4720404980c21104152804901da06fc6478bc5152e12d41a08d5f185106fe030810d054e06fc1a085d6837f012438f80ed07d6018422082a5037e29c453d8a331a6e1724a6b41bf81da012433983eb00c2110415281bf04a217245d585471c1d094602482a500c211041f580ed037e1c7c30288b5106906fe6098c1b172e17b476280db107620c43e390f723b6091c612823904764c3c60540ed80920fac0308441054a03b48d6834104a206fc0f993bb103620dc26a86050956172460741bf854a018422083eb009203b48d6834104a20cac390830727ee06fc0f783ed0bda3b1441a883b109a1f1c21783f71ea2292c51289f723b6504c52843ed945629ac52685c9171d0c1e40a881b106e3b14515858d1499094619587210a0e0c1c51a8a7314aa09442f9865704360fb4530916b07ee0fe411d87a1152a521440e9413037a31748af43078a0e4eec40a90f7060d141e53e84d518390c1e1838a3515e22952183c50722d6475411d821b060e3032283c4d5173103b602483eb00c21104085810d054a0a9c2f080ed03e64eec40d88370bea141c313861f175a2e7c5698bca8c3f4eec40a87ef21ee0cfc26a861e8c4f318c64b8ad31875187e8ea91d904760fdc61a8c0d068200741f38e768a0f1c8428345f5a776206c41b81f30e420c9418385078c0a12ac2e48ba6860f13545cc8307182913569dd881909132134390918d0cae0af48294307a77620543f790f710321ebc1838683183a476c6134307a61e550c11c82ab23aa4ff460e40ed80920fac0308441054a258c076832504a2181441d8831103a1f1c1838a290b1a292a183c307284628e2183d0f70b1a29348ed91d514a208e49874251946a29cc53e8a55066a086c1f6916b07f21e7454a87af2a860aaca4640ed87d60a9c2f080490ce6042c152956104a23482024c3eb00c2110415281fb009208dc53a8a3714fe2a6454e85c901b61c8c5c78a57064a0d048958a6310b22a82024c3eb00c2110408582a500920c1c1928341235a) (ReplayFast.packedGroup 6 0x13420e80cc80fb19b4341820f00fa0404a92953b20fe362a080c07d009a19b4341810104de0ec21d9c3110fd61e042b1826b0fcd0ec62928d8720fe0ecc6958d0f1b360fe4985426f82be108c01b83a10ac61494290851f18ee54e46cd83110fd61d2483e929f250d057e1368d76820349e46c380371b42108ca88407d8d0601342b1866d0002149411e826f0762040403e815f092a110c290851f086a31fc63b906b0c6d057e02686830ac619b4221807d00020e945588435096212dc9798637095a057c286809904021a1a286cd6f04da491404e851f1a86143413e8b7e8a1b148428f87250a262fd445c861f188101f6290851f0a1a0e9426280830b3e145428b807d244e350c620834b1add14362928241092b360c83e826b1a3d0406336826f07621a0c02685630a4a00dc2119511090a0f8c24a850d04820404685907d04da036a286c4231b22147c62683d7269a335224ac525156212446cc907d04da35d21f1c5230a3e31d2028c5250a460142080c683090a0134211866d04de0ec422184b1092209040008101087e50fc28f8c7e820312dc0e081cb039e147c080843d10de1c9462d8a9b05aa27c21d8c23d041e1a0c02685630cda362c3cb8037084654446d2882308460ec401b8279075236743e5850d0e5a1a746ca426f841e1a0c02686c704de35ea1d8c3d70d663652137c6bf0cda110c28a826f086a132c25b92f30e5214aa137c6bf0a3a4be428a866d088608f402685230a3e09bc1d28c750f4612549bf844a874b10742118d8284df19b4221843b0d7e147497c84b1093209ba11ec66d24f1083e341866d08fe11d4241823d041e36141d88d0c847b11fca91907f1b0d083e02684250d061b142b18525074a0f8c1d88d0919fa083c11e43e38a46147c6c0849118e90e9688d8d1f084a1b1413580350e0614940e081cf0a4642a46ae82e7218a433c3bc877b0a7614fc39690b3074a0efc29b8007009e15741f1423d9a1609ac83e404d8002013488d8d8c809b00046d5866d000201346cb823d250a369a286c4910866192211ec001009a365c341856908f21e845588d9e809b19b4000804d07ae45b466f404d800200dc34185690cda149429085230a3e09e48b28d9f1b4e1e6c6d8823d084211fc3e587cf0e5a203c34e83bb0a1a337c0268197021a485c68a479b8a42147c2628c588cdb000433683ef1b5519b61f4822507be0fbc6c983d5006e1af43e5872d07e60fbc34e8cd88483148428f84c518ed033628f8c6a80031a0c3cd8ab5019a0f5444d887d0ad20904000803704f2459486b8d9880030f54292852319e611e48b29517000200c43fb8cbf0e5e0f841dd8cee84831e6c066824107de33d2120cab521ae1a0c44d887d0ad203341ea8279006e2ad42f086bf0fe236746b9866d229e1f4c3c082411a4d19b655a8683019a226c43e85e1109e12146858d9b227644bc2578493282619b44ef808091370fa4066488d9a86021c6c1487d9b0e0fbc066486f8c3a393c89d8493098e14aa411d34d19b903364118ab5019921ae0868cbe9047208c8ca879b0d06152c6c385692a4a1e8467a483d8a46147c8b2951b18ad208e55a8823019b006c2b785e11e324dec06648239b3616cc55a8cb88fe3148428f823d084211fc72647c7aa2e1fec3d2c781048235ba3d0c4172a161f8c99543cd87ba12441e6473f8f022042201cd431b0635bc39f84028f3709ec085879b013a17045fd85e10f3b1c0c29081c1039e1bd428f94131962440c4f7479ba522178437380c88f2f11fc2428d128f0b5424089933a8e7f428c04346838d0634ca377c0370d7b1594975469d8a4a148c02783d707751a6e20a950c8d071a0c1198d6b215236b2341c88919c119a622081488cbb31446f3904284a7094c82042d580de0b548d7816c8cb33c0c5948be70b963022313c5710d26167230fc34b00f906ee2ba88d90dba06ea303c2751f0606c20b5c049177e0aa430386270c3e2ef4391816b0656502c55f8049136e28b44558ba1235602945d4461f82d6187c51646278c0e1ca40b5832b26de2f0c5168607157e3f841998b89172a0c945cd8bbd283e0aac3f0461f86722e220b5cbbd009226dc516816b174205cca758bbe82e701bc0f8881910361d843a8817303920b520b5c16b175117361bb80da82d7187c55f8bbf177a181c39481f9009205ac5e187d917761394516940b06862e540a989b700da1c8c2d690731d624e7c06b809d02522ee45d985cd2a7d05ae5de8049136e28b40f886070e3a13f48af881910361d843a8806d20ea4e7c87080fb013a2ee45d981c92a7e05ac09485cc8c3f01244db8bbd145a187c0368bd88c3f28b402489b709fe07c43a8881b0a662efa303cbbf178228b419f8bbd009226dca75881b106e20644268bc10bff53542fac6ff0cf907660ec93068be73a0c25845d7826e2b7a2e9cbf326aa32a22acc5c7268d151e33185fd21d20f04834815f118e2022283c9291c850fb61ea85a284130824793435b82520c0a1acc48107d90b8e1b680da85ab07c48de42bb85aa0b5c34c424983d64fd2048c2e3057609241718293012109261c582e305760bd44a885b90d36092434f94bb087a16441ac8c4705ea4a7449142bb8d360bd443a83cf0d620aea1acc319062e4fac74542bb85ea046c15d869d079e20ac35e42e385ea)) (q (ReplayFast.packedGroup 6 0x36346c5848308ea361c6838d851a3e020c3bc92ca81071cb43ea80831b061064a864083823a01144928865079a0c346c080511a71016602b805300fa0004341847f08f254946d88da51a5e01643bc872d0faa1a7434d81091b29016639d8d7a80af014c1b1807d00021a0c02b803104de016407e8083047a021c6cf84130161021e02280010d06148428f892510ca09640c98d7d0d920bb4287873f25c1020e03e805700a600c4137836300b203f402280010d0636c40418d9d124a09646bd873b05da1de45f487d50fea0f5c04340b18d0615a41d687cf101e0004290851f047a142c3648d7c80b301f402b805300621a0c02c80b107621f543fa80878202545c13780010d0614942908117047a36ac6d383cd0922367c209808707f627cc6a385a70de609d49ba4117800236c46d48da5010604261e68d9c816301f402b8053006209bc341856906c61d5c3bc87cb075602c407e410180021a0c6ca823d1b2d03f600086831a5e08f469840b185e21f24039825907fa04e202cc0010d06344c11e8d1480af0d8c03e804d00021a0c290851f19da36346c586c50162360c02b87791016143c0c988650192045c6834057809a33b434180011b1a01f46c580b11b061b141b185210a3e0164287819310ca0324683805704b203f442240598d0600046c6805310221e041fc40578d061cb40008d8d00fa362c0588d8300a6149428f8d0700ae36042198c8680af1494291804f077e14f443482f11a3d014e1b1801b00fa013400086830a42147c02b8ced1b1a362c66786c500a602c46c18aa909e609640c980590a1e341c40880fd8f020422058c4192a0d0166290851f0326068c0d4850f1102202c3ea87f50202545c07e8d8480a7015c667807d1b16013467683630d06120c23a8d871a0e014c6c2405786c601f434183d300ae11fc23c87972a4a33746d28053a55254dc02a805311d1015e1e98363003601f4000868300b236c466e80571a2634bc01e80831b3a023c43281a303521bac6bd830f0d8e0bb40a08bf680af000403e8db106c61a0c01d80831b3a023c55480b104b236541f980571a7e01443ef87810f9234ba02cc0010d06016401d823d19be4d346d5405986c60f4c20580010d0634c46958cfd198a100c95492bd1016016468b872d00a2348a205c0010d0600f411e8d1519be36ac95583f300ae234c29480591a8209641648d9725c21f7402843d38d0601f40268cf908fe09bc01e8ce486c70d8c085804d10d50d8e03e804d06c60f4a1fcd2cb1a3d0d8e026868307f20d8c23f810b19f10d8e1b180310d06020c11e8d9d156236541eb869d2196453a11ec56904790d8e01886832a4a0d8a201c41f2a250fe60268001021633ea1e9c10b19d90ec61eb869d21961efa1b1c10b04df1a0c2b4804d000233ec67c823d883e2034a894101811e0234446407d800204046c68683047a35bc363807d04de09a468f407d8d0600040808d8d00fa08f46b786c70326046468382751a3e00e49b3840302423612137c5210a3e2dd42898b7e847b040403e81191a0e1a0c2908d1f047a1de43ea87f5244a36140908d83010e350c13a92d6847b01f434187c904b24b5a08bc25902131f2468f410180fa0464084807d047a0d8c1d88ab1020233041eb8d08820309bc00086830a421214080811707ae337c66a951108fa331208bcab100021a0c2908d97022e48943fa883f215e35c21d8c07d02120d8c137823d0d0614841d883d319a6342c1eb84851b1e0fe46cc951108fa349a1fcc5230a3e124464c43d384de148c28f84150d36020ca888c750fca12143978cc11a1a1a74a9743b186c608f41ea84430002345466f83d71b2e10ec2c483d31272042c00086830a424a34064926f04b2369c91287fb0f021f246984363847a0f54107423d847a09060828b3a847b000434185230a3e09bc8b2823d022e0f745588c4d18ae20f424884151b4d08f6341826f22ca08f412081211a19090624287bf02020d8c3e5423d8d0615a40008241090a08f21b1c72d0d3a3352120ccc11a2a342c34e8415000508f628f83ef18a5045e00086831a1236446cb84850202020c6c7410980fa1a0c08b8cd900620424687823d048245943df8da10f96131439690fb0d3a10cc6c9424187aa0f5c5578d928213336401880011b561a0c1b183d507ae364c2c494ab1b4211e40418d9b262e10cc084824086c71a0c8b294ab1b4109be018803b198109062058526822f01f4082811707aa01e211ec0010d0636ac6878d9b00761214041420f820a01e208bc07d0d06045c23c84851b4252ac6874117800236ac03e8683022e343c01d9165010636840a2c1211b35045e082803f035e250c08b81451a5609641648be880fb013403e8cec8203148428f84c51939020e34d87e327cd01f6026800119f633940808cf3010633c42d484150d361f54414807c820300f4026800119f61a0c23c95112a2e2d641768cea8107013467585210a3e13142cf808319ce0d8c674834b188101f6026800119f61a0c8878cea809b01f4080804d08460332080c23d0202360c03e804d0d06347c10784251b1609046c284c504de049c6a5426f8d06347c026807d0202360c10782411b0a10946c5859f1a861db46b74241806a545c5ac82ed1add083e10787c71b09083e1208d8b2a261e94408410180fa) (ReplayFast.packedGroup 6 0x1bd428f8d152a82328c22e8ca6810701f400a83a102121494290851f191a02b4630842301ca13142898c870106550468a40e58a4a147c2908c8d030e01f45428446815b147c2928015021200046308417084606346cf83071b3501f600a81090002149428f807d015a105c211818d1b3e4b543718d4f0a3a188c6b980e5187226441a58d4481cb01f4056818d0002042400a84170846367c37192f90a3a0fec07283af033f110434740e5803615d4072902507921e8a072c6e30aea006c2a78619098e0d343a240ad800202b430c912f07f601f4292851f18c22534072819f22f6504c0ee81c7087e12746d141c78c320d343228080833f147c1fd807d01ca1bcc6198c6b0252000431486fd038e070437a8c7f033e0004056861901ca147c4a6852518c244bc1fd807d23221c440e6843f1d2e0ff20e6c001015a186489785250a3e31844a683fb030e039403e83c90ae21372072c51f129a14946308001015a186489783fb098e0f8c28e80e50356073424f885a81cb03a4072843d07fa35e413741cd800202b430c912f0a4a147c630894d07f60f8c28e8c7f09c201f409481ab093e0594834843f200a304c5d5834d2a860b5463d8c330c860734475943116a90ff60f080e901ca10ec6bc94e10c950f8e05683fb098e147c4a6852518c2000430c912f00fa04a437186df28260f8c29586630cde0b5460943e3869a4b9c04040ad87f601f409481090002149428f83e318c231ac1fe84030dc61b6426f81dd015a0994a0c843e815b076c28f852518c2129c1e080ad1899100e094807d07f6147c63583fd129a149463083e30212000497b851d0c2e1adc3d1826507920f041578c4d0aea02b21fed19f0a3e30cc00086290dfa071c0e086f509ae136463f819f833e2b8a1fdc3cd0a42147c2928c8d00fa110408b8c76879b148428f8c9d002a073e62c83a318ed02b60568d2a831b005408484170842367208bc0150212000420b84230842367c1d88d9c80fb01f40c681390a4a147c630807d031a04e41f181170002148428f84350866073c1e6926b248a30921e6c3e30252000431487010382072c37a851f1826491490990a7099e23341958c7d254e29c20e7c43500fa063409c81290002073c93584cf0e8a0b5628f8c7d000218a40e086f505a9073e21981ce85ab46e453841cf80fa063409c851f02520f8c1e680010c5207040e581cf0dea29c48dc8c7d095e313416a804913b90f3600086290a42070437a851f094a2024253870f03b6136c65991b91525063600085b307a615d403e818d0c3244bc93584cf09a2006c4b6843528d24deca3d800f018232f20c6c0010b660f4c03e818d079a0fe633480de87a715d436e85da879b0054000807d031a10d41d785b30aea020c36b801b12d90ebe291851f07a6315a0c6c5b30aea06342ed407d87f2000400a81090a42148c28f807d075e31d46578423080a0f321d7c07d07f210cc21a83af00024b740948015021218a40e086f50a3e3d3c40487090c6a36ac2118a71182646e463e407d87f210d41d7812907fa01f41fd43fd800218a429081c10dea147c63b8a711826132c8dc88cd18f90fee00083f908664b7408b80150212108c6cb8da71aae02c43fb872f0d3a014466f93151a810fe600092dd02120054292851f0c920fe42218c6108460fbc0008f4f101218549508daa87f3000413280150212149428f8c61084608f46d5419f86ea067a1d7c00125ba0ebc3249099156249121d7c00125ba00542199245075e0f4e291851f18ea0e8c64c43af80024b7421992450a46147c1d78c56879b3eb46d543af80024b742199245002a042429085230a3e110463a8caf13da0ec421180a515f6144c1d2ce971b5509be466864a827300540848423084236c208bc001267e0be430d90050ee2003c08b86650272193c3588725149e16dc21a840c827315c4000411785f2186c8f740af800e543a056cd9b015a36aa02ccd97015a363a01ac0a513dd005600a811700020f541d74015822e0f540848001074a362c2b888851a7200546c1841b04de1fac3f287490e5e01446c085890b36347c31d8035079900566c5800107aa1c0c0e081cf0dea006c6b7819b002a363421280ae802b15c42d9805924ea1a3400a40af8d9609b409c8811101e1d2441680af17fa14da1e6cd4326ae35ba1d2c001074a36342ba86e315063eb4a3d85b11b0e1b8c4668d50874b045c1d283d508850e9608b8109079a360c1d280ad1a3d0f361ea8001086a361c25b88cd0db2356a056c52506221f5441487eb0e921c0c0e081cf0dea159c13580ad17fa430a08bc11707de06ca1d8c6e30d1d06ce1878d86822f06cc28f830f022e341c0848adb032a35ba0d9c30f0002148428f81b318b2144c74b8d868367045c290851f18b2061c0fc81b2875b542c84b9286861f0fa418743639a1e06546bb430f875e0002137c41b2a1508f62ba8fca8273148428f819b0d96144208bc117027222246674139822e000468f8233045e3574aa58d38822f456c00041158b120f7c9458000821333d4080c00101fb0fbcaa640b18c26045422f4087a86e29c2041c0010aea49d203ec307000101662d9829d205d015e1f785711d2e1a4c36c86df115d014e2d887448003446c000404d8a4a148c8f94001809a0004341807d06c6014c02b805919da))) (q (q (ReplayFast.packedGroup 6 0x88c05d8f190ce102be08585750dc648fc36e827b104a07e41c78d59055102b630a801b0aea1b8ca09906b2a4216cc33591e7258e06e204fc3cb078e110a04dc2cd013606e400d8d7923e9021e060937a81070a4ca2c40778d2a502a000c00121110166000921c80ab0004413405380020742028c0010e7901363a28dae807f015490b40358876079a016ce71034a0d6478240078e4225cc0f98153066e122440c8531000e26ac01680cb22b22682016c72703f21f644d184e31341001e32b8006802b0af418a4007a61a2682002c65d04a5000e1ae85f68003045400081011b25000600080050c32001c001801b064600542a685871fb20f4c6f44015864615c4a798053055d000e0018014800f000c08080071b5500560808daa800f000c003809d000200d400a8b311e3217742f0802d0f3a0322016c10100021494290851f0882323453d91910af1005608083b9000e0004292851f029202fc05e80b70cd2006c3248a7b1d7219ac2bc4005800600146d3802d002a00d6003800107f24a8a016ce9b000d000e08080051b42000c086800707e64a3c086800107e600b461b92ba805b0fcc086807b0036001c01f80010ae204041dc90b91d72119c06086632599000e01a810119b200b400185650d3a1cb43e5881f083e04040028da10202001c0a28da8806b04040d9402d82020c3c6c3810107ae3362001c5250a46159420a869b00061f541dd87cb27a10056003810b013a369c74d8bfb0f3a1a3a002c0070002419c0028015006a341a00ac015000a361ca8487f70e5e00b40028224805b014469c80010ae2016200ac0051b0e001c01a8015022611dc6c58d6f00ee09040268ccf0fbe1f6c01687810ff2117c29c8d1f042e00046b7801b04b209a42d78d8c80ef0bac68f404d800e0004120804d199d00d60028d87000e00d405887f70e5e014469c8077010e333a03bc001009b1494291804f009a0efc1ea857b230100d60948d4b0236001c0008015008a052c17c915b1a950056003800120ce341a002c007000a11ec23981011a1e04646d44005800a1f2c3968034800b0004290852301065424058845b08b2001408785390c1a0eac1ea83d7013e00546608ccb05f24e7200ac00700ee00541078d15259e344a03bc007007e00047af8077028d027e00380011a1e33646a9804521420be4294820a81071fdc39780358d3a014401a800101061a4c1fa84b6810f041495e408380a21a7466480010ae201f61f780598d26451200ac015000100d60038cd926c634ea00ac693053a069a003c03500b2148428f8015000e073a01ac5210a3e016464e40078a42147c003805915fa14946468109088200d463b405980b2001c08480010e0214940e081cb0dea148c28f8083013e253463a8c6100fa11047f289dd18f62d540438619098a131c066851d169602b4257849314e231f42959437069a40245f240ad8a3e148c63a852518c20f048348bab14e2147c2928c610a4631d473488e11825021e291851f18ea149463083c1000218a437a9245182629c40568809010d02b628f852318ea149463083c114e2491460980010c521bd4257808798d6513463e407d800201640438265010601f41b18108810f02b4292851f013e31844a68059000e000438081c103961bd4635851d015e0d3c225946b18fa021c5f240af8a3e149463080e1089502b628f809f0a4a31842918c7500b2000438186f5098a132c21a8433248a304c0568c7d18f6535441a88b514e102b64668808813f042404180150846016403e809f015a34540ca8d7c815b08f4000409f8212005420b807d1a1606546b94083800e0054292851f15c62bb4041899708820392041c109002a147c0038ae30846149457688d50a462bec02c807d006e0e841c8800101de027c225811707620f042628d151b4e365caa08785009e0fcc66f40598a3e016412c80ad18d6147c0038ae3010601f400a83a11a0902b6000818d01be04e202cc007002a147c02c80ad088202bc57180e595b60e8c57940af80b202b4220807d0212147c04180af14e231340728197021a01cc66040e5810635ea057c015021210846bd40ad800e01f400a81090a4a147c5768c6114f654a421081331a25016605680070212147c22580af029204e402c8ae2815f3ffc5aa40ad800e042400a851f08462b8c04180ad032e35ea056c07d01b5020e03e8109032a066c689405980fa042468a81971b61001e03e81b90106000400386e3033e0004003807d0dc652fc22540078106064c0848015006e000428f8007079a144c0568c6b189a02bc072805904ca10cc6cd815f0759016603e8109002a342423d8d91098a016469140e5800e0f3428980150a3e02b462683d701ca222466c40e59d2e0002057c3a5000102b600a81090002108c1d24007810601f400a83a10212000429085230a3e11040038caf18ee108c08b8d15086a4b646a3851517ea1b6436f8c9d188214ac6be954109260d2ca8e4007810611041ea84e10326000431487030dfa148c28f8513000e045c63a8c7b18fe0f0476c8109002a00dc29285230aca1af42e382790f963aec0578d8e800f144c04183d509c2064c03e8109002a00dc29285230a3e10cc26280ad0aca108c35e91010f9609643968ebb000e0eec68483a71b2102b603e80150742000431487030dfa) (ReplayFast.packedGroup 6 0x239a0ddc5b90b7a21d20d9c6e50a39069e09b80da801f003c00b88eb0785043e87b87b7021d004e38e8339002601240d281f3034e0d0c4d48e9d1341069e1ea84090e3a00049a293df04324ee490188188027004c19c871d034a266c0a99331134106960b9925c833f39cc9d7419b8e8644fa0bec121089644ac0eb81490ade0aa42fe90d512050486024844681ff35a4119817d046635a419585d90b163894173812121e2236ca51815901fe2ab2090ce231c4a38640a783d503362fa46b6847f08f2108c20a8e211c3a36ec0908e1a83370964668828f1cda0fac32c4199851e0e5a0bec58b0c4e387a09fcd691f0e3822096c2a104ae0402082c0a5014e032a078c6050eaa2f62058c10905e6032a018c031009f0fbc05840318dc21b6c44e94a2805f0f540a7402ba84a0204021400180022224708400180ce42940008f3d00ce15841ea802b201a10bc12c82751f6216ac88d8ff9110600bc018804f227d00be7fc8fed1e7a00bc00080670946426c16482d305d61b2c7e6804324e6402a027c001082a107c801900b011e4e8498b820100861d1446f900e8057000403381a48003019c2178001005606640a4402b8ac2221403388828003446c8068f3d00ce3fe4a1c8883045e006c08284a31cf600ac03381050d7a1f3485987d30e921f2c39687890b163cf42b3819b03fe15846b288850b3a0f7c800804f01e204b41de853b0afe15f48f085cf0e3600043608fec825b0b242c5842d027e49847d8829b0cb61fca078c7d5072200ac2d4808525f615449698311250e100439580f10bda41ec1bd812d02fa13d4904883a8337019c7524105a2360f5470881051ff106662b080310f6104162b083d720de4002018c10d1c220f54077810508820fa48068ff90062042c73d94390d7a1f4c3a4801d04b24a6497d85d51f61065e444801c831b1b34690403b807a229a01cc03b00724eda0afcacb0102036a001c2c900060b7a0aec2eb05da1a620a7c049089504160ac8872816301240a486cd2752007203ed05f20c2158c102407989fa140c543405f948a1714524405783ea1822021c04322363b7a021c04300ae3bac77383ef0a95015e0588e3f0216112c0588e3f00863b74759826900be1054771808f04024e8402b8079207e37341ea83df029e2fa477087cb05be013c39685710e8a07ea02fc0791b9a010c0588e3f02163acc1178ec300be465c12383d5054201f203cc043016238fc08283f300f102c605888891b9902c60588ee302ba0f5c7708ab11dcd057621183a11d66019c04e815f00f902c62118eb31dba09b400d8565010a16a40ae80b11e2a3aec1bd91e08163010c1ea80b11dcd0576759869905be0a2a021c197033e010c770815d1c7e06340cb8eb3033206e4065822f1ed23b0ca93827c8087065c0ae8e3f031a010c7748edf0842067c76f8eb307ae3c541178ec3110a15c416f4043832e3acc2b98885008644520c6ceb304d60634775419782ba38fc77481990372042421083e91dbd057e7598e3f04d617040ef8edf0d7a3c5400d822f0fa60b7c76187810ae244fc76e827d1ac2066a0aece9b02be057476f8e9b07aa3ba40cb8eeb083e3acc03e83d504b2107c13a8eb31dba3b3c01e8646832f065c74d83ef034b09ec00e419fa2da37320cdc26b0ace00ac1178737092e3b0c34c8ed30b163b3203ecdcd1dba09a4787822f0d323b0c2b8807d0039065e9a68ee6831b09744c88ece82bf0fc4773414f8aca0ea402b83aa829707e4907405782961a6488d8edf0846105420f8e3f1dc63ba40908057200d052e314814f0295057673a8ee6829f49e41f38ee682973b7c772895d0846105471f81211dc5051e10d88570dfe0c520a2c611007a0e7a09cc0770dd5026e8f1809b08c9045e1e080eb0bfa1ae208ac4f914d9043e0bc823b0e0904260848ae513f219cc0878ae327762064426813929a9043e4fc8109107620749dd8ae2821327e45728ae302122b9c1a18acf02a60cac1a28723028a498a084cae714f2264c5718ae513f2042456781530e460ccc3cf410995ce199408488bb022e04545718ae50e4653ac8e2810e822f032c00e8f2b021a43f4449410995ce1ca4332839b022e2b8c57289f9099a4fdc40d875115ce1ca4391806d238a438407b8abd15ba02742fe88a30542032c0848ae906160a3c9a68db6828b4f2456f413995ce0cfc2fa41178092264a08ac2a71325043e1508abc82132b945068ae2820f11ac2388d1100320574a5983288203052413e40ff8e161c4c46440e5947e28242e48a4481c33a8c2c040df82e614ba03dcdc31b6a09a46dd403f80f600fc4789216819b3af42428f6e800f26a44cd8007134902fe0178dd081631a4c12185a12586150a041c0831166007c058901c817b1c84036833f029d02ee3bb82a8816f42d444540b18522093a04fc571013d02be00c88b8815b41c4a75409f80ee186c32682f72815021e36e86d70aea026c043852a813703042ba94c717ea1b8c05781b9013e02b493582cd0e2601dc06f85df0162026c1da8ffd094e25bc05b409f815e1b8c0fb81b91d3203044c880ad24d63ff4389801b0aea1b5c03b80df0bbe026c058809f06a606ea04fc09f094d02de1e584428163456c06f86e3096609842ad8552815f185400d86e300ee09ec05781a9034601144c680ff020e)) (q (ReplayFast.packedGroup 6 0x684094862905560b741818b2880a31c8450e81f300262dc45ab8155123e13f440c884d067a2ca40288b35066e06841e892570395014650e8b57123e004c5b887211032213419e8b2910064fe41dc8815100e13f40f98155064a51745a0870b070a03cc5bb8801233605fc5b083f721a60142079c01316e228743908b57123e2064426833d16525174383834110064fe41dc9259089a19cc9c692f51f120cfc00040b18a12182a009ca1d0092269c0098b81017a2dea009c04916f605145a481f301e6269ca788b29002602c45c1817300ee1b9c2978b7709c62da20a2c8890092269c03680f316f612bca788b2901620f54339801d0d2a0d0c59a815307d21b341ef82a30b222e0c4968dd91c4e24ec99881451c4903ce5bd8b69019603cc5c1850103d60c6c0998819102e1d843fe876912362d040ec8b29224e004c1978f0d17022d2459a844d095e42620ecc0cb02660c9459a8333049103ce06581eb03b22ca407981df0e4a19041a287b90d422dec4d384af16d2102427d821d078a14ba0efcb7b1702076459480cb16d204cc77c88190ec2077c59a8341235a08fc4d341df866e0922079c66f166a198c5c0833702a6032c0f58b5716d22b140998d7f16061d7c3b1821b0ed21d4458a82a5134e01b404d80f30339076619c80cb16f62da41648081026200ac0ec8343166a054c12491590eba057c37887ad06260aec16986971d7907660658b7b16d2372c5c041c19d32009490741a1a41a208429840b18672287204dc10501462d5a045c0b10116026a0b7cdf7038211ba0b1cd1b16d2346c5b685c5169d0536649816a823b07e40c38915004a06d205ac6b5155901f610e81c90b59008628080210146068201ac64b0bc9009608580b52152006c0d181a9008a0094344807d1d720ac41ef803503b101f6012844b21521a54022935f1faa06bc83c832b0d9a0a8c1a2812923be13bc5f9903d17de43045204025a0f2053485480b50036068c0d480452ac200941a082b503ce15549ad811d023622440d7854500fa3f5411540258b46079485481af20f202d40d481a307b2006c04e812906560d1c2c282fb028235e4223802502c60544461815b02de278c4f4926513c905be0f8816f0ec61d4405cc06d01ed02d60d488ad0ba202d404680b9088e41341cb414d8ade05320edc09109d5075e2238e69089507464b38e28839749040dcd1430a61062e0c5827c834f1b1c1c1418d8e4e438a0c1c68523e903b616b80ec830309b43ac4137866e3dda032c1db00c9048e3838122822b076c08a40978b6e025a05fc10321f900f601e80be81bb077406e41238e220d9a08ac183030103760e9894e8153242c181409b87b62712045c0b1020a02a44cc40878dda486c0e2865f102d018638e945a806353fc4e1400f94e2003c53b811500622844538800f14ee29cc024897d0b8e359a02ac37d03de14042e385590df6458a018c2a7001e29dc538897d14e60a84514910514d9003e030838b065629cc02a8a75006221441a18049048e003c525897d054228a406a88c480ab015400782a1145201841958087106a213451f8a6d0c5e19ea043ca7301071c7c86f405594e61c7c030832b0e4e0d04525865701060a9c1528a11145217bc2c6821b0f0620c442482350c0619dc12f85c10c52015435186e4810729c44be806106820a0c525406180c218a4538940b021229cc53691ad12fa488c51482a1001e1904a738a7480c3502c39391ad02fa38c2026d4eb1032206c42688370bfd00c60308031009a296a030c061010e1904041408780c2021c3dc800e810f2ad42f1406180c204244be8a730c8228fc5368081026e036c1bb8a11054228a49118a7080c3013452d80310bc61b340be40318d6201dc49e80311f79013603094f100c201340074083854e003a030ca7314e21c8c084817900c2190451f813714da0db48a540618bc604245388a6d09f629cc55a8a1106e242dc0e5404d956a22c403b8ec6801f28fc508820d0e4e003c0268061039e020c08483771c8e028c091897c810707e4a058727142206e474c809b036e037429581830d5a09540c6844a80c3284451f84e100c20e2c0268727154e021c35886db1a420734041888e810f1c9c5538f990dc901863938a7326de46b4538810912fa0ddc85b404d8e4e431c0268aa7009a003c3938a3f1422083455181ad1fba296c680836b1e4208ec51482a5147a250c45985f6809b013455186ea809b01340078727147e284404391e30512022c52d8d01008a0dac0308f2901b612045364087947e2844043810906ee069a045d0c70716003c3938a3f142208348f182891b46296c6808a6f0bf20dac7908f291e8a08ec25d8a291e8e0a948ef80c9205a249a026c00f0e4e28fc2bb804d218e011c1c5808b076e1baa045c047076e022c0f0835d000606bc355404d8aee003c3938a3f142234840268fdd039a007c459926d0bed0136106915b009a073e0dc8661021107363938fdd23e21b92026c7270db20132007ca3f142208340e781d11c8e003c0e68108801f073c3898727142207e4007820715ad07463888a3f14220ddc1b5810914b607e4916800f040d073e8638727154650fc3888cac834f064c04081a6839b028c0e5c04912f90226044844680f701ec140826b04ce388a0e3c3b908622a020e0ce671d0a) (ReplayFast.packedGroup 6 0x265439480810e8e271c06d837713420a840b58fe101de07841a1893d13a2336c34b821b1d95037e03b899513aa076406f40f5868a082c15440df81021d1c17189c680ef01dc06080f513ca00840ad8077054205ac2f781f3026e27aa03bc0f5004253c44e389a1041a1ca4386828703c201dc4f583790b8e037a03bc9d1138e01dc97687ab0292275207ac15b004203d4386832b03c2057c270811d027218020afc06d0e4616b40e491208293031c1b582ad0b923f5a09bc55f018d03d60ad802101ea0a84143816b021f238460f40f5a9e22fc4394802116ce083407a8077281607849768c3d018e0dac2e480de81eb53c45f88b670042083465385c706f21c3406fc1e11e990366150816a810f2be40988bf680b30d0c5688c23039a2f42010c0d90e5201640108bf30092279c0a48af503da006c5448fe102ee01b40f08343010e3084655858302a61abc34293d7069e1d8c3a8810e81b301640108bf3029201244f38ca906762a240c18acd02ee01b435781e1222e13840b88ca280b300845f9805919520cec06c814915ea2a240bb81e102be0db461f88911fb901660a48af5193e05ec0108bf30092279c0f68a89159a3f840bb806d068630840a9838700b203540b582a102be0ddc00940d982922bd40108bf319560dec0af8a8880432a2402489e700da036407a8cab01be32a40a48af519460084314813681b303d465580df1952052457a804913ce30845448341064a30fc1ba81790d4e073c64d90a705560d543de881d01b2328a0e7c71925fd03d606f8a8901ea30840a9804919520cfc4f3806d02922bd40f680c723622f6207ac34101e9037e02489e702922bd40f68ca3068a021c6558641039e2a2407a817318aa3084375833309c2037a043cca30092279c0a48af503da021c90d8b6910360a843a8816b046e2a2210ec641039d077627f949e830705242e9864b01022b3434c4149829e2a246518149191201244f381f100da43843a8881b277632a4a788bf30e9e1d8474f934b02a608741a18c20829301244f381f103062da40a494f1195208ec9dd414997e601240c18b690292031c4f381f100360a840b580d500da3f8407d874f0ea21ebc40d8061277632ac654828703ba308492d8c9a8477206c3a882a102d608de06a8bfe844b033ca4f402185922a24654804913ce25544ac8ca30042036461f8819064a1d846108f61066e0924155835a844707d49dc83c51295087638e940b1955083e38e84fd2441060e06381832816078402489e7194607d439380a721c6327c2728a8900da1e3c07b418383062fcc02489e7018e029c6558d1b06f2538c3ca87530092279c05c8a888307060ca788ca90e4e51746518a8909aa30820c1ccab018e328ca788ca90e3201244f380a709fa41d4544417781022b34021410f93ce438464440f581ea0a84009804913ce502c1928af5187e05dc051837119464dac06340f582d6502c19291ad01ea2bd46518c3f13ce004c06a8371021e1d9c9fd80c681eb0a840b58a8928162bd415389e719460354036820b19521c8407a8182841744ac0ea8727054e190445581731f5222ec2c193c70be505de0bb8179280230fa102d371142907fe13e82a883f70bd41e741f7804a291a0f0c049125d077e012808083bb1c9433183690a560d3ca1f41cf94f205f415141cd86f612f20e0cb230c4a3332077c0810e8e010a063c1df018e03bc2254183854e276c150816b01aa031c6258c6d00e217bc02b8c6a818f003c0e08fe118d607cc02489db00da031c1508c6d02d61c8c05e874b273e31bc60884d318cd031e02481c105922d3c10681dd03c21b340fb9351018e1e9c0e781bf1a42238c97c81351986081c0c181cc83ef01240f086cd03822d3c0ee820d001e276c0368ddd050233441bc836b011a31c461881cd03d7027c91341e183823f845a781dd041a502c63883791e71077616481090bae02042e641c1801e2f840e082a70542276c63681dd02d603540368c6b017a16b463794f102dd07065f081c103bb07740efc04913b50776635800f01de02f463781d9a9e205cc45041c1969e2f840078c7118da31ac0e089db017a468463794f10211070611b8c6d001e31ac0f98c6f0956110462f407393b201cc038897e837307748e841a181ae17b402b419d83f207020b9c34502f900860f6921b21e60082043c501010d05160dc867a826b16f41af413391264dd43b940f3a5760c0204dcdc7090a3792028cb73058100ae1648638802703cc0288b690326004c5b88a1d02aa2dec04d813316520ce4783802b0eba0d0c3d682a5166a244458a4133813608dc079409b96f62d5c0288b690a0a287409981eb0326269c04d852f102e206c3b4875121ca0672079cb5700a22da42828a1d026607ac0098b7102aa2e045bd8e490a624564a2b881706560cdc5948769166a0c945a08179123606745c191ad134d014650e801316e2032c0288b8129e22ca40798b8302ae01dc373940b16f62ddc1a18b3516d2055478390cd1c5d03ce0658051170253c45948a1d067228740658051170253c45948b69026a03cc0098b7126662dea079cb570a062da2028c0cb16f6004c5b88655143a05540f9872100a22e0c0798b350e4e5174594943716d103ce0288b8302ae1c8450e81f316ae004c5b881550be22ddc27283d10396)))) (q (q (q (ReplayFast.packedGroup 6 0x32405a869f06860d1401880a3013a02ac0f082a1025613841518bd70216014c34891fb00be171436189cb20ea300208ad11b019202ac018801b037618fc05a869f025e07841518114825f0a840554115868a0d0c1c5812b0c0e0452095c02d00a504560298eff0a361cccaa1846104ed02ae029911b019202d434f8343068a00c405181e1054619643484031868a0d0c34f80b50192446c0248031014704542fb403183c2446c06480ab009245b41a2869f016a00c4095869123f6028c58e89991412499c04d83a31ba64f4c71c40a384d2026c051412b8092014a055c049068a0d0c34f80b50192446c05581158e663bfc02940ab84b201248b683450d3e078405a80c9223619cc05580530d2247ec48680311c0638e42b186c70c2218cc42287c507020d2c6fd40d9807a085a055c049068a02d406485f7006245b40f0911b04ea1a7c029802d1dfe1a2439480ab112e0a848fd838b1f0a181c06c901502462274592836e81b3550c7ee851a816b032488d81150d3e0d0c1a28889010223ac94e802503f2076c532804900a602d42228f8503c60364150818b04ae550c89d81d119fe40ac01840d991121a7c0f0839701d617f4826887520ca048c1cc905919fe09a409840b5822a0d140408049004a0d0c0ed88eb11121a7c0f080c902560e5c05a827f025e34847ea84e701b104c60e88cff2056139a097c1bb04a904ae08a8345010201241a181db004a23ac15081010376095c7c18364822b0324394870d071e02040e9888905fe046c08883ef0b2e166400e88bb189e092c45c411194f2112a087cf1d221102d600d80b5040e245a085cbcf170e2f9c4e2908717c903ee0128e3c81e70a4c3b7405f80be003a064c0fd01422224064857111dd037e164908a8193222406440578bde035402b40c981be03cc89280c881f3003c19c8333179d03ce06f86810142510c07c85972896186c31f80f30d020284346839b0d021a3405080fd23322c1c00e838f03a647fa079c68d0d020284a2180f901be165ca25861b0c7e16dc10480fd2ab215c432082b705720be40798a790e1a0e3c15481d303aa04048128fa9251a38d207cc681014215c4442832703aa1a341c740f585420072077c0eb1205037e05080fd0542065a06ccde11c6e530c6e040c981fa0c84037c0a100dd02a6498901881431a542b8859d1a3a225434a85710b3a161ca1e913f014203f45558da3111203e431040a39bbe09a471540a1912a1a542d182fb01421a542b8911b1112012c2ce8115037d028608586952ac215c4a1e859d07be0bec22381b90f762aac68e407784b6036a039c13503cd00e601c8eb680df01bc1f7800080df553400040598682449202ac3410151014e0ad807700aa0164050805302d60a845b390310146314c03780f70e9e1d840398c3d064a307c19991ec80e7056c02a80a100a605ac02c82a116ce028c629806f00ee40c401080f70ea620ec3a6876915e60d140e0917f09c24254653864102fa1baa029c07701422bcc02c834500aa056c0e0872900420e242f780d500e640f4653838f03aa01b4a6f8c53019230f41ba8053193254fc72284af07ca387a064c325021d01ce13f80a100b20d1407a83eb183e09fc1a2815b115601fc03985e680a71a9c0bc8155168a014c60f87bd1bd61f82051c077014240c412c80590042036465385c70192028a06cc3450439028e0b7851d0bc23a9a050c059068a028401080552ae205ac15080a300ce01cc257801c8147008402a94eb10361d4403b957102d60a8419680f68143015401080a12ae205aa050c05500421c8c02c82c902b601dc0e0872904fe0a8405080cb16ca081447b88f302aa53ac9cf934b1032205440d833316ba1d843db8751165e17f40b680fb01ee0c94451812f0256071406880d3032a2cf435187350e620d541ab87a90f160acc29f824481430164150805500421c8c164815b00ee070439480a3119e2344577806d02aa53ac9cf934b1032205440d833315d61d8440187b70ea22b442fe816d01f603dc19288a3038a034406980a115aa1a8c128813d0916044437f83550302520a051c05502b60084056911880b301540ad80770042016405180d9158e2bbc0aa94eb10321d840368e9e81b301dc0ad81c100aa028c01080d929d6206c3a88723238a44640b582a128490366010815b29d6206440d87610ea2300c0e48d2c81470204051815a80b301dc040805502b60164051caf317e204c40518fe10085028e098832b0686307c0a98ed501b61d741bb90f70f5a2d9c0a380d880b301540ad80770e5200843918059158e01b47f081a515b212bc051816b0a8e068457540a381aa17bc036805680b30154010805902d61ba4063405980b20154010872300ee056c00d82a100da037c19581e1034a47949d6813101462f7483983692381037e0ad805500ee0164150806d00421c8c00d80df275a04c405191ab20e62f74270836902fa445a06fc15b00da0084391822280b301dc040805502b6070401080df01b21c8c02c8087a38a486a02cc08102b6021c5fb806d1fc21d2c02c804281bf037c8d0808717ee2c6c06d40df964207345b6405593ca00840ad805513420a840b585ef00ee265406f89eb0a02070498e405580ee26544f280df13d6015401040df81be1ac40778173127d03be06f86b100ee) (ReplayFast.packedGroup 6 0x45a013c0011802076c5218027022f2e2c06a88e118062f4c3a983431076020c4e64027948600041c5838d00ce053c60081db05422c9c12b8bed004e27341a393db022e2fe2013c001071a0e2c0338a4305422c9c12b8bed0bfa03ac1ae814f1802076c027834304b62f4c602815304ce1d943a98ed501ee04a404e82211a42238c36883e1004d099e3d9883b26ee1bfc18a8219209a0f84101906884af076c0f88c010bda21ec87089cd0ea6096c41d937718090006021800103b601b4521423b85422e2a0d8c0c7047607c403681b10c56305c64088e1175d06c66428c8304ce3062085c10b084a4f12051c2a1014506b6121855680af29540aa8057144905b619f885c8127032412d940b0656063439381f904d22fd402786eb035a50fc12b84e10242025c8098093036210cc0f3812911d60544690945d004e001c10c804d00da07c40b6940d0eba2ccc9e18b7c809b004c50f804d143509a69be80b70bf5095e0278727031a06b44af41bb83765582110c2c303b5046616985e4802f005c110825681ff08bc4944099851a397c7d1407f9cba398420a8e5a807700ec14f406f8c5e0aec2f240658002010e032916c8003000488d8e0a800300040278e1480030e8413580011c26107c6ed8d2901fe09a4365804300fe12d46fa82ed13820432021c3a10085000608c826f013238340378e17000236e46ed83b3085a3aaa137c3a10b82046473580c68233046413b426b84d6376a04cc3a104de02642df939700de1ffa13bc3a11bb609dc13480fe808701bc7058e170ffe121423f80432956384a13bcddb00de385c7058043005e237a137c26f1b7237d470585c11cd6376c13c827f03fd09ae70585c11cd636e413580c904ee385a13cd26110721e343c487d1105223f4318888a84ef03fc01883ed1e1d09be0378e1684db053c1f7812c84cf1c7c73c42659bb203fa00cc32b0031098e7fb93f70dfe103a130c25b139902b632a848d039202b212dc0c904b6053a12fc1d914122914521800f05421ba451141cb8e42072a12ec6f70329096e02782a281df17f40774255809e4bb2129c04f222d02de02780b684a309d4184418d809e0632127c04f1c61092e2b18b4c815b02b4a76404f809e053a0e2d047038a527a03ac0751e8504e6007806d027108a619d94d50dfe4ef201ed1130c0900ee4f08228807300ec01e8038809341147df8f5510263bda003c049000d092602484e680a70124029405d809201720ffc04903fd0226024808883af01243cc412d8092075a05dc0490259022e024808a804f012405d401b8036009a080c0490201091e024832c848b0124172424380920ed2120c049164508fe024892a847b0124312423b809224d211bc049104908c600d84a8845b006c66b422780921022111c04926b908760248a3c843701244e9420b80360ac2104c04912fd0816024898683db01244e341e38092273a0edc04913910766024897683ab01244d041d3809226aa0e7c0491331073602489a4838301244b941bf809226a20dcc04912f506de024898e836b01244d741b3809226b20d2c049137d065e02489b2832b01244dc418b809226d20c1c04913150606024899c82fb01244d84179809227420bbc049139505ce024897482e301244de416f809227120b0c0491309057e024898082ab01244bc4149809226220a3c04912e104f602489ba827301244cf41378092260a057c045015d043e836936e821b03240878e17021a3792087cf8f021d041e46b8e3a810b021494381930b521f2c3e687d52166100486892d281ff041c70f85a31bba1a7c07f8e08820f0fbc70f4063851e21dc1a0838b071a0a642c78062820701b406640bf817e0072076c1b7036a4c841868350819b2adc9dd40b7a44e027c37540a384ae007c3eb8e7e8137098c0764075a4f63d22020c02516b500fe0208103007e01d485f4095851e21dc051407f816e211a032c3f10001018e0328094805b12cc000401980463b240318019005a44941478f34805b52dc00cceff005a0e3400c831f242601fc14b94b1020e13241c588f480330e3477f912514ca0a5c00c807f1fbe2b82031c38d0b2a016c1138063128a3bfc016852b0716048a03fceff005a187429584c708d1008e03f809b004608bc85488891c51008e10c8022813701fc1178219004642a44448fc480ff026c06683ef00fd03369ec807e81373cec021407f819a3d52011c02300fe04e48b68137013608b46f684851b91026e04d8dde826f04e409b8e2c827308cc1188eac826f026c086c22d1be501fe0118043021a01fc09b402380463a242d181e5028e04e409e800107ea358a09cce89028e04f402184850271051e9ef846d242a44a209ec305147504e6000910907ea385a086c043021a04de6b18485222104d631584ec8263255c489412f89ee27f2095c6d5150d04562e4816082231714007410b9ee239442118f56816b3dc472984211eb101ce02483dd096212dc24c80b5055211240fc8f67087210ec219874100e61a2a05ac3dd0e1a12da057d4b90101028e04680a281570c5c05792ee814709d41848909071a14aa02fc31707160e346aa40539242112a018c02300620442011c3ef006229e402982a902b21ca406480b50e1a446c01181b30255014e01882a107de065a018c0490156078408a827d2236)) (q (ReplayFast.packedGroup 6 0x3c0b087230b8a13f4a788149003e082200dc205001e058439181c10b92082427b801b030653c40a4801f8c56243c29686fb102e21042dd401b840a1c8c12d815705c20522008c62f0ce60174008801b003e1134236802d006600d4547944129d500d631780110036007c226867300ba11b40168124806704940af402d85920b3c0ab8034803f006c390801f005a07d40aa94eb22be41ac2718a94805b00440af8205003e006c33984b3009e1c8431782c9067649044298805089e073c32581110305007e40c884d0036004402e862f0ce603a425982c9281600b4325803280370044072862f047a27fc19d936880230394317867300de00440a38a0329d6206440a884d0fde022c4fb866f02ca491484c83b9096e10c4a3f89fa802301bc33981450ce60b2400d806f013e004400f80a12815007e31782c90bca088c0ab85811032206c4268837011605bc33c4011828a0b0415f86670022007c08f8b110461027e00d804f244e027c7ee406f803601bc08180b716a2489a081c01b00de11340c6812703ea040c54a8a6109c650a46038530824f1c840dc813702fe138c3548ed70981040e31794e680df006c02e80e50c5e0b240a38a0329d62064426808b13ee19bc03790bb01d2429a037c7270d6214acab882450299006e072862f0036055440b881b108220dc0378a051406084406582a12ae227d2037c1210ce618bc02e82c90356006c0aa8819109a022c081806f025a42ec0b281290e420f04093800f09ee061c0fc88e303ce0274112412d8c5e006c0aa8819109a19cc164864b00ba1794167867a824f18bc00d81551032213404581031d0603a6195867a80df12dc096401b835619cc164864b00ba04a4072862f0306051c0d98819102e2134420808b020605940fc806f030e118c0f3812101ca051c02e812901d2003ca088e8f038206e400d884280df0814093813700de04d20d9c18309f23a820d5c6730e4218bc0a2810306620b14429881d02aa060c27c852c82ab07d4a759407153d040e0aa8a5514b213e43da810280bb0b2431786730366192c02781ab040a060c02e84b3022101760d981ab03060764164862f0ce6192c34c80810e4201740aa821b0386195c16293bf037221240de87ad06260aac1a3810e80bb0814164808103f223ac0b2852d1d1e206440b881b03721ff442088371132121c108844d0382426492282a1096e0f0402e41ab8c5e07640fa85311032213404581c714aa06cc3fe8487089a0b24339864b0d3223ac04081dd0396426492281ab054201ca0e5c1c703ea076431781cb151d06ae84c866f02ca491425b81ab28fe0172081ca0b2ae2040a0e3c1d9038e07d42988819103620dc42682288223044483141c78c5e07640fa853110321ff4243844d109a022c40a87ef0ce606cc52c81c71522072e19d81ca838f42643378165248a12dca3f81c683bb41840a284b283b318bc0d984f90306539c54f41b3836613dc00741cf831a04dca738a9483671c8431782c90ce614b440c881b0ffa213441b84870116113406486990102055c33c92410dfe05bc0a294d5151d05be37f94d514a9051684c85412489040e1508a2481cb18bc27d81ef06760512045c3310589000604581ed01ca022c0b580012ae2040a072c2a101160394590408b81ca05bc00081cf0116273405e8a088117022c072816f0196000408187230e1a0a1c50482490656500c58c416f82de022c0d982a1157506ce15081d902de040c00081b31446457440d87510002040c39180bd00da300c4e681c90e1a0cac89041d98002138427b84e303ba08aa0b7c00102de138427b84e303b2077612986af17c50766115816f820605bc4e6800127e6206c0bbc837010505be08185ef0002096c0bb81e303b207cc2af816e82ef040c4b580008117000427d808b1eba040a045c00109f6064c081804f0102022c28e8177170e05345c885c51e1505de0bb8193000207bc08184fb0a66205c3f680e50a3a07a40ee82a1165907a61508b1e83bb013c05285c5085610a4090824507420fdc0758005848600120bbc0e50542073a045c261011600040f7810309f614cc40c884d03260394393824f04be18a4472408b81ca064c00084fb0ce6147404581ef020614cc40d8837054205dc0418b9082ef19cc3258001110e241a045c64b01164b5c0cf8ea8822f46d418d41038002045c4e6810302ed076e05281dc822f05dc0728013022e03541508b8c822f000412d8c090e3a29140bb81f517fe1d4440d93b881cb03940bb800117ce045c4e6825b18121be4522411781ca05dc0008673020729140fa956d0205039607281170b9205ba072c1db04b6273408b8001017a096407241dba8aa045e0ed822b022d076e302883b103a20d4426804f022e1384375862904b62734000867b27ee0cac0f4912a822f522c00040278126504a005c395004e0ffc00587d50fd21f2c3ba84550755009e22b87cb0756114c22887388003045c5938001065630040ed8221180a009c3868a43159208ec88c4027804e000211dc7531076425208bc1170442301208bc11715922f9460081db0b4a08ea110c00104b6009a08bc00106561c34013d56d14850006521811704b200041c5838d072e076c013814f009e01b412b8cd117da0a4c148835d040603ba08bcc0103b600045938a430542) (ReplayFast.packedGroup 6 0x21c05e84ab0315021e00d81a114550216519819510f62ed202bc16d067e0cd402b4083827a28d45e281f5067e033203ec341000205d40b54079832a2e5c0f88e7880ef289c5d2817d017a2e8a039c001007a1fca038c13d00da28d2037c1a500da28e2033c1b700da27d2030c1f503e6006a028cbab175a065c00780bd175e01b4028810904b62ec4280805d80fa05aa028cbab032e003c03681f1017a2ebc12d94f1050e2ec407c8b9302a6045c0b5404980620124ab08051051e4bf47c181f911e9014601892351105012602381410286013c01881e50192012413e81af034606a49b7802d0e121c1c076922d00a10126425801d072e4c5447d4047800200c444887f2807f1b1c1c0403d8062221a01bc7d30e9200dc042403b96fa07d40df403583a601b451040338026056c5b58b6527b60752008ca210022074a00cc019004d00b617f82cb0001009600f88e2800b0014012804f1a41009612c8198800b00140f080950ee609641cb8295052e0094121400584b2007c885936304b2013c010807717aa001466840038192162c00180ab00530c0c000402584b2013c47c8397052e0a54014838d1a42023c96b8237128a00ec01290128053096447c8259009e34845ea954f0042334403b800582d20012012c2010239008601081f70002291c386940b004a046c32582ca804b4d6c010d45f004a1c349b781410e160e5c0d1802503f20114073803f03ce007425980730112082a00fc021002a517c02281f9004a1c3408781af09660e5c08d908512c2039c046820b1131005601492d702960e5c00f8021043a08dc00a85148053008407e8026802b0e2c1c68014804300840c292d68043008400e802903f20f62014c0bf00434b5c0108001005200940fc8031068e00b44b482d8805b0a441cb402180520e5c1488029033a24e4012801f004202841814021843a0d0411b816712660e341cb81510656027415580f305ee194c2508c791dfe058c0108605106a20ec3d78753062602e40bc4029804a06740fc8031009e0d2443f922d239a1c441cb802d0682062417b83d900520a7c47a8123006500a63b982c904fe064c07580e721d600a402385b50ada3cd40248e65073a0dfc11395530f8500ce49c829f215a248a016d22d0e0e0e5c388887f03f20d740758120804f0b7c1828000803f1ac4393804f0dca07ac96b4015a61e1aec0c78251052214ac415849b03cd00465c280bd16fd002e1928000800b003c002801300162a7c12d801b152e008427b80a7002a280c0fa804f153a1c84298801112a620640008a61109a0c947ee8a550c520cd416240158042006c54b81f502ae1c9c12d8a9d0e4214c400880e1293e206400081c90f5e2134a2e8a550cae0052005c01b000a2a5c0fa8013014e018427e85cb041e205c06780d501ae1fb451a8a7d085217f41fb8052800b00140138a1b005a006c0058a991402007c38d850906fa02c441d8863231d009e013802d800a172450d40278e3e006c005810525ae00140278a1b140204848c98a330bfa03ac07880531ca608bc69088f90a0d002e1cb8005005a2a6c0c68a93004e002c2e4801b014e1814460883b14f61d4c07b807114d2024c077402d804e002c2e4801b014e001435f85e1005a00cc5198605106a20ec41987af0ea61e4442080f7006a297c1b980790da500d603381f912024c3c103823905220a3c1388899046608bc0a88df1249a0e344158a528067006c42c886d14be20c48e1930e805b009c00585c9005a13c4352815b0c5600f42dd402d800a2a4a013c0051532001400580270e36172400d80a729e20004106837904e61e4c430812a804f2a6400fc25b1535002e50d800580360014053800b14423624174400b803e055c00d8005014e096c0264005872e048400d800b003e00b427084fd09ee00140498a8c800b03ac2fe804f047e0012005c01b03ea227c0138a211b12171403082851032205c50388030fda10ac21483f7029e0f54019842d20d20ee41e08a17041e04c42af81c901a2034c2b486ff0bd617a4247907300d6002a019c01b03ea009c5108061103620dc2e2872324a2284a013c01f003607d4090814f004e024c50c84e526f2281c834825b07720f040198a1e803f1c8c00d8105003e01742e285c91442032c50c86e909fe217c50388170fda096c50f803507ee109c96b801b020a04842038405019613fc0278a1500de020c9cb86ce810703244b2406f838a006a02ec01b25ae0414090804f018a01740658a0709fe217c12280eb102e1fb4215842907420fdc0d6405d80361c54097801b005b07d408a401f803607d4272801f022a032a00fc01b26e6205c3f68769020a13949bc814f07aa1c8c0bd904726da007c2e285c91442281c12d8a1f006a0fdc0168426806b172400d8105029e04840fa906907720f04019c0ad142d00b62e1817b26e620544038819109a1394391841509d212fc09d893705de14d200fc01b020a139425c92d7009e145c753401b803e070400d8147040a0584120820909f60454007401f82c2081400f81830e360a840b9801b010e051a00fc2a102e6006c0a3820502c2090400784ff0a66206c41b825b0106052200dc031003600040b081490022082200dc205001e006c0b08723003e060c12d8149041213dc29682a1103605dc0b9401f840a))) (q (q (ReplayFast.packedGroup 6 0xb6000813280270004009402b80023922014c0010195009e00080de803b000400e402580020752011c00103a5008600081cc803700045bf401980022e1200bc001143d00560008b42801f00045bc400d800206fa005c001166500260008b7c80070604000c14f07e603240018001007a011a001c3ef00060004024802d0236006c018956102b20024a1a827c8013220c2c592fd0322002c00b4003804e00061f980310002000c01e80a102b201c413e80911fa9000e00080410002015c02895610716006c050911b02b20f5412c827d00060304033802500be003c03b8045004600d400680328007056413e805100020794ab0801b0142446c03a8fdd00d6146c89d801900d201ca000c3ef0002028443c400187de446c00d800106560284004802900a20794ab0838b02b20f54029819300de018c48280c7002a00e42b6800300421d6c089802a80a7014c13a911b0036000419580a1001200a402881e52ac2056495f82c70ed63f7418e80c70a360172029c15904fa446c00d800106560284004805103ca558403a80c71fba147400c402180aa014c011824b0041000613f80590001011e164804680ef09fc0d8407581460002001c0030cfd01ce13f81d680e30b240ef406f84fe181a035c8cb000101a60018a6680cf09fc45b40638186000202fc0031c95017600180b280b70b249a4405785ea000202ac0031eb1014e0018f528097000c11a40458006395201fc0031edd00de0018f6c806b000c7ba403380063d8a015c0031ec9008e0018f5a8043000c03a40198006042c05a400980060022006c0370ddd00260118eac800b3d24001c04f00060024064802c80070034018839700122224017800322360284ab0802b001200041818021006a0014101824510e100164448897045e0172001c38d07160e5c14a8297000a008400f8002800b0e5c14b8295000a0e341c580091112446c05095610ba2079c01982c9003209941a38139063e025c168403387160e5c14a85d103ce028414b8001068229940198ff500a500ce00080091d0d00360068001068a221c019800d000200240508041060500ce88d800d00020d14000827d04b200bc0508889043e15b410b877d0f8200241508f7d0066155c78a400d80122224164803f03be09f405081bb0032099411782db051e4bf42c585d100b6449400680170716226438b403f80120284a3140359112087c01a80ff00f500d62b688891e2a085c0358069006a38b43be86c70f820e0c1c08193069223fa01ac009111215ac0358e0100d2026c716403380c601ac0348889014238b436381e503760b2412c834100e60e040c98349014500ae00c8265045e0b6a012c27f1ef9006600482ed0231002688d8008802b0c748758437121500260048001041a002400080c9007e222401885a303ca0054147819b008a009c024802b003a0d840804015806207940048001019200fc00a801902360244328934906324c3c8268001002a00641c5803d009e00bc1098215111203ec1508fdd004a067444c922d2276038c2089099033e33dc0198e2d020e14640e883a9006e08bc7d040258002020400cc88902ba036c1789470802b222409f82ed02190026064803f1112017c0f082f5007a002412c8005068a0d041c5838d1a320794148829301ba03cc02a81e7049a005402540098192017c17a803d00320b2401f807100de018c89f9399069200bc5f4888903c215b406c87790f121dfc13f82a11fba0054009802500ce032c01a80a90b8a3a5402b86c700121a62037c0c911120b2402f82f5007a00640178be91c5a01a40f0856d01b21df4417806b10ce183c363806f0f8200fc15080730702064c1a492d724ee091c7464071868a017a037c0c900be0b2417a803d00320c5c0178be91112152202fc03f111200f407a403f80de00fc0f0805f0236024407d81fe80bf00fc02f839704b201bc000888901920574552802f01b6237ca38406f80de01c2039c8891c5a01a40d3806a80e300fc16482f705ea00bc1cb825900be222400c8be90a9101ae444806a80df164c01f406b9c5608bc7ce4069911218f201fc03f00d200f4024404581fa01ca01fc0c900e601a417c80af008a0e5c027806905f215b416482591112087c10b877d0f82449401881e516e60d244448df1021a00fc09f404580d20c940358045290d01ae1cb814f006255843eb80ba80d3032401340679b7a38ac7488df880bb026403f40579d0220e47da401b8542006a028c3410001012e025822c8037015c00d8031179228dc0278bc700ba2f3417e805080bb03241cb801b00da2f2406086eb1586138402e4061868a000202bc01b006205c200dc05100ae006c036807104ba0bf4037806100ee4c7437f80791462457440c884d1ace170c2f585e90df62294454806b00d21c7ca73867d02ae019c05281db1a9a0714068931a80f31c9c030804f0b0618a433a407789c2139412986af1461006e02b807100360cfc12e806127762064a36884d0be9015e3398057005e01da02bc0830e3e015c519833f00ca01e41a0800103fa05aa03cc0791465015e041807d017a229403083d5010a10b4a7594e71fee44e4131881910361bfc2f485eb0392034c02b8803106e18142b1826d145e12341c9848a80fb020c38f801b067e414c032807d03690216041808500c2) (ReplayFast.packedGroup 3 0x5c00981f5000221e47ea826300b6095400c4017801e013c00580c900020e34008801b002b50fc7ee887903f63f52008c04f001e00160648004801f42a4005c0310002009c032806d0065000601a800103c201840a783ef000e002600f8892800f053c1f795610059000601a81e101920184028838d065600f488d856d000e001400886eb0b061b947ee84e10d46000400481f100650026009871f000e00cc131806d1cf2002a000c0130012000400b8015001e00ac6b3931900da05fc261907d20e5001601b80050d8e00fa01ac03d11120072000c00100750046000801080670004026401f8002007a003c001000d)) (q (ReplayFast.packedGroup 2 0xe34064800d000a00540114005801a013c002400da152000e005800100060074018800d0676010a001c00b004200040018023281600a4007800d0676372c012400f8016000c12d80228007002c0008031005e0034001833b0c5a0fc433d88550f0e012c10c810c80170044018800b06560e3406481e5001e) (ReplayFast.packedGroup 0 0x1009e053c1f780090002013c018800680030004027800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28072 : (runProg 6 (evenMask 217) (s28072,get4 s28072 0) p28072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h84 h88 h94 h96 h102 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u104 (R u88 Z2904 88) 104) 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R Z7655 u44 44),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4917 u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,(R (R Z5581 u112 112) u120 120),Z1896,Z1896⟩,⟨(R (R Z2880 u40 40) u52 52),Z6808,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3990,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1141,(R Z5035 u76 76),Z1141,Z1141⟩,⟨Z2154,(R (R Z5814 u102 102) u120 120),Z2154,Z2154⟩,⟨(R u116 Z3099 116),(R Z6982 u94 94),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4302 u120 120),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1338 u82 82),(R Z5188 u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2364,Z6123,Z2364,Z2364⟩,⟨(R u63 Z3242 63),Z7159,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4745 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1522 u32 32),(R Z5415 u120 120),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2610 49),Z6535,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z7322,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R Z7710 u94 94),(R u65 Z29 65)⟩,⟨Z960,(R Z4951 u76 76),Z960,Z960⟩,⟨Z1942,(R (R Z5635 u106 106) u120 120),Z1942,Z1942⟩,⟨(R u113 Z2955 113),(R Z6835 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z259,(R Z4058 u76 76),Z259,Z259⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z5056 u76 76),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2231,(R Z5846 u106 106),Z2231,Z2231⟩,⟨Z3120,(R Z7027 u44 44),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z447 65),Z4362,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1388 u95 95),(R Z5333 u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6196 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7191 u82 82) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R Z4792 u106 106),Z695,Z695⟩,⟨Z1712,(R Z5466 u106 106),Z1712,Z1712⟩,⟨(R u116 (R Z2697 u84 84) 116),(R Z6655 u44 44),(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩,⟨Z3542,(R Z7372 u44 44),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R Z7759 u44 44),(R u65 Z63 65)⟩,⟨Z1037,(R (R Z4972 u76 76) u106 106),Z1037,Z1037⟩,⟨(R u104 Z2063 104),(R Z5698 u112 112),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3004,(R Z6890 u94 94),Z3004,Z3004⟩⟩,⟨⟨Z290,(R Z4114 u76 76),Z290,Z290⟩,⟨Z1283,(R Z5098 u112 112),Z1283,Z1283⟩,⟨Z2318,Z5959,Z2318,Z2318⟩,⟨Z3186,(R Z7052 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z491,(R Z4478 u102 102),Z491,Z491⟩,⟨(R u96 Z1421 96),(R Z5360 u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2524 49),Z6287,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3341,(R Z7237 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z730 15),Z4813,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1796,(R Z5492 u106 106),Z1796,Z1796⟩,⟨Z2753,(R Z6726 u44 44),Z2753,Z2753⟩,⟨Z3602,Z7451,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R Z7845 u44 44),(R u65 Z129 65)⟩,⟨Z1084,(R (R Z4999 u76 76) u120 120),Z1084,Z1084⟩,⟨Z2121,(R (R Z5792 u102 102) u112 112),Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z6930,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4256,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1300,(R Z5160 u102 102),Z1300,Z1300⟩,⟨Z2348,Z6027,Z2348,Z2348⟩,⟨Z3217,Z7109,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z555 79),(R Z4696 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5394 u120 120),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2541,Z6460,Z2541,Z2541⟩,⟨Z3434,(R Z7270 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),(R Z4875 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1851 104),(R (R Z5552 u102 102) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6759 u44 44) u82 82),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3654,(R Z7592 u44 44),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7677,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4938 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5585 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6818 u94 94),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u65 Z221 65),Z4002,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1151 u24 24),(R (R (R Z5039 u76 76) u106 106) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2204,(R (R Z5820 u106 106) u120 120),Z2204,Z2204⟩,⟨(R u116 Z3106 116),(R Z6991 u94 94),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u104 Z394 104),Z4314,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1355,Z5314,Z1355,Z1355⟩,⟨Z2368,Z6135,Z2368,Z2368⟩,⟨(R u127 Z3249 127),(R Z7166 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4749 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5424 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6552 u44 44),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3517,Z7333,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3810,(R (R Z7725 u44 44) u94 94),Z35⟩,⟨(R Z967 u84 84),(R (R Z4957 u76 76) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1948 u40 40),(R (R Z5647 u112 112) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2965,(R Z6843 u44 44),Z2965,Z2965⟩⟩,⟨⟨Z267,(R Z4063 u76 76),Z267,Z267⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),Z5078,(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2238,(R (R Z5850 u106 106) u120 120),Z2238,Z2238⟩,⟨(R u63 Z3140 63),Z7033,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R Z4406 u112 112),Z459,Z459⟩,⟨(R Z1393 u95 95),(R Z5337 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7198 u82 82),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z708,Z4797,Z708,Z708⟩,⟨Z1735,(R (R Z5474 u102 102) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2706 49),(R Z6675 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3559,(R Z7391 u44 44),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z7765,(R u65 Z70 65)⟩,⟨Z1051,(R Z4978 u76 76),Z1051,Z1051⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),(R Z5705 u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,⟨Z3013,(R Z6907 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R Z297 u102 102),Z4138,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1288,(R Z5111 u112 112),Z1288,Z1288⟩,⟨Z2328,Z5967,Z2328,Z2328⟩,⟨Z3196,Z7062,Z3196,Z3196⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4506,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1447,(R Z5379 u120 120),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6408 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),(R Z4822 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R Z5506 u120 120),Z1808,Z1808⟩,⟨Z2769,Z6732,Z2769,Z2769⟩,⟨Z3620,(R Z7567 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3881,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1094,(R (R Z5017 u76 76) u112 112),Z1094,Z1094⟩,⟨(R Z2130 u106 106),(R (R Z5797 u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3057 127),Z6940,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4274,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,(R Z5164 u102 102),Z1304,Z1304⟩,⟨Z2352,Z6051,Z2352,Z2352⟩,⟨(R Z3227 u94 94),Z7114,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z579,(R Z4718 u112 112),Z579,Z579⟩,⟨(R Z1499 u95 95),(R (R Z5400 u106 106) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2549 49),(R Z6476 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z7282 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z758,(R Z4887 u106 106),Z758,Z758⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5557 u102 102),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u63 Z2808 63),Z6767,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3668,(R Z7623 u44 44),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,Z7683,(R u65 Z21 65)⟩,⟨(R u20 Z877 20),(R (R Z4943 u76 76) u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1923,(R (R Z5618 u102 102) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z6824 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4034 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R Z5046 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2217,(R Z5833 u112 112),Z2217,Z2217⟩,⟨Z3110,Z6997,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),(R Z4336 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1363,(R Z5320 u106 106),Z1363,Z1363⟩,⟨Z2372,(R Z6152 u44 44),Z2372,Z2372⟩,⟨(R u127 Z3254 127),(R Z7175 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,Z4754,Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5430,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6579,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,(R Z7343 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R Z7736 u44 44),(R u1 Z39 1)⟩,⟨(R u20 Z978 20),(R Z4961 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2002 u40 40),(R (R Z5673 u102 102) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2984,Z6861,Z2984,Z2984⟩⟩,⟨⟨Z272,(R (R Z4086 u76 76) u102 102),Z272,Z272⟩,⟨Z1248,Z5082,Z1248,Z1248⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5863 u112 112) u120 120),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3154 127),(R Z7040 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z471,(R Z4434 u102 102),Z471,Z471⟩,⟨Z1398,Z5346,Z1398,Z1398⟩,⟨(R Z2477 u44 44),(R Z6227 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3321,(R (R Z7216 u82 82) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R Z718 u94 94),Z4803,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5480 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2731 113),Z6695,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3577,(R Z7429 u44 44),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R Z7811 u44 44),(R u1 Z104 1)⟩,⟨Z1071,(R Z4986 u76 76),Z1071,Z1071⟩,⟨Z2089,(R Z5760 u102 102),Z2089,Z2089⟩,⟨(R Z3017 u106 106),(R Z6913 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4163 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1292,(R Z5120 u106 106),Z1292,Z1292⟩,⟨Z2339,Z5992,Z2339,Z2339⟩,⟨Z3200,Z7080,Z3200,Z3200⟩⟩,⟨⟨Z512,(R Z4634 u112 112),Z512,Z512⟩,⟨Z1464,(R Z5384 u102 102),Z1464,Z1464⟩,⟨(R u113 Z2532 113),Z6428,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R Z7249 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),(R Z4831 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1814,(R Z5514 u106 106),Z1814,Z1814⟩,⟨Z2777,Z6738,Z2777,Z2777⟩,⟨Z3639,(R Z7578 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3886,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1099 u24 24),(R (R (R Z5025 u76 76) u102 102) u112 112),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2135,(R (R Z5801 u102 102) u106 106),Z2135,Z2135⟩,⟨Z3068,(R Z6960 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z364,Z4282,Z364,Z364⟩,⟨Z1308,(R Z5173 u106 106),Z1308,Z1308⟩,⟨Z2356,Z6071,Z2356,Z2356⟩,⟨(R u63 Z3233 63),(R (R Z7123 u44 44) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4733 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1508,(R Z5405 u120 120),Z1508,Z1508⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6499 u94 94),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3460,(R Z7288 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),(R Z4900 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1862 104),(R (R Z5568 u106 106) u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2824 63),Z6777,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3682,(R Z7641 u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7695 u94 94),(R u65 Z25 65)⟩,⟨Z917,(R Z4947 u76 76),Z917,Z917⟩,⟨Z1932,(R Z5624 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2946 113),(R Z6829 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R (R Z5052 u76 76) u112 112),Z1167,Z1167⟩,⟨Z2224,(R (R Z5839 u106 106) u112 112),Z2224,Z2224⟩,⟨(R u116 Z3114 116),Z7012,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4354 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,Z5327,Z1370,Z1370⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6184 u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z7183 u44 44) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,Z4785,Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5440 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2687 116),Z6607,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3536,Z7356,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,Z7747,(R u1 Z43 1)⟩,⟨Z1023,(R Z4965 u76 76),Z1023,Z1023⟩,⟨(R u104 Z2009 104),(R Z5683 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2992,(R Z6877 u44 44),Z2992,Z2992⟩⟩,⟨⟨Z281,(R (R Z4106 u76 76) u112 112),Z281,Z281⟩,⟨Z1264,Z5087,Z1264,Z1264⟩,⟨Z2295,(R (R Z5870 u112 112) u120 120),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R Z7045 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z482,(R Z4458 u120 120),Z482,Z482⟩,⟨(R u20 Z1408 20),Z5351,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2511 49),Z6255,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R (R Z7227 u82 82) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z722 u94 94),(R Z4809 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1765,(R Z5488 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6719,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,(R Z7440 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R Z7835 u44 44),(R u65 Z118 65)⟩,⟨Z1076,(R Z4990 u76 76),Z1076,Z1076⟩,⟨Z2104,(R Z5779 u112 112),Z2104,Z2104⟩,⟨(R u63 Z3031 63),(R Z6921 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4178 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1296,(R Z5150 u106 106),Z1296,Z1296⟩,⟨Z2343,(R Z6011 u44 44),Z2343,Z2343⟩,⟨Z3209,(R Z7102 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4663 u106 106) u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1490,(R Z5388 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6448,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R Z7255 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),(R Z4861 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z5523 u102 102),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2797,(R Z6751 u82 82),Z2797,Z2797⟩,⟨Z3645,(R Z7587 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3976 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1112,(R (R Z5029 u76 76) u106 106),Z1112,Z1112⟩,⟨Z2144,(R Z5810 u102 102),Z2144,Z2144⟩,⟨(R Z3094 u44 44),Z6974,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4290,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1324,(R Z5177 u106 106),Z1324,Z1324⟩,⟨Z2360,Z6087,Z2360,Z2360⟩,⟨(R u63 Z3237 63),Z7133,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4738 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1518,Z5410,Z1518,Z1518⟩,⟨(R u113 Z2575 113),(R (R Z6516 u44 44) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R Z7296 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z4912 u76 76) u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1873,(R Z5573 u112 112),Z1873,Z1873⟩,⟨(R u127 Z2849 127),Z6783,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,(R Z7647 u44 44),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z7662 u44 44),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4918 u76 76) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R Z5582 u112 112),Z1897,Z1897⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6813 u44 44),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z200 1),Z3992,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R (R Z5036 u76 76) u106 106),Z1142,Z1142⟩,⟨Z2155,(R (R Z5815 u102 102) u120 120),Z2155,Z2155⟩,⟨Z3100,(R Z6984 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u88 Z391 88),(R Z4304 u120 120),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5189 u112 112),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2365,Z6124,Z2365,Z2365⟩,⟨(R u63 Z3244 63),Z7162,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4746 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1526 u32 32),(R Z5416 u120 120),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2619 u52 52),Z6539,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3508,Z7324,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R Z7711 u94 94),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R Z4952 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1943,(R Z5637 u106 106),Z1943,Z1943⟩,⟨(R u113 Z2956 113),(R Z6837 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z261,(R Z4060 u76 76),Z261,Z261⟩,⟨(R u88 Z1211 88),Z5073,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2235,(R (R (R Z5847 u106 106) u112 112) u120 120),Z2235,Z2235⟩,⟨Z3124,(R Z7029 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),Z4366,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1389 u95 95),Z5334,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6199 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7192 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z702,Z4794,Z702,Z702⟩,⟨Z1723,(R Z5469 u112 112),Z1723,Z1723⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u120 120),(R Z6656 u44 44),(R (R u116 (R Z2698 u84 84) 116) u120 120),(R (R u116 (R Z2698 u84 84) 116) u120 120)⟩,⟨Z3543,Z7375,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R Z7761 u44 44),(R u65 Z65 65)⟩,⟨Z1038,(R (R Z4975 u76 76) u112 112),Z1038,Z1038⟩,⟨(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R (R Z5702 u112 112) u120 120),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120)⟩,⟨Z3006,(R Z6901 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z294,Z4126,Z294,Z294⟩,⟨Z1285,Z5100,Z1285,Z1285⟩,⟨Z2319,Z5960,Z2319,Z2319⟩,⟨Z3192,Z7056,Z3192,Z3192⟩⟩,⟨⟨Z502,Z4490,Z502,Z502⟩,⟨(R u96 Z1427 96),Z5361,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2525 113),Z6311,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R (R Z7238 u82 82) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z731 15),Z4816,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1798,(R Z5493 u106 106),Z1798,Z1798⟩,⟨Z2765,Z6729,Z2765,Z2765⟩,⟨Z3603,(R Z7479 u44 44),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R Z7848 u44 44),(R u65 Z130 65)⟩,⟨Z1085,(R Z5000 u76 76),Z1085,Z1085⟩,⟨Z2122,(R (R Z5793 u102 102) u120 120),Z2122,Z2122⟩,⟨(R u127 Z3050 127),Z6931,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4258,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1301,(R (R Z5161 u102 102) u112 112),Z1301,Z1301⟩,⟨Z2349,Z6028,Z2349,Z2349⟩,⟨Z3220,Z7110,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z556 79),(R Z4698 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5395,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2546 49),Z6472,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3436,(R Z7271 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z753 79),(R Z4883 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 Z1852 116),(R Z5554 u102 102),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2804 u102 102),(R Z6762 u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3661,Z7593,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3742,(R Z7678 u44 44),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4939 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5594 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z6819,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4014 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R (R Z5040 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2212 u44 44),(R Z5824 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3107,Z6993,Z3107,Z3107⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4318,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1356,Z5317,Z1356,Z1356⟩,⟨Z2369,Z6139,Z2369,Z2369⟩,⟨(R u127 Z3250 127),Z7168,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4750 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5427 u112 112),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6555,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3521,(R Z7338 u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R (R Z7726 u44 44) u94 94),(R u1 Z36 1)⟩,⟨Z969,(R Z4958 u76 76),Z969,Z969⟩,⟨(R Z1950 u40 40),(R Z5648 u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2977,Z6846,Z2977,Z2977⟩⟩,⟨⟨Z268,(R Z4066 u76 76),Z268,Z268⟩,⟨Z1235,(R Z5079 u102 102),Z1235,Z1235⟩,⟨Z2240,(R (R Z5851 u106 106) u120 120),Z2240,Z2240⟩,⟨(R u127 Z3151 127),Z7036,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z460,(R Z4410 u120 120),Z460,Z460⟩,⟨Z1394,Z5338,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6215 u44 44) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z7200 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z710,Z4798,Z710,Z710⟩,⟨Z1736,(R (R Z5477 u102 102) u112 112),Z1736,Z1736⟩,⟨(R u49 Z2707 49),(R Z6683 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,Z7397,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3859,Z7768,(R Z87 u82 82)⟩,⟨Z1058,(R (R Z4982 u76 76) u102 102),Z1058,Z1058⟩,⟨(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R (R Z5754 u102 102) u106 106),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120)⟩,⟨(R Z3014 u106 106),(R Z6909 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z298 u102 102),Z4142,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1289,(R Z5112 u120 120),Z1289,Z1289⟩,⟨Z2329,Z5979,Z2329,Z2329⟩,⟨Z3197,(R Z7063 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4510,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1452,Z5381,Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6411,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R (R Z7244 u82 82) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z737 15),(R Z4823 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,(R Z5507 u120 120),Z1809,Z1809⟩,⟨Z2773,Z6735,Z2773,Z2773⟩,⟨Z3632,Z7568,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3883,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1095,(R (R Z5021 u76 76) u102 102),Z1095,Z1095⟩,⟨(R Z2131 u106 106),(R (R (R Z5798 u102 102) u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6941 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4276,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1305,(R Z5165 u106 106),Z1305,Z1305⟩,⟨Z2353,(R Z6059 u94 94),Z2353,Z2353⟩,⟨(R Z3228 u94 94),Z7116,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z586,(R Z4720 u112 112),Z586,Z586⟩,⟨Z1505,(R Z5401 u106 106),Z1505,Z1505⟩,⟨(R u49 Z2550 49),Z6491,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,(R (R Z7283 u44 44) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z759 15),(R Z4888 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1857 104),(R Z5558 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2811 63),(R Z6768 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3670,(R Z7626 u44 44),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7684,(R u65 Z22 65)⟩,⟨(R u20 Z878 20),(R Z4944 u76 76),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1929,(R (R Z5621 u102 102) u112 112),Z1929,Z1929⟩,⟨(R u49 Z2932 49),Z6825,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4036 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R (R Z5047 u76 76) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2218,(R Z5834 u112 112),Z2218,Z2218⟩,⟨(R u116 Z3111 116),Z6999,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4340,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R Z5323 u112 112),Z1364,Z1364⟩,⟨Z2384,Z6155,Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R Z4759 u102 102),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6583 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3531,(R Z7351 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R Z7743 u44 44),(R u1 Z40 1)⟩,⟨(R u20 Z984 20),(R (R Z4962 u76 76) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 Z2004 104),(R (R Z5676 u102 102) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2987,(R Z6869 u44 44),Z2987,Z2987⟩⟩,⟨⟨Z273,(R (R Z4094 u76 76) u106 106),Z273,Z273⟩,⟨Z1259,(R Z5084 u112 112),Z1259,Z1259⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5864 u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3162 127),(R Z7041 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,Z4450,Z472,Z472⟩,⟨(R u20 Z1402 20),(R Z5348 u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2478 u40 40),(R Z6231 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3322,(R Z7217 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z719,(R Z4804 u102 102),Z719,Z719⟩,⟨(R Z1761 u102 102),(R Z5481 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2732 113),Z6713,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,Z7432,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,Z7813,(R u65 Z115 65)⟩,⟨Z1072,(R (R Z4987 u76 76) u112 112),Z1072,Z1072⟩,⟨Z2090,(R (R Z5770 u106 106) u112 112),Z2090,Z2090⟩,⟨Z3018,(R Z6915 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z305 15),Z4166,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1293,(R Z5129 u102 102),Z1293,Z1293⟩,⟨Z2340,Z5999,Z2340,Z2340⟩,⟨Z3201,Z7095,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z518 15),(R Z4636 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,(R Z5385 u102 102),Z1465,Z1465⟩,⟨(R u113 Z2533 113),(R Z6431 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R Z7251 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z4836,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,(R Z5517 u112 112),Z1815,Z1815⟩,⟨Z2778,(R Z6743 u44 44),Z2778,Z2778⟩,⟨Z3641,(R Z7580 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3915,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1102 u24 24),(R (R (R Z5026 u76 76) u102 102) u120 120),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2141,(R Z5802 u102 102),Z2141,Z2141⟩,⟨Z3071,Z6961,Z3071,Z3071⟩⟩,⟨⟨(R Z374 u24 24),(R Z4285 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1311,(R (R Z5174 u106 106) u112 112),Z1311,Z1311⟩,⟨Z2357,Z6079,Z2357,Z2357⟩,⟨(R u63 Z3234 63),(R Z7127 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4735 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1509,Z5406,Z1509,Z1509⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6503 u94 94),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3463,(R Z7289 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z765 15),(R Z4905 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z5569 u106 106) u120 120),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u63 Z2826 63),Z6778,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,(R Z7642 u94 94),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R Z7696 u94 94),(R u65 Z26 65)⟩,⟨(R u20 Z922 20),(R (R Z4948 u76 76) u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1933,(R Z5628 u112 112),Z1933,Z1933⟩,⟨(R u113 Z2947 113),(R Z6831 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,Z4046,Z244,Z244⟩,⟨Z1168,(R (R Z5053 u76 76) u112 112),Z1168,Z1168⟩,⟨Z2225,(R (R Z5840 u106 106) u120 120),Z2225,Z2225⟩,⟨(R u116 Z3115 116),Z7014,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4356 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,Z5328,Z1371,Z1371⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6188 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),(R Z7186 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,Z4786,Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z6611 u44 44),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,⟨Z3538,(R Z7357 u44 44),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R Z7754 u44 44),(R u1 Z44 1)⟩,⟨Z1025,(R Z4966 u76 76),Z1025,Z1025⟩,⟨(R u104 Z2010 104),(R Z5684 u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2995,Z6883,Z2995,Z2995⟩⟩,⟨⟨Z284,(R (R Z4108 u76 76) u112 112),Z284,Z284⟩,⟨Z1267,Z5088,Z1267,Z1267⟩,⟨Z2300,(R Z5871 u112 112),Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R Z7047 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z483,(R Z4460 u120 120),Z483,Z483⟩,⟨(R u20 Z1409 20),(R Z5354 u102 102),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2514 49),(R Z6275 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z7228 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z723 u94 94),(R Z4810 u120 120),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1787,(R Z5489 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2743 113),(R Z6720 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,(R Z7442 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R Z7836 u44 44),(R u65 Z126 65)⟩,⟨Z1081,(R (R Z4993 u76 76) u102 102),Z1081,Z1081⟩,⟨Z2105,(R Z5785 u112 112),Z2105,Z2105⟩,⟨(R u63 Z3036 63),Z6922,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4182,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1297,(R Z5153 u112 112),Z1297,Z1297⟩,⟨Z2344,(R Z6012 u44 44),Z2344,Z2344⟩,⟨Z3211,Z7106,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z531 15),(R Z4680 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R Z5389 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R Z6452 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z7256 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4869 u102 102) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1845 104),(R Z5528 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6752 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3647,Z7588,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3978,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1118 88),(R (R Z5032 u76 76) u112 112),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2145,(R (R (R Z5811 u102 102) u112 112) u120 120),Z2145,Z2145⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6977 u44 44),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4294,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1330,(R Z5179 u112 112),Z1330,Z1330⟩,⟨Z2361,Z6095,Z2361,Z2361⟩,⟨(R u63 Z3238 63),Z7135,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4739 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R (R Z5412 u112 112) u120 120),Z1519,Z1519⟩,⟨Z2594,(R Z6519 u94 94),Z2594,Z2594⟩,⟨Z3491,Z7297,Z3491,Z3491⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4913 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1892,(R Z5574 u120 120),Z1892,Z1892⟩,⟨(R u127 Z2850 127),(R Z6788 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3706,Z7648,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z7665,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R Z5583 u112 112),Z1911,Z1911⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6816,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z201 1),Z3994,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1145,(R (R Z5037 u76 76) u106 106),Z1145,Z1145⟩,⟨Z2156,(R Z5816 u102 102),Z2156,Z2156⟩,⟨Z3101,(R (R Z6987 u44 44) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u104 Z392 104),Z4306,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5192,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2366,(R Z6127 u94 94),Z2366,Z2366⟩,⟨(R u63 Z3247 63),(R Z7163 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4747 u76 76) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5417,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6547,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3510,Z7331,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R (R Z7718 u44 44) u94 94),(R u65 Z31 65)⟩,⟨(R Z965 u84 84),(R Z4953 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1944,(R Z5643 u112 112),Z1944,Z1944⟩,⟨(R u113 Z2958 113),(R Z6838 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z262,(R Z4061 u76 76),Z262,Z262⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5074,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2236,(R (R Z5848 u106 106) u112 112),Z2236,Z2236⟩,⟨(R u63 Z3127 63),(R Z7030 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4370,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1390 u95 95),Z5335,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7196 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z704,(R Z4795 u112 112),Z704,Z704⟩,⟨Z1729,Z5471,Z1729,Z1729⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u120 120),Z6659,(R (R u116 (R Z2699 u84 84) 116) u120 120),(R (R u116 (R Z2699 u84 84) 116) u120 120)⟩,⟨Z3553,Z7387,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3849,(R Z7762 u44 44),(R u65 Z66 65)⟩,⟨Z1046,(R (R Z4976 u76 76) u120 120),Z1046,Z1046⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R Z5703 u112 112),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z3009,(R Z6902 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R Z295 u102 102),Z4130,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1286,(R Z5106 u102 102),Z1286,Z1286⟩,⟨Z2326,(R Z5963 u82 82),Z2326,Z2326⟩,⟨Z3194,(R Z7057 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R Z506 u76 76),(R Z4498 u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u96 Z1433 96),(R Z5373 u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2526 113),Z6319,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R (R Z7240 u82 82) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z732 15),(R Z4817 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1799,(R (R Z5503 u112 112) u120 120),Z1799,Z1799⟩,⟨Z2767,Z6730,Z2767,Z2767⟩,⟨Z3604,(R Z7481 u44 44),Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨Z1086,(R (R Z5012 u76 76) u102 102),Z1086,Z1086⟩,⟨Z2125,(R Z5794 u102 102),Z2125,Z2125⟩,⟨(R u127 Z3051 127),(R Z6935 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4262,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1302,(R (R Z5162 u102 102) u120 120),Z1302,Z1302⟩,⟨Z2350,(R Z6035 u82 82),Z2350,Z2350⟩,⟨(R Z3225 u94 94),Z7112,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4702,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5397 u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2547 49),(R Z6473 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,(R (R Z7278 u44 44) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4885 u106 106) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u116 Z1854 116),(R (R Z5555 u102 102) u112 112),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6763 u82 82),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3663,Z7595,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R Z7680 u44 44),(R u65 Z19 65)⟩,⟨(R u20 Z875 20),(R Z4940 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1920 u102 102),(R Z5595 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,Z6821,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),Z4026,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R (R Z5041 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2214 u44 44),(R Z5828 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u116 Z3108 116),Z6995,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4322,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1357,(R Z5318 u102 102),Z1357,Z1357⟩,⟨Z2370,Z6147,Z2370,Z2370⟩,⟨(R u127 Z3251 127),Z7169,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4752,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5428 u120 120),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2632 113),Z6563,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,Z7341,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3814,(R Z7728 u94 94),(R u1 Z37 1)⟩,⟨(R u20 Z972 20),(R (R Z4959 u76 76) u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1977,(R Z5649 u112 112),Z1977,Z1977⟩,⟨Z2978,Z6847,Z2978,Z2978⟩⟩,⟨⟨Z270,(R Z4070 u76 76),Z270,Z270⟩,⟨Z1236,Z5080,Z1236,Z1236⟩,⟨Z2241,(R Z5852 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7037 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z465,Z4418,Z465,Z465⟩,⟨(R u20 Z1396 20),Z5339,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6216 u44 44) u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3318,(R Z7201 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z712,Z4799,Z712,Z712⟩,⟨Z1737,(R (R Z5478 u102 102) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2719 49),(R Z6687 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,Z7413,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R Z7808 u44 44),Z88⟩,⟨Z1063,(R Z4983 u76 76),Z1063,Z1063⟩,⟨Z2083,(R (R Z5757 u102 102) u112 112),Z2083,Z2083⟩,⟨(R Z3015 u106 106),(R Z6911 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4154 u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1290,Z5113,Z1290,Z1290⟩,⟨Z2330,Z5984,Z2330,Z2330⟩,⟨Z3198,Z7067,Z3198,Z3198⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4606 u102 102) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1455,(R Z5382 u102 102),Z1455,Z1455⟩,⟨(R u113 Z2530 113),Z6412,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,(R (R Z7246 u82 82) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z738 15),Z4824,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1812,Z5508,Z1812,Z1812⟩,⟨Z2775,Z6736,Z2775,Z2775⟩,⟨Z3635,(R Z7573 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3884,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1096,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1096,Z1096⟩,⟨(R Z2133 u106 106),(R (R (R Z5799 u102 102) u106 106) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),Z6944,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,(R Z4278 u102 102),Z349,Z349⟩,⟨Z1306,(R Z5168 u112 112),Z1306,Z1306⟩,⟨Z2354,Z6063,Z2354,Z2354⟩,⟨(R Z3229 u94 94),Z7117,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4722 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1506,(R Z5402 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2551 49),Z6492,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R (R Z7285 u44 44) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R Z4890 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u116 Z1858 116),(R Z5562 u112 112),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u63 Z2814 63),Z6769,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3672,(R (R Z7638 u44 44) u94 94),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7689 u94 94),(R u65 Z23 65)⟩,⟨(R u20 Z879 20),(R (R Z4945 u76 76) u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1930,(R (R Z5622 u102 102) u120 120),Z1930,Z1930⟩,⟨(R u113 Z2940 113),Z6827,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4038 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R (R Z5048 u76 76) u120 120),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2219,(R Z5835 u120 120),Z2219,Z2219⟩,⟨(R u116 Z3112 116),Z7000,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4342 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R Z5324 u120 120),Z1366,Z1366⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6163,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3260 127),(R Z7178 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,(R Z4761 u106 106),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6587,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3533,(R Z7352 u94 94),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,Z7744,(R u1 Z41 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),(R (R Z4963 u76 76) u120 120),(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R u104 Z2006 104),(R (R Z5677 u102 102) u120 120),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2989,(R Z6874 u44 44),Z2989,Z2989⟩⟩,⟨⟨Z275,(R (R Z4096 u76 76) u106 106),Z275,Z275⟩,⟨Z1260,(R Z5085 u120 120),Z1260,Z1260⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5865 u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3163 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z475,(R Z4454 u112 112),Z475,Z475⟩,⟨(R u20 Z1403 20),(R Z5349 u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6232 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3323,(R (R Z7222 u44 44) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z720 u94 94),Z4805,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1762 u106 106),(R Z5484 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2733 113),(R Z6714 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,(R Z7434 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,Z7817,(R u65 Z116 65)⟩,⟨Z1074,(R (R Z4988 u76 76) u120 120),Z1074,Z1074⟩,⟨Z2093,(R (R Z5771 u106 106) u120 120),Z2093,Z2093⟩,⟨(R u63 Z3024 63),(R Z6916 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4173 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1294,(R Z5131 u106 106),Z1294,Z1294⟩,⟨Z2341,Z6007,Z2341,Z2341⟩,⟨Z3203,(R Z7096 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4661 u106 106) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R (R Z5386 u102 102) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z6432 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R (R Z7252 u44 44) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),(R Z4842 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,(R Z5518 u120 120),Z1818,Z1818⟩,⟨Z2779,Z6747,Z2779,Z2779⟩,⟨Z3642,(R (R Z7583 u44 44) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z174,(R Z3959 u112 112),Z174,Z174⟩,⟨(R u88 Z1105 88),(R (R Z5027 u76 76) u102 102),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2142,(R (R Z5803 u102 102) u112 112),Z2142,Z2142⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6971 u94 94),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4286 u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1317,(R (R Z5175 u106 106) u120 120),Z1317,Z1317⟩,⟨Z2358,(R Z6083 u44 44),Z2358,Z2358⟩,⟨(R u63 Z3235 63),Z7131,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4736 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1510,(R Z5408 u112 112),Z1510,Z1510⟩,⟨(R u113 Z2572 113),(R Z6511 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3464,(R Z7292 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z767 15),(R Z4906 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u116 Z1864 116),(R Z5570 u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u127 Z2846 127),Z6781,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,Z7644,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R (R Z7700 u44 44) u94 94),(R u65 Z27 65)⟩,⟨(R u20 Z925 20),(R (R Z4949 u76 76) u120 120),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1934,(R Z5629 u120 120),Z1934,Z1934⟩,⟨(R u113 Z2952 113),(R Z6833 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,(R Z4050 u76 76),Z247,Z247⟩,⟨Z1171,(R (R Z5054 u76 76) u120 120),Z1171,Z1171⟩,⟨Z2229,(R (R Z5843 u106 106) u112 112),Z2229,Z2229⟩,⟨Z3116,Z7015,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z441 65),(R Z4358 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z5330,Z1375,Z1375⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z6192 u82 82) u94 94),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3267 63),(R Z7187 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z693,Z4789,Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5450 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u120 120),Z6615,(R (R u116 (R Z2695 u84 84) 116) u120 120),(R (R u116 (R Z2695 u84 84) 116) u120 120)⟩,⟨Z3539,Z7360,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,Z7755,(R u1 Z45 1)⟩,⟨Z1031,(R Z4969 u76 76),Z1031,Z1031⟩,⟨(R u104 Z2013 104),(R (R Z5689 u106 106) u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2998,(R Z6884 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z285,(R (R Z4110 u76 76) u120 120),Z285,Z285⟩,⟨Z1274,(R Z5093 u102 102),Z1274,Z1274⟩,⟨Z2313,(R Z5872 u120 120),Z2313,Z2313⟩,⟨Z3175,(R (R Z7048 u44 44) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z484,Z4462,Z484,Z484⟩,⟨Z1410,(R Z5356 u106 106),Z1410,Z1410⟩,⟨(R u49 Z2515 49),(R Z6276 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R (R Z7233 u44 44) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),Z4811,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1788,(R (R Z5490 u106 106) u112 112),Z1788,Z1788⟩,⟨(R u113 Z2744 113),Z6721,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,Z7445,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,Z7839,(R u65 Z127 65)⟩,⟨Z1082,(R (R Z4995 u76 76) u106 106),Z1082,Z1082⟩,⟨Z2108,(R Z5787 u120 120),Z2108,Z2108⟩,⟨(R u63 Z3037 63),Z6924,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4186,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1298,(R Z5157 u102 102),Z1298,Z1298⟩,⟨Z2345,Z6015,Z2345,Z2345⟩,⟨Z3214,(R Z7107 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),(R Z4682 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R Z5390 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6455,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R (R Z7267 u44 44) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4872 u102 102) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1849 104),(R Z5544 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2801 u120 120),(R (R Z6753 u82 82) u94 94),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3649,Z7589,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3986,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5033 u76 76) u120 120),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2146,(R (R Z5812 u102 102) u112 112),Z2146,Z2146⟩,⟨(R (R Z3096 u44 44) u52 52),Z6978,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4298 u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5183 u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2362,(R Z6103 u82 82),Z2362,Z2362⟩,⟨(R u63 Z3239 63),Z7136,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4742 u76 76) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1520,(R Z5413 u112 112),Z1520,Z1520⟩,⟨(R u49 Z2606 49),(R Z6527 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3493,Z7305,Z3493,Z3493⟩⟩,⟨⟨Z811,(R (R Z4914 u76 76) u106 106),Z811,Z811⟩,⟨Z1893,Z5575,Z1893,Z1893⟩,⟨(R u127 Z2852 127),Z6791,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3710,Z7650,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R Z7673 u44 44),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4937 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,(R Z5584 u120 120),Z1912,Z1912⟩,⟨(R (R Z2883 u24 24) u40 40),Z6817,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3998,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z5038 u76 76) u106 106) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2159 u44 44),(R (R Z5819 u106 106) u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u116 Z3105 116),(R Z6990 u94 94),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u88 Z393 88),Z4310,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1341,Z5313,Z1341,Z1341⟩,⟨Z2367,Z6131,Z2367,Z2367⟩,⟨(R u127 Z3248 127),(R Z7165 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4748 u76 76) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5422 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6551 u44 44),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3515,(R Z7332 u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,(R (R Z7723 u44 44) u94 94),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z4956 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1946 u40 40),(R Z5644 u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2961,Z6840,Z2961,Z2961⟩⟩,⟨⟨Z263,(R Z4062 u76 76),Z263,Z263⟩,⟨(R u96 (R u88 Z1222 88) 96),Z5075,(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2237,(R (R Z5849 u106 106) u112 112),Z2237,Z2237⟩,⟨(R u63 Z3128 63),Z7032,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4374,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1392 u95 95),(R Z5336 u112 112),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6203 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7197 u44 44) u82 82),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z706,(R Z4796 u120 120),Z706,Z706⟩,⟨Z1734,(R Z5473 u102 102),Z1734,Z1734⟩,⟨Z2700,Z6667,Z2700,Z2700⟩,⟨Z3557,(R Z7388 u44 44),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7764,(R u65 Z68 65)⟩,⟨Z1048,(R Z4977 u76 76),Z1048,Z1048⟩,⟨(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R Z5704 u112 112),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120)⟩,⟨(R Z3012 u106 106),(R (R Z6906 u82 82) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z296 u102 102),Z4134,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1287,(R Z5108 u106 106),Z1287,Z1287⟩,⟨Z2327,(R Z5964 u82 82),Z2327,Z2327⟩,⟨Z3195,Z7058,Z3195,Z3195⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4502 u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5378 u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),Z6343,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R (R Z7242 u82 82) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z734 15),(R Z4819 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1800,(R Z5504 u112 112),Z1800,Z1800⟩,⟨Z2768,(R Z6731 u82 82),Z2768,Z2768⟩,⟨Z3613,Z7484,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1093,(R (R Z5014 u76 76) u106 106),Z1093,Z1093⟩,⟨Z2128,(R (R Z5796 u102 102) u106 106),Z2128,Z2128⟩,⟨(R u127 Z3056 127),Z6936,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4266,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1303,(R Z5163 u102 102),Z1303,Z1303⟩,⟨Z2351,Z6043,Z2351,Z2351⟩,⟨(R Z3226 u94 94),(R Z7113 u44 44),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4714 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5399 u106 106) u112 112),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2548 49),(R Z6475 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,(R Z7279 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4886 u106 106) u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 Z1855 104),(R (R Z5556 u102 102) u120 120),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2806,Z6764,Z2806,Z2806⟩,⟨Z3665,Z7596,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R Z7681 u44 44),(R u65 Z20 65)⟩,⟨(R u20 Z876 20),(R Z4942 u76 76),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z1922 u102 102),(R Z5617 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),Z6823,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R (R Z5044 u76 76) u120 120),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2215,(R (R Z5832 u112 112) u120 120),Z2215,Z2215⟩,⟨Z3109,(R Z6996 u44 44),Z3109,Z3109⟩⟩,⟨⟨Z406,(R Z4334 u102 102),Z406,Z406⟩,⟨Z1362,Z5319,Z1362,Z1362⟩,⟨Z2371,(R Z6151 u44 44),Z2371,Z2371⟩,⟨(R u127 Z3253 127),(R Z7173 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4753,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5429,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2633 113),Z6571,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3527,Z7342,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7732 u94 94),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R Z4960 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2001 u40 40),(R Z5650 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2981,(R Z6858 u44 44),Z2981,Z2981⟩⟩,⟨⟨Z271,(R Z4074 u76 76),Z271,Z271⟩,⟨Z1247,(R Z5081 u106 106),Z1247,Z1247⟩,⟨Z2276,(R Z5853 u112 112),Z2276,Z2276⟩,⟨(R u127 Z3153 127),(R Z7038 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z470,Z4422,Z470,Z470⟩,⟨Z1397,(R Z5345 u106 106),Z1397,Z1397⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6219 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3320,(R Z7215 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z715,Z4800,Z715,Z715⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5479 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2727 113),(R Z6688 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,(R Z7423 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R Z7810 u44 44),(R u1 Z92 1)⟩,⟨Z1070,(R (R Z4984 u76 76) u106 106),Z1070,Z1070⟩,⟨Z2084,(R (R Z5758 u102 102) u120 120),Z2084,Z2084⟩,⟨(R Z3016 u106 106),(R (R Z6912 u44 44) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z300,(R Z4161 u106 106),Z300,Z300⟩,⟨Z1291,(R Z5118 u102 102),Z1291,Z1291⟩,⟨Z2338,Z5991,Z2338,Z2338⟩,⟨Z3199,Z7070,Z3199,Z3199⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4610 u102 102) u120 120),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1456,(R (R Z5383 u102 102) u106 106),Z1456,Z1456⟩,⟨(R u113 Z2531 113),Z6419,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,(R (R Z7247 u82 82) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z739 15),Z4825,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1813,(R Z5512 u102 102),Z1813,Z1813⟩,⟨Z2776,(R Z6737 u94 94),Z2776,Z2776⟩,⟨Z3637,Z7577,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,⟨(R Z1098 u24 24),(R (R Z5024 u76 76) u102 102),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z5800 u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),Z6945,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,(R Z4280 u102 102),Z353,Z353⟩,⟨Z1307,(R Z5172 u106 106),Z1307,Z1307⟩,⟨Z2355,Z6067,Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R Z7118 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4726 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1507,(R Z5404 u112 112),Z1507,Z1507⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6495 u94 94),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3458,(R (R Z7286 u44 44) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z762 15),(R Z4894 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z5566 u106 106),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u63 Z2815 63),(R Z6774 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,(R Z7639 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R Z7692 u44 44) u94 94),(R u65 Z24 65)⟩,⟨Z889,(R Z4946 u76 76),Z889,Z889⟩,⟨Z1931,(R Z5623 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2943 113),Z6828,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4040 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2223,(R Z5836 u120 120),Z2223,Z2223⟩,⟨Z3113,(R Z7011 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z434 65),Z4346,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z5325,Z1369,Z1369⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6171 u82 82),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7180 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z689,(R Z4764 u112 112),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5439 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2681 116),Z6595,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3534,Z7354,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7746,(R u1 Z42 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R Z4964 u76 76),(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R u104 Z2007 104),(R Z5679 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2990,(R Z6876 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z276,(R Z4102 u76 76),Z276,Z276⟩,⟨Z1262,Z5086,Z1262,Z1262⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z5869 u112 112) u120 120),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R Z7043 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z478,(R Z4456 u112 112),Z478,Z478⟩,⟨Z1404,Z5350,Z1404,Z1404⟩,⟨(R u49 Z2510 49),Z6243,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7226 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R Z721 u94 94),(R Z4806 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5486,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2738 113),Z6716,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,(R (R Z7439 u44 44) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R Z7833 u44 44),(R u65 Z117 65)⟩,⟨Z1075,(R Z4989 u76 76),Z1075,Z1075⟩,⟨Z2102,(R Z5775 u112 112),Z2102,Z2102⟩,⟨(R u63 Z3025 63),Z6917,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4174 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1295,(R Z5134 u112 112),Z1295,Z1295⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨Z3208,Z7097,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4662 u106 106) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1471,(R (R Z5387 u102 102) u120 120),Z1471,Z1471⟩,⟨(R u113 Z2535 113),Z6443,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z7253 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),(R Z4859 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1822,Z5520,Z1822,Z1822⟩,⟨Z2788,(R Z6749 u82 82),Z2788,Z2788⟩,⟨Z3644,(R Z7586 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3974 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1106 88),(R (R Z5028 u76 76) u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2143,(R (R Z5807 u102 102) u112 112),Z2143,Z2143⟩,⟨(R Z3093 u52 52),Z6972,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4287 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1318,(R Z5176 u106 106),Z1318,Z1318⟩,⟨Z2359,(R Z6084 u44 44),Z2359,Z2359⟩,⟨(R u63 Z3236 63),(R Z7132 u44 44),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z618,(R Z4737 u76 76),Z618,Z618⟩,⟨Z1517,(R Z5409 u120 120),Z1517,Z1517⟩,⟨(R u113 Z2573 113),(R (R Z6515 u44 44) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,Z7294,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),(R Z4908 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R Z5571 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z6782 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3699,Z7646,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R Z7707 u44 44) u94 94),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),(R Z4950 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1941,(R (R Z5634 u106 106) u112 112),Z1941,Z1941⟩,⟨(R u113 Z2953 113),(R (R Z6834 u44 44) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z251,(R Z4057 u76 76),Z251,Z251⟩,⟨(R Z1181 u95 95),(R (R Z5055 u76 76) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2230,(R (R Z5844 u106 106) u120 120),Z2230,Z2230⟩,⟨(R u116 Z3117 116),Z7026,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4360 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R Z5331 u102 102),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7190 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,(R Z4790 u102 102),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5451 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u116 (R Z2696 u84 84) 116) u120 120),Z6623,(R (R u116 (R Z2696 u84 84) 116) u120 120),(R (R u116 (R Z2696 u84 84) 116) u120 120)⟩,⟨Z3540,Z7361,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,Z7758,(R u65 Z62 65)⟩,⟨Z1032,(R (R Z4970 u76 76) u102 102),Z1032,Z1032⟩,⟨Z2029,(R (R Z5690 u106 106) u120 120),Z2029,Z2029⟩,⟨Z3002,Z6889,Z3002,Z3002⟩⟩,⟨⟨Z287,(R (R Z4112 u76 76) u120 120),Z287,Z287⟩,⟨Z1282,(R Z5095 u106 106),Z1282,Z1282⟩,⟨Z2317,Z5955,Z2317,Z2317⟩,⟨Z3177,(R Z7051 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z485,Z4466,Z485,Z485⟩,⟨(R u20 Z1414 20),(R Z5359 u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2518 49),Z6279,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3335,(R Z7236 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z728 15),Z4812,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,(R (R Z5491 u106 106) u120 120),Z1791,Z1791⟩,⟨(R u113 Z2745 113),Z6723,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3598,(R Z7448 u44 44),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R Z7844 u44 44),(R u65 Z128 65)⟩,⟨Z1083,(R (R Z4998 u76 76) u112 112),Z1083,Z1083⟩,⟨Z2109,(R (R Z5789 u102 102) u106 106),Z2109,Z2109⟩,⟨(R u127 Z3045 127),(R Z6927 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4254,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1299,(R (R Z5158 u102 102) u106 106),Z1299,Z1299⟩,⟨Z2347,Z6023,Z2347,Z2347⟩,⟨Z3215,Z7108,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),Z4686,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R Z5393 u112 112),Z1493,Z1493⟩,⟨(R u113 Z2540 113),Z6456,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3433,(R Z7268 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z750 79),(R Z4874 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5551 u102 102),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6754 u82 82),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3651,Z7591,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3988,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R Z5034 u76 76),Z1129,Z1129⟩,⟨Z2153,(R (R Z5813 u102 102) u112 112),Z2153,Z2153⟩,⟨(R (R Z3097 u44 44) u52 52),Z6980,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4300 u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5187 u112 112) u120 120),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2363,(R Z6104 u82 82),Z2363,Z2363⟩,⟨(R u63 Z3241 63),(R Z7158 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4744 u76 76) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1521 u32 32),(R Z5414 u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2608 49),(R Z6532 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3495,(R Z7321 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4915 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,Z5579,Z1894,Z1894⟩,⟨(R Z2855 u120 120),(R Z6807 u94 94),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3716,Z7651,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28072 ok28072)
