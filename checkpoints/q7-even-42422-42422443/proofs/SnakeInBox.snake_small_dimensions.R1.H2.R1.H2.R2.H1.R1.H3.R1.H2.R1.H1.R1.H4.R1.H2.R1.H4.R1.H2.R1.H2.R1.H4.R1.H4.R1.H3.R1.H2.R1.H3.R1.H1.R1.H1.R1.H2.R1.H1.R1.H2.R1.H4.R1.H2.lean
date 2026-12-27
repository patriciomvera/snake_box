import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s23421 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8855139796094808195088) (lf 90119) (lf 90119)) (node (lf 16040452267) (lf 1004413777510744084) (lf 16040452267) (lf 16040452267)) (node (lf 8389402717) (lf 9002983966861419020308) (lf 8389402717) (lf 8389402717)) (lf 3375385)) (node (node (lf 24740957921293) (lf 1135020364117164056) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524279119897) (lf 972888576562495562) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040911015) (lf 990885382684540970) (lf 16040911015) (lf 16040911015)) (lf 3473755)) (node (node (lf 810733704834072708) (lf 113261777895476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 761931) (lf 972852292208754696) (lf 761931) (lf 761931)) (node (lf 1990771) (lf 118754235842640) (lf 1990771) (lf 1990771)) (lf 107214463729688)) (node (node (lf 1269903) (lf 8855446061760190873654) (lf 1269903) (lf 1269903)) (node (lf 103367511432038939215052822) (lf 972854491232206860) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8255135803) (lf 927848737299611694))) (node (node (node (lf 1597587) (lf 7896017190651223769104) (lf 1597587) (lf 1597587)) (node (lf 100617462112403) (lf 122606553006116) (lf 100617462112403) (lf 100617462112403)) (node (lf 138553297944732) (lf 9002776810074652622884) (lf 138553297944732) (lf 138553297944732)) (lf 3260709)) (node (node (lf 5301739535) (lf 113260167282716) (lf 5301739535) (lf 5301739535)) (node (lf 2072763) (lf 129757338239056) (lf 2072763) (lf 2072763)) (node (lf 16846266603) (lf 1098976173398753330) (lf 16846266603) (lf 16846266603)) (lf 3211625)) (node (node (lf 84628054144109948558278664) (lf 123157785346106) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 100949364644900102929432590) (lf 8707529812508821061644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566579) (lf 9003002018643323879512) (lf 8389566579) (lf 8389566579)) (lf 878301993364799516)) (node (node (lf 1351843) (lf 1117024662405972080) (lf 1351843) (lf 1351843)) (node (lf 1777753) (lf 738671706507608084) (lf 1777753) (lf 1777753)) (lf 14020102025498824900700) (lf 1008913531129298998))) (node (node (node (lf 11208351879) (lf 109961631989784) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 1004423674591936554) (lf 64325255864341) (lf 64325255864341)) (node (lf 106390194929471083827036192) (lf 90166933454884) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3522869)) (node (node (lf 10035389073414974177288) (lf 8265069172313467502620) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1468229559387799623) (lf 1099000919121363032) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 8389500973) (lf 1098993765584617528) (lf 8389500973) (lf 8389500973)) (lf 3375485)) (node (node (lf 1286173) (lf 119861129461846) (lf 1286173) (lf 1286173)) (node (lf 7584096337) (lf 7969741114352389636108) (lf 7584096337) (lf 7584096337)) (lf 2023543) (lf 12483584058)) (node (node (lf 10847144912192639614982) (lf 9298276029010826690656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 136354476007638) (lf 7748434233061047418900) (lf 136354476007638) (lf 136354476007638)) (lf 115457138689183988937637950) (lf 131954818703472))) (node (node (node (lf 109960827576454) (lf 95660598984728) (lf 109960827576454) (lf 109960827576454)) (node (lf 65424767508519) (lf 129757338239032) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925315) (lf 990883183661285414) (lf 1925315) (lf 1925315)) (lf 3391821)) (node (node (lf 12013756563) (lf 15033172012) (lf 12013756563) (lf 12013756563)) (node (lf 14497161414) (lf 6051198663690790535176) (lf 14497161414) (lf 14497161414)) (node (lf 16175194343) (lf 990902974870585418) (lf 16175194343) (lf 16175194343)) (lf 13087408144)) (node (node (lf 14832345237) (lf 117661166649388) (lf 14832345237) (lf 14832345237)) (node (lf 761939) (lf 76971183112204) (lf 761939) (lf 761939)) (lf 66528440295481) (lf 16912769148)) (node (node (lf 1053944579064422562) (lf 945832893937762316) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9224371956933029675210) (lf 7748542319452104507412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3285391) (lf 1080987066810892384)))) (node (node (node (node (lf 1138821) (lf 100065222246416) (lf 1138821) (lf 1138821)) (node (lf 131403384971407) (lf 1004421474092253204) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057693) (lf 9003074038853966594068) (lf 68725987057693) (lf 68725987057693)) (lf 3375389)) (node (node (lf 86321394720907) (lf 1117010363385823256) (lf 86321394720907) (lf 86321394720907)) (node (lf 11585104751532957909034) (lf 1062960569982378058) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1108016365720617126) (lf 9003001993354556440618) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375457)) (node (node (lf 5838675991) (lf 131953475846196) (lf 5838675991) (lf 5838675991)) (node (lf 761937) (lf 972852292208951304) (lf 761937) (lf 761937)) (node (lf 8255332403) (lf 1062970465587003472) (lf 8255332403) (lf 8255332403)) (lf 113262784528408)) (node (node (lf 1826959) (lf 1008919579651211342) (lf 1826959) (lf 1826959)) (node (lf 119311441748119) (lf 1098955282677628940) (lf 119311441748119) (lf 119311441748119)) (lf 16980598971) (lf 1080971124630487086))) (node (node (node (lf 11074084997) (lf 7600896307069098344464) (lf 11074084997) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 990882084351082532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778331) (lf 8707664933691781955620) (lf 778331) (lf 778331)) (lf 3309863)) (node (node (lf 11745239183) (lf 131951865233436) (lf 11745239183) (lf 11745239183)) (node (lf 1482909) (lf 990907373118521426) (lf 1482909) (lf 1482909)) (node (lf 16040943787) (lf 972888576092618808) (lf 16040943787) (lf 16040943787)) (lf 3408241)) (node (node (lf 84628054252200188107194376) (lf 13826064462) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 131405532684431) (lf 6567779557548658819084) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566517) (lf 9003074078436385194076) (lf 8389566517) (lf 8389566517)) (lf 981891931620196380)) (node (node (lf 1351717) (lf 9298239990318203011150) (lf 1351717) (lf 1351717)) (node (lf 66526963769431) (lf 738671709728833556) (lf 66526963769431) (lf 66526963769431)) (lf 16980599005) (lf 963877535123947578))) (node (node (node (lf 13356032135) (lf 11677319192) (lf 13356032135) (lf 13356032135)) (node (lf 12148170901) (lf 1062947375842844722) (lf 12148170901) (lf 12148170901)) (node (lf 876647) (lf 9002956954059747770404) (lf 876647) (lf 876647)) (lf 3359035)) (node (node (lf 9731956877) (lf 9298122869240100470812) (lf 9731956877) (lf 9731956877)) (node (lf 127007486189767) (lf 1098999263142862940) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135039063399416036) (lf 1098997064119550008) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473789)) (node (node (lf 10478164982626875818004) (lf 138552827412566) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12396716473473078771728) (lf 7305676342096147333132) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16712130803) (lf 1638595)) (node (node (lf 1035927981531652258) (lf 1004418174752014344) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 104576584825608357357961242) (lf 891794094777892884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023663) (lf 981897981551394894))) (node (node (node (lf 5033517067) (lf 117653515894808) (lf 5033517067) (lf 5033517067)) (node (lf 100617327796375) (lf 108858027147334) (lf 100617327796375) (lf 100617327796375)) (node (lf 1597603) (lf 9002956955159259398182) (lf 1597603) (lf 1597603)) (lf 3457359)) (node (node (lf 1220629) (lf 98967723868206) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 8707529810309797806088) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 8117513259410799607882) (lf 16040943791) (lf 16040943791)) (lf 963877532305375248)) (node (node (lf 270359) (lf 1008923970718318636) (lf 270359) (lf 270359)) (node (lf 761945) (lf 1062926485121597452) (lf 761945) (lf 761945)) (lf 66527500640313) (lf 107214866432044)) (node (node (lf 24741897609229) (lf 1004423672578670604) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956382669815962) (lf 972858889278717972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3350935) (lf 1117024662070427760)))) (node (node (node (node (lf 1138823) (lf 123154966773776) (lf 1138823) (lf 1138823)) (node (lf 1974447) (lf 1062930883168428052) (lf 1974447) (lf 1974447)) (node (lf 8389369885) (lf 6567806592340562624548) (lf 8389369885) (lf 8389369885)) (lf 3490077)) (node (node (lf 79174300680324) (lf 1135030259721961496) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824091) (lf 115455096930384) (lf 12550824091) (lf 12550824091)) (node (lf 197920146980969) (lf 972875381952938034) (lf 197920146980969) (lf 197920146980969)) (lf 3490145)) (node (node (lf 12282159239) (lf 117659958689846) (lf 12282159239) (lf 12282159239)) (node (lf 893021) (lf 6051198665889813790732) (lf 893021) (lf 893021)) (node (lf 16443662547) (lf 1099008059235991632) (lf 16443662547) (lf 16443662547)) (lf 123158389325848)) (node (node (lf 6509830173) (lf 1080981571735781462) (lf 6509830173) (lf 6509830173)) (node (lf 135804116164807) (lf 972854492306014220) (lf 135804116164807) (lf 135804116164807)) (lf 9298289549712696230074) (lf 963877534721294388))) (node (node (node (lf 738671712145571973) (lf 1117002668415320080) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 31339638579237) (lf 122606687027238) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827035) (lf 990882084149461028) (lf 1827035) (lf 1827035)) (lf 3457325)) (node (node (lf 11745222791) (lf 109961632120860) (lf 11745222791) (lf 11745222791)) (node (lf 138550948823196) (lf 1062964968028889170) (lf 138550948823196) (lf 138550948823196)) (node (lf 9224444023324234301610) (lf 120952453726264) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539313)) (node (node (lf 6107389979) (lf 16107765872) (lf 6107389979) (lf 6107389979)) (node (lf 1071978770998018190) (lf 7969732107153134878732) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104933028021) (lf 1335340)) (node (node (lf 125906229436549) (lf 9298140915524447191126) (lf 125906229436549) (lf 125906229436549)) (node (lf 6510288921) (lf 8707610881700160389140) (lf 6510288921) (lf 6510288921)) (lf 16980484317) (lf 1135014320964337722))) (node (node (node (lf 145137145552902) (lf 1638424) (lf 145137145552902) (lf 145137145552902)) (node (lf 134702322573461) (lf 1099000916571226162) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990885) (lf 1062939679261524004) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 1204243) (lf 9298275991627431346204) (lf 1204243) (lf 1204243)) (node (lf 127008023109831) (lf 1099008066416705644) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168868) (lf 1099008059235991608) (lf 138554573168868) (lf 138554573168868)) (lf 3383707)) (node (node (lf 86322065875085) (lf 131956428636256) (lf 86322065875085) (lf 86322065875085)) (node (lf 7718199315) (lf 765688909446594572) (lf 7718199315) (lf 7718199315)) (lf 16577880279) (lf 14362894422)) (node (node (lf 1400875) (lf 1004392886252634124) (lf 1400875) (lf 1400875)) (node (lf 121510733439131) (lf 972858889278521364) (lf 121510733439131) (lf 121510733439131)) (lf 8658067577) (lf 1135020368882270286))) (node (node (node (lf 13624254603) (lf 138546786959384) (lf 13624254603) (lf 13624254603)) (node (lf 100617260679318) (lf 990900776048754758) (lf 100617260679318) (lf 100617260679318)) (node (lf 16443547813) (lf 9002812842170206535722) (lf 16443547813) (lf 16443547813)) (lf 3293523)) (node (node (lf 3557007381) (lf 117659421818926) (lf 3557007381) (lf 3557007381)) (node (lf 120410416439435) (lf 738665111048454152) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 8707854105766852788298) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1080971122617221136)) (node (node (lf 221199) (lf 1117015860944044076) (lf 221199) (lf 221199)) (node (lf 958557) (lf 9002902897670079692812) (lf 958557) (lf 958557)) (lf 136905708437720) (lf 117660831105068)) (node (node (lf 1351139264859291684) (lf 1098955282677751820) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 53332555816989) (lf 1098959680724140052) (lf 53332555816989) (lf 53332555816989)) (lf 3211529) (lf 9663873040)))) (node (node (node (node (lf 1204363) (lf 810727101253910544) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 1004393987374891044) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 7969759141945038684196) (lf 139103322218653) (lf 139103322218653)) (lf 3473695)) (node (node (lf 1171471) (lf 98966515908636) (lf 1171471) (lf 1171471)) (node (lf 138001260109979) (lf 120952655151184) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449960491) (lf 9002920932959310135346) (lf 7449960491) (lf 7449960491)) (lf 3260771)) (node (node (lf 31337759285257) (lf 138550679928886) (lf 31337759285257) (lf 31337759285257)) (node (lf 12249124504285802479628) (lf 666609716033650700) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16846315731) (lf 8707854110164899299410) (lf 16846315731) (lf 16846315731)) (lf 10940022812)) (node (node (lf 303139) (lf 1117012567778066522) (lf 303139) (lf 303139)) (node (lf 8191327264458147414166) (lf 1062926485121990668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020102025499227619436) (lf 109964250497078))) (node (node (node (lf 9597689991) (lf 9150666003643397701648) (lf 9597689991) (lf 9597689991)) (node (lf 64324987412517) (lf 1004421475300212774) (lf 64324987412517) (lf 64324987412517)) (node (lf 106390194929471084095537232) (lf 891802891542118436) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162419)) (node (node (lf 1187857) (lf 7600896313666168111132) (lf 1187857) (lf 1187857)) (node (lf 1630403) (lf 990910671653404760) (lf 1630403) (lf 1630403)) (node (lf 7315742765) (lf 972892974139195448) (lf 7315742765) (lf 7315742765)) (lf 3449251)) (node (node (lf 14698111123) (lf 123159127523406) (lf 14698111123) (lf 14698111123)) (node (lf 5436465169) (lf 9002749775282748817420) (lf 5436465169) (lf 5436465169)) (lf 1135043461982863540) (lf 12080930868)) (node (node (lf 1026919682161262724) (lf 9150666044325327929434) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 136904298930391) (lf 765693305882492948) (lf 136904298930391) (lf 136904298930391)) (lf 1007727) (lf 119860190535770))) (node (node (node (lf 79174032212100) (lf 15033171992) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702322458773) (lf 6375997496) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990887) (lf 91264834273318) (lf 1990887) (lf 1990887)) (lf 3293511)) (node (node (lf 12013707411) (lf 12482723884) (lf 12013707411) (lf 12013707411)) (node (lf 8486430125394151096454) (lf 630578719991365640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211023) (lf 9003002008747719229510) (lf 7584211023) (lf 7584211023)) (lf 3506559)) (node (node (lf 121506572230797) (lf 138554572243056) (lf 121506572230797) (lf 121506572230797)) (node (lf 1089988771729391762) (lf 801717704855011340) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16577650871) (lf 16107462768)) (node (node (lf 90068884532266470469812234) (lf 909804096918732812) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003407855819) (lf 1098959680723943444) (lf 138003407855819) (lf 138003407855819)) (lf 8658034785) (lf 1117010368419266646))) (node (node (node (lf 13624369291) (lf 123158724870168) (lf 13624369291) (lf 13624369291)) (node (lf 1107986125593821334) (lf 111057050402890) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7047274535) (lf 93465468141610) (lf 7047274535) (lf 7047274535)) (lf 3424599)) (node (node (lf 810733704834072708) (lf 138550143057966) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1053962173196812426) (lf 8707628889501600137224) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 990907372917112912) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 2953076760)) (node (node (lf 778263) (lf 1080973873812209716) (lf 778263) (lf 778263)) (node (lf 48934106587207) (lf 8117477196528920117260) (lf 48934106587207) (lf 48934106587207)) (lf 16712106200) (lf 138549404860460)) (node (node (lf 1433647) (lf 1004396185324437524) (lf 1433647) (lf 1433647)) (node (lf 8389369947) (lf 9002956945263654748180) (lf 8389369947) (lf 8389369947)) (lf 3457297) (lf 6641530507245635469328))))) (node (node (node (node (node (lf 155655) (lf 9664036880) (lf 155655) (lf 155655)) (node (lf 11745419407) (lf 81370236452884) (lf 11745419407) (lf 11745419407)) (node (lf 6510321693) (lf 9003001981259928535060) (lf 6510321693) (lf 6510321693)) (lf 3408153)) (node (node (lf 1946296333) (lf 981902372551442456) (lf 1946296333) (lf 1946296333)) (node (lf 11511308765289750364184) (lf 990902975072010314) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16577781959) (lf 1062942977796210730) (lf 16577781959) (lf 16577781959)) (lf 3490139)) (node (node (lf 98966516703364) (lf 117659824472116) (lf 98966516703364) (lf 98966516703364)) (node (lf 893003) (lf 74773770469384) (lf 893003) (lf 893003)) (node (lf 7852679251) (lf 1062968266563715152) (lf 7852679251) (lf 7852679251)) (lf 107214597963800)) (node (node (lf 1826971) (lf 9150666026733141884986) (lf 1826971) (lf 1826971)) (node (lf 103367511432038389123694614) (lf 990868890010124300) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16980599027) (lf 963877534318641198))) (node (node (node (lf 7158066364012550996100) (lf 8043591143241168617488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619585683) (lf 945846088077295652) (lf 102816619585683) (lf 102816619585683)) (node (lf 138553499295900) (lf 801730897383931940) (lf 138553499295900) (lf 138553499295900)) (lf 3309861)) (node (node (lf 5301985295) (lf 117658213859356) (lf 5301985295) (lf 5301985295)) (node (lf 12550840477) (lf 134148203995216) (lf 12550840477) (lf 12550840477)) (node (lf 15906726091) (lf 9003074055346641010738) (lf 15906726091) (lf 15906726091)) (lf 3309929)) (node (node (lf 84628054252200188107210772) (lf 131953878499386) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 131405532717255) (lf 9002677717688710758412) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389599349) (lf 1062968266563846232) (lf 8389599349) (lf 8389599349)) (lf 878304192388087836)) (node (node (lf 1368227) (lf 1135039060915486832) (lf 1368227) (lf 1368227)) (node (lf 6510288983) (lf 738671708118220820) (lf 6510288983) (lf 6510288983)) (lf 139105067245805) (lf 1080971125167358006))) (node (node (node (lf 13355835527) (lf 963856087935844376) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 1062972119015325738) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709958095064) (lf 1062939679261327396) (lf 123709958095064) (lf 123709958095064)) (lf 3359031)) (node (node (lf 10035389081661512728588) (lf 8855364982673246896156) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1468229558850871302) (lf 120953259155548) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 139104396091627) (lf 990910671452045368) (lf 139104396091627) (lf 139104396091627)) (lf 3391869)) (node (node (lf 51129237020685) (lf 123159664394326) (lf 51129237020685) (lf 51129237020685)) (node (lf 6510223377) (lf 8117315066942334484492) (lf 6510223377) (lf 6510223377)) (lf 8121147479) (lf 13087752250)) (node (node (lf 100617059360903) (lf 9298276037806919712880) (lf 100617059360903) (lf 100617059360903)) (node (lf 136354006221000) (lf 8117369114535909539860) (lf 136354006221000) (lf 136354006221000)) (lf 2056439) (lf 136352865214584))) (node (node (node (lf 109960827576452) (lf 98959536521240) (lf 109960827576452) (lf 109960827576452)) (node (lf 65424633258023) (lf 134155384815672) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925283) (lf 91266445082662) (lf 1925283) (lf 1925283)) (lf 3490125)) (node (node (lf 14161240211) (lf 16107044908) (lf 14161240211) (lf 14161240211)) (node (lf 118760746303624) (lf 666607515399782408) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175194319) (lf 1062960569982255178) (lf 16175194319) (lf 16175194319)) (lf 878300893047848976)) (node (node (lf 14832345229) (lf 119860189937708) (lf 14832345229) (lf 14832345229)) (node (lf 958547) (lf 972854491232010252) (lf 958547) (lf 958547)) (lf 66528306077785) (lf 16913031292)) (node (node (lf 1053937981793255562) (lf 1004418175020449804) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191345281055680184474) (lf 8117477200926966628372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293443) (lf 1080987068958376032)))) (node (node (node (node (lf 1204357) (lf 102264245534736) (lf 1204357) (lf 1204357)) (node (lf 131403384938639) (lf 990873288258060308) (lf 131403384938639) (lf 131403384938639)) (node (lf 1024093) (lf 6272640672762163413028) (lf 1024093) (lf 1024093)) (lf 3391773)) (node (node (lf 86321394720901) (lf 1135024762163740696) (lf 86321394720901) (lf 86321394720901)) (node (lf 11585104751532957909018) (lf 1062972121162809418) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66528037642343) (lf 1062942977796407338) (lf 66528037642343) (lf 66528037642343)) (lf 3408225)) (node (node (lf 5838921751) (lf 136351522422836) (lf 5838921751) (lf 5838921751)) (node (lf 893009) (lf 990866690986868744) (lf 893009) (lf 893009)) (node (lf 7718199347) (lf 1098999263142838352) (lf 7718199347) (lf 7718199347)) (lf 117658683621400)) (node (node (lf 122056126677134) (lf 1117005970708299854) (lf 122056126677134) (lf 122056126677134)) (node (lf 135804250415303) (lf 8117513225325939146764) (lf 135804250415303) (lf 135804250415303)) (lf 16846315739) (lf 878301994975412276))) (node (node (node (lf 10000375941) (lf 9297996761853464100880) (lf 10000375941) (lf 10000375941)) (node (lf 8929061900174174208146) (lf 1062972118612672548) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778327) (lf 9002812838871671652388) (lf 778327) (lf 778327)) (lf 3326247)) (node (node (lf 13892722831) (lf 136349911810076) (lf 13892722831) (lf 13892722831)) (node (lf 2072757) (lf 1004423677276291154) (lf 2072757) (lf 2072757)) (node (lf 16846250187) (lf 1062960569982206008) (lf 16846250187) (lf 16846250187)) (lf 3457393)) (node (node (lf 1269787) (lf 14362935382) (lf 1269787) (lf 1269787)) (node (lf 1071978770998051014) (lf 738667308461096972) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028083) (lf 1099008059235991656) (lf 139104933028083) (lf 139104933028083)) (lf 1008913529384468508)) (node (node (lf 1315079681447600162) (lf 8265123247394833252438) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 53332287348761) (lf 8707601874500905631764) (lf 53332287348761) (lf 53332287348761)) (lf 139104664527069) (lf 981891933633462330))) (node (node (node (lf 7305658333200028598407) (lf 12080021528) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443154611) (lf 1062972119552196658) (lf 16443154611) (lf 16443154611)) (node (lf 1594336947366314018) (lf 8707836070477622345764) (lf 1594336947366314018) (lf 1594336947366314018)) (lf 3391803)) (node (node (lf 9731956873) (lf 8855446047466539712540) (lf 9731956873) (lf 9731956873)) (node (lf 113812943986823) (lf 1099000919389798492) (lf 113812943986823) (lf 113812943986823)) (node (lf 131957302051044) (lf 1062970465587003448) (lf 131957302051044) (lf 131957302051044)) (lf 3506557)) (node (node (lf 10478164982626875817996) (lf 123159932829786) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 6107619411) (lf 765688907835981836) (lf 6107619411) (lf 6107619411)) (lf 16712130791) (lf 13825761358)) (node (node (lf 1035923583015338118) (lf 1004421473286946824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 104576584825608357357895706) (lf 909808493555810324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023647) (lf 1008919579315667022))) (node (node (node (lf 9597722763) (lf 123151745122328) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 122608834707526) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929278100447367282850) (lf 9003001991155533185062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490127)) (node (node (lf 29139004497941) (lf 100067235512366) (lf 29139004497941) (lf 29139004497941)) (node (lf 6107553867) (lf 9002677715489687502856) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 9002956974950468698186) (lf 16040911055) (lf 16040911055)) (lf 981891930814890000)) (node (node (lf 270351) (lf 1117010363385823276) (lf 270351) (lf 270351)) (node (lf 6241853461) (lf 1098955282677432332) (lf 6241853461) (lf 6241853461)) (lf 113643749955258445950943320) (lf 13423108140)) (node (node (lf 59926403964965) (lf 76972794044428) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810525) (lf 990873288056635412) (lf 1810525) (lf 1810525)) (lf 3482023) (lf 1135039060579942512)))) (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (node (lf 16174669969) (lf 1062972117538930708) (lf 16174669969) (lf 16174669969)) (node (lf 139103322218715) (lf 765702100364902436) (lf 139103322218715) (lf 139103322218715)) (lf 3522845)) (node (node (lf 85771571798154) (lf 1135039055815114776) (lf 85771571798154) (lf 85771571798154)) (node (lf 16845856947) (lf 122609640030288) (lf 16845856947) (lf 16845856947)) (node (lf 1925227) (lf 1062947375842525234) (lf 1925227) (lf 1925227)) (lf 3514795)) (node (node (lf 14429642887) (lf 123157516910646) (lf 14429642887) (lf 14429642887)) (node (lf 761869) (lf 6272559594774731063308) (lf 761869) (lf 761869)) (node (lf 16443662515) (lf 8117540285406610391122) (lf 16443662515) (lf 16443662515)) (lf 131954482479128)) (node (node (lf 2214797329) (lf 1117010368754810966) (lf 2214797329) (lf 2214797329)) (node (lf 135804116164759) (lf 8707836057283482812428) (lf 135804116164759) (lf 135804116164759)) (lf 2072701) (lf 981891933230809140))) (node (node (node (lf 2617319431) (lf 9298086833846011674640) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579221) (lf 1004413778718703654) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827031) (lf 90166933258276) (lf 1827031) (lf 1827031)) (lf 3359023)) (node (node (lf 13892706439) (lf 6715425576528734748700) (lf 13892706439) (lf 13892706439)) (node (lf 516155) (lf 1062972121699680338) (lf 516155) (lf 516155)) (node (lf 1941613) (lf 6979977272) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 10537361555) (lf 16644636792) (lf 10537361555) (lf 10537361555)) (node (lf 8781650092016033906830) (lf 8117306059743079727116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641205941) (lf 1597484)) (node (node (lf 98967120789636) (lf 9150593984532266614870) (lf 98967120789636) (lf 98967120789636)) (node (lf 8120901657) (lf 9002758786880050085908) (lf 8120901657) (lf 8120901657)) (lf 1139548161054703836) (lf 113263120769102))) (node (node (node (lf 145137145610249) (lf 13825064984) (lf 145137145610249) (lf 145137145610249)) (node (lf 12148056213) (lf 122608834625592) (lf 12148056213) (lf 12148056213)) (node (lf 1876163) (lf 9003074047650059616292) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 5570453523) (lf 11677319212) (lf 5570453523) (lf 5570453523)) (node (lf 118211393151111) (lf 6051162634893771505672) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 909835981749305414) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 10537361557) (lf 136354475212896) (lf 10537361557) (lf 10537361557)) (node (lf 12470512453668972421138) (lf 8707628891700623392780) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16577880247) (lf 14631329882)) (node (node (lf 32438747504683) (lf 1004393985764278284) (lf 32438747504683) (lf 32438747504683)) (node (lf 138003542139083) (lf 990873288056438804) (lf 138003542139083) (lf 138003542139083)) (lf 8658067569) (lf 981902379597906006))) (node (node (node (lf 11476787339) (lf 1008905279020367896) (lf 11476787339) (lf 11476787339)) (node (lf 135252212596902) (lf 1004423676470984774) (lf 135252212596902) (lf 135252212596902)) (node (lf 134156258156708) (lf 93463857528874) (lf 134156258156708) (lf 134156258156708)) (lf 3342675)) (node (node (lf 10182836931263069331474) (lf 123156980039726) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1053962173398212802) (lf 8707601867903835865096) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 9003002010946742485066) (lf 1974385) (lf 1974385)) (lf 107212852920344)) (node (node (lf 516123) (lf 1135030259721961516) (lf 516123) (lf 516123)) (node (lf 761877) (lf 909804095912099852) (lf 761877) (lf 761877)) (lf 16712122612) (lf 119859854393388)) (node (node (lf 11068532857727317475340) (lf 1099000914021089292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 761947) (lf 7969939277134040809492) (lf 761947) (lf 761947)) (lf 3293449) (lf 810727101253746704)))) (node (node (node (node (lf 1335435) (lf 109960826814480) (lf 1335435) (lf 1335435)) (node (lf 32439284441139) (lf 122606552809508) (lf 32439284441139) (lf 32439284441139)) (node (lf 138553499295962) (lf 8117333094534983532580) (lf 138553499295962) (lf 138553499295962)) (lf 3522847)) (node (node (lf 1140973579) (lf 100066027552796) (lf 1140973579) (lf 1140973579)) (node (lf 1126002723126591642) (lf 122610311200848) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8255266859) (lf 1098976173398556722) (lf 8255266859) (lf 8255266859)) (lf 3309923)) (node (node (lf 48929945329673) (lf 13423296570) (lf 48929945329673) (lf 48929945329673)) (node (lf 1695823) (lf 7748299120674179547148) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 9003002015344788996178) (lf 16846315699) (lf 16846315699)) (lf 13087506460)) (node (node (lf 319523) (lf 1135026966287581274) (lf 319523) (lf 319523)) (node (lf 9076798002144061571222) (lf 9003074034455920082956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020102025499227619420) (lf 927848737836482614))) (node (node (node (lf 10134560903) (lf 9298239956233342550032) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412501) (lf 1004423674323501094) (lf 64324987412501) (lf 64324987412501)) (node (lf 106389051217826615441096736) (lf 8707755005684329529380) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3277107)) (node (node (lf 44531361898505) (lf 963880281889751068) (lf 44531361898505) (lf 44531361898505)) (node (lf 1663171) (lf 118754235899992) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 990907372917112888) (lf 8389533805) (lf 8389533805)) (lf 3506553)) (node (node (lf 14698111115) (lf 131955220676686) (lf 14698111115) (lf 14698111115)) (node (lf 62128917192783) (lf 6272640659568023879692) (lf 62128917192783) (lf 62128917192783)) (lf 1117027414004498612) (lf 13087703092)) (node (node (lf 1026919682161262724) (lf 9298276025712291807322) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 136903762043081) (lf 8707628896098669903892) (lf 136903762043081) (lf 136903762043081)) (lf 1007711) (lf 119860190797914))) (node (node (node (lf 900799099506311300) (lf 16107044888) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1098977826827436180) (lf 14965932088) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1892547) (lf 972868784883171366) (lf 1892547) (lf 1892547)) (lf 3342663)) (node (node (lf 14161191059) (lf 1638444) (lf 14161191059) (lf 14161191059)) (node (lf 8486466154191170060422) (lf 7969624018563054534664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 9003074066341757288518) (lf 7584210991) (lf 7584210991)) (lf 107212047581200)) (node (node (lf 14832345243) (lf 138555109113976) (lf 14832345243) (lf 14832345243)) (node (lf 1089990970752647314) (lf 8117369110137863028748) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 9150697582724241866934) (lf 16107724912)) (node (node (lf 102816082649227) (lf 1004413776973873164) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410684874907) (lf 7748524305053594992660) (lf 120410684874907) (lf 120410684874907)) (lf 8657969249) (lf 1008926176385433690))) (node (node (node (lf 13624500363) (lf 136352864600088) (lf 13624500363) (lf 13624500363)) (node (lf 31339772813337) (lf 122609103142986) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986798631) (lf 1062942977796014122) (lf 7986798631) (lf 7986798631)) (lf 3473751)) (node (node (lf 85771907383428) (lf 100067638165556) (lf 85771907383428) (lf 85771907383428)) (node (lf 8634058124478159274122) (lf 9002812823478508863496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 1062964968028782672) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 10939105304)) (node (node (lf 516111) (lf 8043744285419708792884) (lf 516111) (lf 516111)) (node (lf 65426781003847) (lf 8707773006888699510796) (lf 65426781003847) (lf 65426781003847)) (lf 2056315) (lf 138551552344108)) (node (node (lf 11142328850567594852366) (lf 122605479067668) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241869853) (lf 8117540251321749930004) (lf 6241869853) (lf 6241869853)) (lf 3490065) (lf 900805697044971536))))) (node (node (node (node (node (lf 1161947396767301638) (lf 95667175669776) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 16040452263) (lf 122605479264276) (lf 16040452263) (lf 16040452263)) (node (lf 8389402717) (lf 1062930883168501780) (lf 8389402717) (lf 8389402717)) (lf 3424537)) (node (node (lf 3020038157) (lf 1008923970718318616) (lf 3020038157) (lf 3020038157)) (node (lf 1531963) (lf 1004423676739420234) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 8707836073776157229098) (lf 16577781927) (lf 16577781927)) (lf 3539291)) (node (node (lf 1237015) (lf 119858847760436) (lf 1237015) (lf 1237015)) (node (lf 614413) (lf 1062924286098341896) (lf 614413) (lf 614413)) (node (lf 7852679219) (lf 1098997064119550032) (lf 7852679219) (lf 7852679219)) (lf 107214866432024)) (node (node (lf 1237135) (lf 9298239979323086733370) (lf 1237135) (lf 1237135)) (node (lf 119311441748167) (lf 76972793921548) (lf 119311441748167) (lf 119311441748167)) (lf 16980599019) (lf 981891932828155950))) (node (node (node (lf 9463472261) (lf 9297969740255699828752) (lf 9463472261) (lf 9463472261)) (node (lf 6863008549520194945170) (lf 1004418176631062564) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1826911) (lf 801730898994544676) (lf 1826911) (lf 1826911)) (lf 3326245)) (node (node (lf 9731956875) (lf 119857237147676) (lf 9731956875) (lf 9731956875)) (node (lf 16980074677) (lf 134155384815696) (lf 16980074677) (lf 16980074677)) (node (lf 15906726059) (lf 1062958370958917688) (lf 15906726059) (lf 15906726059)) (lf 3285391)) (node (node (lf 84628054252196339615170568) (lf 136351925076026) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 113813078204559) (lf 6125057699778824273932) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 1098997064119681112) (lf 68727597867061) (lf 68727597867061)) (lf 927848736091652124)) (node (node (lf 1400995) (lf 9298122896727891165262) (lf 1400995) (lf 1400995)) (node (lf 8120901719) (lf 7748371182666264117268) (lf 8120901719) (lf 8120901719)) (lf 16980599029) (lf 1135014320695902262))) (node (node (node (lf 11208417415) (lf 1008892084880637976) (lf 11208417415) (lf 11208417415)) (node (lf 11363716797751741530132) (lf 122607492333618) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101313244) (lf 1098968476817162276) (lf 15101313244) (lf 15101313244)) (lf 3506487)) (node (node (lf 10035389081661512728584) (lf 8855401011470265925660) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1468229559387742214) (lf 122610311299164) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 139104396091621) (lf 118754235842616) (lf 139104396091621) (lf 139104396091621)) (lf 3416479)) (node (node (lf 10477894764999764770828) (lf 131955757547606) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7583965201) (lf 8707610877302113878028) (lf 7583965201) (lf 7583965201)) (lf 8121147447) (lf 1638435)) (node (node (lf 127005875364007) (lf 1004392885984198664) (lf 127005875364007) (lf 127005875364007)) (node (lf 1117015867454570696) (lf 8707664924895688933396) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2056431) (lf 138551888470140))) (node (node (node (lf 2885787659) (lf 13422133272) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855638) (lf 909835982755938374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990851) (lf 1062940778772955174) (lf 1990851) (lf 1990851)) (lf 3359055)) (node (node (lf 14161436819) (lf 16643981356) (lf 14161436819) (lf 14161436819)) (node (lf 13490503816) (lf 666607517010395144) (lf 13490503816) (lf 13490503816)) (node (lf 16175194287) (lf 1098989367538090058) (lf 16175194287) (lf 16175194287)) (lf 878301992559493136)) (node (node (lf 990878240020267148) (lf 131954818023468) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 679957) (lf 990868890009927692) (lf 679957) (lf 679957)) (lf 66528306077753) (lf 98966985670700)) (node (node (lf 1053944578863022218) (lf 1004421473555382284) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029675162) (lf 9002920916466635718676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3318163) (lf 1117015865977405536)))) (node (node (node (node (lf 1335429) (lf 13422952464) (lf 1335429) (lf 1335429)) (node (lf 1071952929991475342) (lf 1004423673115541524) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 761885) (lf 747687703466000420) (lf 761885) (lf 761885)) (lf 3440925)) (node (node (lf 702640716170477700) (lf 1080987063388209176) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11585104751532957843482) (lf 1098989367538212938) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 197919610052710) (lf 9003074050948594499626) (lf 197919610052710) (lf 197919610052710)) (lf 3440993)) (node (node (lf 12282159251) (lf 138550545711156) (lf 12282159251) (lf 12282159251)) (node (lf 663565) (lf 1062924286098538504) (lf 663565) (lf 663565)) (node (lf 16577896691) (lf 129749620686928) (lf 16577896691) (lf 16577896691)) (lf 117660831105048)) (node (node (lf 2214830105) (lf 981902379933450326) (lf 2214830105) (lf 2214830105)) (node (lf 119311441649815) (lf 9002956940865608237068) (lf 119311441649815) (lf 119311441649815)) (lf 16846250203) (lf 927840490224205876))) (node (node (node (lf 11074117765) (lf 927851484065415184) (lf 11074117765) (lf 11074117765)) (node (lf 8929061901273685835922) (lf 1099000915631702052) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778319) (lf 90165322645540) (lf 778319) (lf 778319)) (lf 3162411)) (node (node (lf 11745222795) (lf 138548935098396) (lf 11745222795) (lf 11745222795)) (node (lf 2072733) (lf 115455701016658) (lf 2072733) (lf 2072733)) (node (lf 16846250155) (lf 115454224498744) (lf 16846250155) (lf 16846250155)) (lf 3482023)) (node (node (lf 3959660571) (lf 14631370842) (lf 3959660571) (lf 3959660571)) (node (lf 999912930287337614) (lf 7305649320498383061004) (lf 999912930287337614) (lf 999912930287337614)) (lf 136905641320629) (lf 1080971123422527516)) (node (node (lf 160531650748450) (lf 8855419057754612645974) (lf 160531650748450) (lf 160531650748450)) (node (lf 66526426882073) (lf 9002749779680795328532) (lf 66526426882073) (lf 66526426882073)) (lf 16980549869) (lf 1008913531397734458))) (node (node (node (lf 1122313) (lf 12214255640) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 1098976173398417458) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892581) (lf 8707854084876131860516) (lf 1892581) (lf 1892581)) (lf 3473723)) (node (node (lf 9731940489) (lf 9150593952646429409308) (lf 9731940489) (lf 9731940489)) (node (lf 127008023060679) (lf 134155384815720) (lf 127008023060679) (lf 127008023060679)) (node (lf 138554573168874) (lf 1098999263142838328) (lf 138554573168874) (lf 138554573168874)) (lf 3539325)) (node (node (lf 10478164980977407000588) (lf 131956025983066) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7718264915) (lf 7969759128750899150860) (lf 7718264915) (lf 7718264915)) (lf 16712130775) (lf 13826023502)) (node (node (lf 1035927981061849222) (lf 1004384090159480844) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510733439179) (lf 81369229623316) (lf 121510733439179) (lf 121510733439179)) (lf 1958111) (lf 1080977173353726030))) (node (node (node (lf 10403029131) (lf 131948911886360) (lf 10403029131) (lf 10403029131)) (node (lf 135801968418967) (lf 1004418178912763974) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443613413) (lf 9003074048749571244070) (lf 16443613413) (lf 16443613413)) (lf 3178833)) (node (node (lf 1946361877) (lf 13423198254) (lf 1946361877) (lf 1946361877)) (node (lf 12175328519692063694858) (lf 6272631650169745866760) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040911023) (lf 8117540281008563880010) (lf 16040911023) (lf 16040911023)) (lf 1008895936393117712)) (node (node (lf 778273) (lf 1117012562409111596) (lf 778273) (lf 778273)) (node (lf 958553) (lf 891789697402585100) (lf 958553) (lf 958553)) (lf 113643749955258445950812216) (lf 13423370284)) (node (node (lf 59926403964941) (lf 1062926485121916940) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510321755) (lf 81370840432660) (lf 6510321755) (lf 6510321755)) (lf 3383707) (lf 1135043458626453624)))) (node (node (node (node (lf 1335431) (lf 136349106503696) (lf 1335431) (lf 1335431)) (node (lf 1974417) (lf 1098959680724262932) (lf 1974417) (lf 1974417)) (node (lf 123709890977949) (lf 7305676355290286866468) (lf 123709890977949) (lf 123709890977949)) (lf 3359007)) (node (node (lf 85771370446980) (lf 10469343260) (lf 85771370446980) (lf 85771370446980)) (node (lf 12550758555) (lf 118753631862864) (lf 12550758555) (lf 12550758555)) (node (lf 7315742795) (lf 1098976173398360114) (lf 7315742795) (lf 7315742795)) (lf 3539297)) (node (node (lf 14429905047) (lf 131953610063926) (lf 14429905047) (lf 14429905047)) (node (lf 892941) (lf 6567707499954620760076) (lf 892941) (lf 892941)) (node (lf 16577880275) (lf 8707836095766389784658) (lf 16577880275) (lf 16577880275)) (lf 136352529055768)) (node (node (lf 6509830169) (lf 1135024767264325718) (lf 6509830169) (lf 6509830169)) (node (lf 135804116066455) (lf 9002983962463372509196) (lf 135804116066455) (lf 135804116066455)) (lf 68727329366109) (lf 1008913530995081268))) (node (node (node (lf 4764803079) (lf 9150593946049359642640) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864371) (lf 91265841102886) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827023) (lf 1062939679261130788) (lf 1827023) (lf 1827023)) (lf 3408175)) (node (node (lf 13892968591) (lf 8264952078723155656732) (lf 13892968591) (lf 13892968591)) (node (lf 516151) (lf 1098993765584724050) (lf 516151) (lf 516151)) (node (lf 7584194667) (lf 129749620490296) (lf 7584194667) (lf 7584194667)) (lf 3408249)) (node (node (lf 10537361547) (lf 16913072252) (lf 10537361547) (lf 10537361547)) (node (lf 6510223439) (lf 738667311682322444) (lf 6510223439) (lf 6510223439)) (lf 1135043461982863588) (lf 11678277678)) (node (node (lf 125356406513826) (lf 9150666042126304673878) (lf 125356406513826) (lf 125356406513826)) (node (lf 66526963769369) (lf 6567806583544469602324) (lf 66526963769369) (lf 66526963769369)) (lf 1056891) (lf 113263121031246))) (node (node (node (lf 110510650499207) (lf 14362001432) (lf 110510650499207) (lf 110510650499207)) (node (lf 16443154597) (lf 122609103093816) (lf 16443154597) (lf 16443154597)) (node (lf 1876131) (lf 8707628905994274553894) (lf 1876131) (lf 1876131)) (lf 3162439)) (node (node (lf 10134659219) (lf 12080021548) (lf 10134659219) (lf 10134659219)) (node (lf 8486466157489772093634) (lf 6272523563778688778248) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211051) (lf 1062958370958999622) (lf 7584211051) (lf 7584211051)) (lf 3441023)) (node (node (lf 121506572230805) (lf 138553498501216) (lf 121506572230805) (lf 121506572230805)) (node (lf 1089990970954113218) (lf 9002776796880513089548) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16577781975) (lf 15033720928)) (node (node (lf 58827026571307) (lf 122604942196748) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510733373595) (lf 81370840236052) (lf 121510733373595) (lf 121510733373595)) (lf 8658067553) (lf 1008923977362178134))) (node (node (node (lf 13624270987) (lf 117661166649368) (lf 13624270987) (lf 13624270987)) (node (lf 135252212596886) (lf 1062972120894373958) (lf 135252212596886) (lf 135252212596886)) (node (lf 1892455) (lf 972870983906426922) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 99516339626131) (lf 131953073193006) (lf 99516339626131) (lf 99516339626131)) (node (lf 981897982089117834) (lf 9002749773083725561864) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 9003074068540780544074) (lf 62129856946281) (lf 62129856946281)) (lf 1335320)) (node (node (lf 778267) (lf 1135043453861691436) (lf 778267) (lf 778267)) (node (lf 958485) (lf 7748542315054057996300) (lf 958485) (lf 958485)) (lf 136905708437720) (lf 123156241842220)) (node (node (lf 1351139264859291660) (lf 1004392886789505044) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8389369947) (lf 8117513229723985657876) (lf 8389369947) (lf 8389369947)) (lf 3326217) (lf 1008885487810838544)))) (node (node (node (node (lf 1597579) (lf 6862999522521609830416) (lf 1597579) (lf 1597579)) (node (lf 63225610018867) (lf 909817291058266148) (lf 63225610018867) (lf 63225610018867)) (node (lf 123160135155868) (lf 765702103586127908) (lf 123160135155868) (lf 123160135155868)) (lf 3178789)) (node (node (lf 1140973575) (lf 102265050841116) (lf 1140973575) (lf 1140973575)) (node (lf 1532085) (lf 6980100176) (lf 1532085) (lf 1532085)) (node (lf 7181262891) (lf 9002956961756329164850) (lf 7181262891) (lf 7181262891)) (lf 3342691)) (node (node (lf 48932092846101) (lf 113262180548666) (lf 48932092846101) (lf 48932092846101)) (node (lf 44535523139655) (lf 7969660049559096819724) (lf 44535523139655) (lf 44535523139655)) (node (lf 16309182643) (lf 1098993765584797778) (lf 16309182643) (lf 16309182643)) (lf 107212853051420)) (node (node (lf 352291) (lf 1080987069293920352) (lf 352291) (lf 352291)) (node (lf 9076798002144061472918) (lf 6272631656766815633428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020102025499227553884) (lf 963877534855512118))) (node (node (node (lf 11208302727) (lf 10469212184) (lf 11208302727) (lf 11208302727)) (node (lf 31339638464533) (lf 1062972118746890278) (lf 31339638464533) (lf 31339638464533)) (node (lf 106390194929471084095537184) (lf 9002920925262728740900) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326259)) (node (node (lf 44531361882121) (lf 981894680399265820) (lf 44531361882121) (lf 44531361882121)) (node (lf 1728707) (lf 1062968266563772504) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 115455700910136) (lf 68727060930605) (lf 68727060930605)) (lf 3187075)) (node (node (lf 14698373275) (lf 136353267253326) (lf 14698373275) (lf 14698373275)) (node (lf 53331750412305) (lf 747674507715854348) (lf 53331750412305) (lf 53331750412305)) (lf 1135041812513980596) (lf 12215148598)) (node (node (lf 1368103) (lf 9150666047623862812768) (lf 1368103) (lf 1368103)) (node (lf 136904298930377) (lf 801722101290909716) (lf 136904298930377) (lf 136904298930377)) (lf 974959) (lf 123158725419104))) (node (node (node (lf 900799099506311300) (lf 16643981336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499191) (lf 122609640030264) (lf 1499191) (lf 1499191)) (node (lf 1892515) (lf 1062940778772758566) (lf 1892515) (lf 1892515)) (lf 3293515)) (node (node (lf 12013723795) (lf 13825065004) (lf 12013723795) (lf 12013723795)) (node (lf 8486466157489704943750) (lf 8117197971152999383048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 945866977925791818) (lf 7449731119) (lf 7449731119)) (lf 878287698908119056)) (node (node (lf 10537312397) (lf 109963242799148) (lf 10537312397) (lf 10537312397)) (node (lf 8929206034056095482002) (lf 9002812825677532119052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2039929) (lf 16644333688)) (node (node (lf 129204361715851) (lf 76972189941772) (lf 129204361715851) (lf 129204361715851)) (node (lf 138003407855771) (lf 8707754996888236507156) (lf 138003407855771) (lf 138003407855771)) (lf 3187075) (lf 1080983770423492698))) (node (node (node (lf 7453250302387237781643) (lf 963883575726948376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136309) (lf 945866978798223434) (lf 66524279136309) (lf 66524279136309)) (node (lf 6912794663) (lf 1098971775351849002) (lf 6912794663) (lf 6912794663)) (lf 3359067)) (node (node (lf 98966516703378) (lf 102266661453876) (lf 98966516703378) (lf 98966516703378)) (node (lf 663627) (lf 891787497708126216) (lf 663627) (lf 663627)) (node (lf 16175194349) (lf 1098993765584617552) (lf 16175194349) (lf 16175194349)) (lf 13086588952)) (node (node (lf 86441664369572614215221262) (lf 963880283634581558) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 103366625961301253300994070) (lf 9002920912068589207564) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8389615707) (lf 878301994572759086)) (node (node (lf 11745452199) (lf 1004411578487455764) (lf 11745452199) (lf 11745452199)) (node (lf 68725718605853) (lf 972858890352525332) (lf 68725718605853) (lf 68725718605853)) (lf 3522833) (lf 7600761199080276983824))))) (node (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 945837291984273428) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510321693) (lf 1098959680724336660) (lf 6510321693) (lf 6510321693)) (lf 3490073)) (node (node (lf 3020136461) (lf 1080981565829988376) (lf 3020136461) (lf 3020136461)) (node (lf 11584834533905444192282) (lf 111057654505546) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15503777959) (lf 8707854088174666743850) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 3691192343) (lf 123157382692916) (lf 3691192343) (lf 3691192343)) (node (lf 7315480589) (lf 1098953083654176776) (lf 7315480589) (lf 7315480589)) (node (lf 7986896947) (lf 120953259130960) (lf 7986896947) (lf 7986896947)) (lf 13423370264)) (node (node (lf 1826967) (lf 963883583377424462) (lf 1826967) (lf 1826967)) (node (lf 135804250415315) (lf 1062926485121794060) (lf 135804250415315) (lf 135804250415315)) (lf 16980599003) (lf 1008913530592428078))) (node (node (node (lf 10000343173) (lf 8264961079325340647440) (lf 10000343173) (lf 10000343173)) (node (lf 8929061901273753084066) (lf 1004421475165995044) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 794719) (lf 8117369123332002562084) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 9731956871) (lf 123155772080156) (lf 9731956871) (lf 9731956871)) (node (lf 16980074653) (lf 1004421478253002834) (lf 16980074653) (lf 16980074653)) (node (lf 16040943819) (lf 111056043720760) (lf 16040943819) (lf 16040943819)) (lf 3375473)) (node (node (lf 84628054252200188107210760) (lf 138550948364346) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 131405532717199) (lf 6272631652368769122316) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121131061) (lf 9003074076237361938520) (lf 8121131061) (lf 8121131061)) (lf 963877533110681628)) (node (node (lf 1466531) (lf 9298167932724164952142) (lf 1466531) (lf 1466531)) (node (lf 5973401625) (lf 8117306064141126238228) (lf 5973401625) (lf 5973401625)) (lf 16980599021) (lf 927848738104918074))) (node (node (node (lf 13355901063) (lf 360472) (lf 13355901063) (lf 13355901063)) (node (lf 12148170917) (lf 97862910869554) (lf 12148170917) (lf 12148170917)) (node (lf 15101313240) (lf 8117513238520078680100) (lf 15101313240) (lf 15101313240)) (lf 3277113)) (node (node (lf 10035389081661512712200) (lf 9150548916650155622428) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 118211393167559) (lf 1062970465587028060) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 1062968266563715128) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3441021)) (node (node (lf 85837127537679366701088780) (lf 136353804124246) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 62128917192721) (lf 765688906225369100) (lf 62128917192721) (lf 62128917192721)) (lf 7986667575) (lf 1638563)) (node (node (lf 819750800901554310) (lf 74773166686216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 136354476007624) (lf 9002812830075578630164) (lf 136354476007624) (lf 136354476007624)) (lf 2056415) (lf 963883583041880142))) (node (node (node (lf 5033271307) (lf 113254932512792) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407757334) (lf 1004413780866187334) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990819) (lf 1098969576328790054) (lf 1990819) (lf 1990819)) (lf 3408207)) (node (node (lf 7748434236364146507923) (lf 16912449580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14497161352) (lf 7748299118475156291592) (lf 14497161352) (lf 14497161352)) (node (lf 16040943823) (lf 7969939306820854759498) (lf 16040943823) (lf 16040943823)) (lf 109964250185744)) (node (node (lf 270363) (lf 138551887888428) (lf 270363) (lf 270363)) (node (lf 7852417045) (lf 76972793724940) (lf 7852417045) (lf 7852417045)) (lf 66528305946681) (lf 107214463729708)) (node (node (lf 8633913991695749628042) (lf 990868890211549196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956933029609626) (lf 945837291111841812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326211) (lf 1135030264486920288)))) (node (node (node (node (lf 1597573) (lf 113259361976336) (lf 1597573) (lf 1597573)) (node (lf 1433745) (lf 122605479460884) (lf 1433745) (lf 1433745)) (node (lf 8389369885) (lf 8707610890496253411364) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 702640716170477700) (lf 1117015860944044056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550824107) (lf 1099000918181838922) (lf 12550824107) (lf 12550824107)) (node (lf 197920146923622) (lf 97861904039986) (lf 197920146923622) (lf 197920146923622)) (lf 3473761)) (node (node (lf 14429642899) (lf 13423263798) (lf 14429642899) (lf 14429642899)) (node (lf 7315529741) (lf 9002956938666584981512) (lf 7315529741) (lf 7315529741)) (node (lf 16846332147) (lf 134148204068944) (lf 16846332147) (lf 16846332147)) (lf 119859854393368)) (node (node (lf 2214830097) (lf 1008923977697722454) (lf 2214830097) (lf 2214830097)) (node (lf 135804250415255) (lf 8117540246923703418892) (lf 135804250415255) (lf 135804250415255)) (lf 16846119099) (lf 927848737702264884))) (node (node (node (lf 11074183301) (lf 1008916277358231568) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 1004400584578973734) (lf 1482805) (lf 1482805)) (node (lf 1843423) (lf 972867685371543588) (lf 1843423) (lf 1843423)) (lf 3391789)) (node (node (lf 13892706443) (lf 810733698323677212) (lf 13892706443) (lf 13892706443)) (node (lf 16980025501) (lf 122609640210514) (lf 16980025501) (lf 16980025501)) (node (lf 15772246187) (lf 118753162035256) (lf 15772246187) (lf 15772246187)) (lf 3506545)) (node (node (lf 6107144219) (lf 15034024032) (lf 6107144219) (lf 6107144219)) (node (lf 1071978770998050958) (lf 738667310071709708) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 139104933028069) (lf 1135014318951071772)) (node (node (lf 160532187619362) (lf 9150566962934502342742) (lf 160532187619362) (lf 160532187619362)) (node (lf 8120967257) (lf 7748380189865518874644) (lf 8120967257) (lf 8120967257)) (lf 16980549853) (lf 1080971125435793466))) (node (node (node (lf 145136608681990) (lf 12482723864) (lf 145136608681990) (lf 145136608681990)) (node (lf 134702322573477) (lf 1098976173398679602) (lf 134702322573477) (lf 134702322573477)) (node (lf 1925349) (lf 9003001990056021557284) (lf 1925349) (lf 1925349)) (lf 3506491)) (node (node (lf 79724123619464) (lf 9298239962830412316700) (lf 79724123619464) (lf 79724123619464)) (node (lf 118210990497927) (lf 1099008059235991647) (lf 118210990497927) (lf 118210990497927)) (node (lf 138554371817700) (lf 129749620686904) (lf 138554371817700) (lf 138554371817700)) (lf 3359103)) (node (node (lf 10478164982626875768844) (lf 136354072559706) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6107586579) (lf 8117333081340843999244) (lf 6107586579) (lf 6107586579)) (lf 16712130743) (lf 14362632278)) (node (node (lf 8486322024707295297670) (lf 738667311078342668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 138003542139091) (lf 945837291111645204) (lf 138003542139091) (lf 138003542139091)) (lf 137455464202462) (lf 1117005968225271886))) (node (node (node (lf 11476770955) (lf 136347495268376) (lf 11476770955) (lf 11476770955)) (node (lf 135801968320663) (lf 1004421477447696454) (lf 135801968320663) (lf 135801968320663)) (node (lf 15906676901) (lf 801734195918815274) (lf 15906676901) (lf 15906676901)) (lf 3195219)) (node (node (lf 3556974613) (lf 113261375242286) (lf 3556974613) (lf 3556974613)) (node (lf 129207314800843) (lf 738665109437841416) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 9002983996548232970314) (lf 16040714415) (lf 16040714415)) (lf 1008913528579162128)) (node (node (lf 221207) (lf 1080987063388209196) (lf 221207) (lf 221207)) (node (lf 729109) (lf 8707754992490189996044) (lf 729109) (lf 729109)) (lf 136905775554777) (lf 113262784528428)) (node (node (lf 59926403915789) (lf 1062972117002059788) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510321755) (lf 1062930883168305172) (lf 6510321755) (lf 6510321755)) (lf 3178761) (lf 702640708586242064)))) (node (node (node (node (lf 1597575) (lf 138548129792016) (lf 1597575) (lf 1597575)) (node (lf 16107552912) (lf 1099000914557960212) (lf 16107552912) (lf 16107552912)) (node (lf 139103053766813) (lf 765702101975515172) (lf 139103053766813) (lf 139103053766813)) (lf 3408159)) (node (node (lf 85771571798148) (lf 95667980976156) (lf 85771571798148) (lf 85771571798148)) (node (lf 16845856939) (lf 122610042732624) (lf 16845856939) (lf 16845856939)) (node (lf 7315742763) (lf 9002902918560800620594) (lf 7315742763) (lf 7315742763)) (lf 3162467)) (node (node (lf 963870385950048390) (lf 136351656640566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7315628045) (lf 666609714423037964) (lf 7315628045) (lf 7315628045)) (node (lf 16577880243) (lf 9002984000946279481426) (lf 16577880243) (lf 16577880243)) (lf 138551552344088)) (node (node (lf 6509830161) (lf 1008926176720978010) (lf 6509830161) (lf 6509830161)) (node (lf 9076798002144061571270) (lf 8707854071681992327180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672658419804) (lf 1135014320561684532))) (node (node (node (lf 4765048839) (lf 9298167898639304491024) (lf 4765048839) (lf 4765048839)) (node (lf 29140480991253) (lf 1004418176765280294) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843297) (lf 1098968476816965668) (lf 1843297) (lf 1843297)) (lf 3457327)) (node (node (lf 7600842263877932630150) (lf 8855247889082935050268) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516143) (lf 1099000918718709842) (lf 516143) (lf 516143)) (node (lf 62129722712109) (lf 134148203872312) (lf 62129722712109) (lf 62129722712109)) (lf 3424633)) (node (node (lf 14698127515) (lf 119860592590926) (lf 14698127515) (lf 14698127515)) (node (lf 7583965263) (lf 8707601870102859120652) (lf 7583965263) (lf 7583965263)) (lf 9298276040563618513076) (lf 13087653934)) (node (node (lf 125355399856260) (lf 9298276023513268551766) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709622509769) (lf 765693304271880212) (lf 123709622509769) (lf 123709622509769)) (lf 1056863) (lf 117661167542358))) (node (node (node (lf 110510650499205) (lf 14630469656) (lf 110510650499205) (lf 110510650499205)) (node (lf 16443154581) (lf 5369225272) (lf 16443154581) (lf 16443154581)) (node (lf 1925351) (lf 9002812839971183280166) (lf 1925351) (lf 1925351)) (lf 3211591)) (node (node (lf 10403094675) (lf 12214255660) (lf 10403094675) (lf 10403094675)) (node (lf 7896134315035445444742) (lf 630578718380752904) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211047) (lf 1098987168514834502) (lf 7584211047) (lf 7584211047)) (lf 3473791)) (node (node (lf 10537361549) (lf 136355548954736) (lf 10537361549) (lf 10537361549)) (node (lf 981902380672499858) (lf 801717703244398604) (lf 981902380672499858) (lf 981902380672499858)) (lf 16577781943) (lf 15033983072)) (node (node (lf 90068884478223274941366282) (lf 1004411577950584844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138003542139035) (lf 1062930883168108564) (lf 138003542139035) (lf 138003542139035)) (lf 8658034801) (lf 1080981571400237142))) (node (node (node (lf 11476885643) (lf 119860189937688) (lf 11476885643) (lf 11476885643)) (node (lf 135252212498582) (lf 1099000917913403462) (lf 135252212498582) (lf 135252212498582)) (node (lf 7047274567) (lf 990885382684344362) (lf 7047274567) (lf 7047274567)) (lf 3408215)) (node (node (lf 99516339626117) (lf 136351119769646) (lf 99516339626117) (lf 99516339626117)) (node (lf 1053955576127045770) (lf 765686708812726280) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695761) (lf 972892974139195472) (lf 62129722695761) (lf 62129722695761)) (lf 1597464)) (node (node (lf 188431) (lf 981894682009878580) (lf 188431) (lf 188431)) (node (lf 1761367) (lf 7969903243938975268876) (lf 1761367) (lf 1761367)) (lf 16712122584) (lf 123158389325868)) (node (node (lf 1351139264859242508) (lf 1004393986301149204) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 6241869853) (lf 945837292588253204) (lf 6241869853) (lf 6241869853)) (lf 3375377) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 900818891184701456) (lf 1335443) (lf 1335443)) (node (lf 92487031301390908245950482) (lf 90166329475108) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1135030266232520860) (lf 8707628904894762926116) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3195173)) (node (node (lf 3154255887) (lf 13423050780) (lf 3154255887) (lf 3154255887)) (node (lf 1532061) (lf 129749620613200) (lf 1532061) (lf 1532061)) (node (lf 16040960235) (lf 9003001997752602951730) (lf 16040960235) (lf 16040960235)) (lf 3178857)) (node (node (lf 48932092846089) (lf 117660227125306) (lf 48932092846089) (lf 48932092846089)) (node (lf 100949364644900102929465358) (lf 8117234002149041668108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 9003074072938827055186) (lf 2007157) (lf 2007157)) (lf 878300893853155356)) (node (node (lf 417827) (lf 1117015866312949856) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 6567779561946705330196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347548) (lf 981891933365026870))) (node (node (node (lf 13355786375) (lf 85764859985944) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864357) (lf 1099000915765919782) (lf 64325255864357) (lf 64325255864357)) (node (lf 106390194929471084095471648) (lf 990882084149657636) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3375413)) (node (node (lf 10035172900632860393480) (lf 7896134290838605381660) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1630279) (lf 1062972122102333528) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 1062964968028782648) (lf 7584194605) (lf 7584194605)) (lf 3219847)) (node (node (lf 8043618171440365453450) (lf 138552290541646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 62127843434513) (lf 747674509326467084) (lf 62127843434513) (lf 62127843434513)) (lf 1135043461982748852) (lf 13087719478)) (node (node (lf 10847144907794593103878) (lf 9298240000213807661152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123159866687688) (lf 801722102901522452) (lf 123159866687688) (lf 123159866687688)) (lf 974943) (lf 123158725681248))) (node (node (node (lf 109960357789828) (lf 16912449560) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772796967) (lf 122610042732600) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 891803991053746214) (lf 1990891) (lf 1990891)) (lf 3342667)) (node (node (lf 14161207443) (lf 14362001452) (lf 14161207443) (lf 14161207443)) (node (lf 119310502125705) (lf 8707493781512778776584) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194347) (lf 972888576092667978) (lf 16175194347) (lf 16175194347)) (lf 10939924496)) (node (node (lf 121506572181645) (lf 1135006070465789996) (lf 121506572181645) (lf 121506572181645)) (node (lf 729171) (lf 909804095509299212) (lf 729171) (lf 729171)) (lf 66528440393833) (lf 16644595832)) (node (node (lf 837765199679471754) (lf 122604942393356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 138003407790235) (lf 909808493958610964) (lf 138003407790235) (lf 138003407790235)) (lf 3219847) (lf 1135026965952036954))) (node (node (node (lf 1155085) (lf 981897974504865816) (lf 1155085) (lf 1155085)) (node (lf 66524279136281) (lf 1004418179181199434) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 8707755008982864412714) (lf 16040911047) (lf 16040911047)) (lf 3391835)) (node (node (lf 98966046916740) (lf 13423247412) (lf 98966046916740) (lf 98966046916740)) (node (lf 5436432397) (lf 74772159856648) (lf 5436432397) (lf 5436432397)) (node (lf 16175186156) (lf 990910671452045392) (lf 16175186156) (lf 16175186156)) (lf 107214061027352)) (node (node (lf 1269911) (lf 981894682144096310) (lf 1269911) (lf 1269911)) (node (lf 103367511432038939215151126) (lf 945832893065330700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389615675) (lf 878304193596047406)) (node (node (lf 11745452175) (lf 909808494965243924) (lf 11745452175) (lf 11745452175)) (node (lf 794717) (lf 8707836061681529323540) (lf 794717) (lf 794717)) (lf 3277077) (lf 8264843985735028801552))))))
set_option maxRecDepth 524288 in
private def p23421 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186e34e844a8c331a6c225417d8c3205f230ac61b02f9179e30a817c800b179c00245e38bc60012143c2b3050d0a2e159828a851b0acc14643c988520f221bfc42b06fd0e0e215838286fb10ac1be438188560e02190c42d064110f6213843c8873109c21c443b884e10ea696c36f1a59372e0d28df2820710c40814dbf834636fa6c7c2bd1b9506ce0d081b284b3065c12c4d878576361a6bfc51d1b1d35de15d8d769adf0acc6b74d3b857635fa20bc4171a7506d60d081b4866710d419941df834a077a0f1c1a503c507860d281e087c310c41f042fb85760bea17ac2bb05e90bce15d82f2865b10d4196432b886a0caa198c43506610d5615e8354839b068c0e641c9834607220e7c1a3039d07960d281e4840f01cc1034225834e0892114c1a704510d7615e835c86af0af41ab41c78346071a16dc2b905b50e7e219839e873b10cc1ce439b88660e6a116c1a70459089e0d382268457069c11541e7834a079a16ec2b905b90b6615c82d885ab0ae416a42d785720b5a17bc2bb05ed0be615d82f886b70af41ad439788660e5a1ccc43307310fa621883e887cb10c41f243e388620f8a1f3c43107cd110e2178442888b10bc2224def857237ba6e7c46f1ae136f615e8dbc9b6706946d9446988d2373a0dcc471037135462198d509ad7069c6b54df782c203f26fac12317671a34302c6b90c09185e30b817c975f2ebc5d94df383fe01cc0f14df1890a15ca105c5cf0416062a6f7c049090e0b72058c0b1015a008a6f6cd831bb137ae0078453036d37a622d801703952fce1b6836306ea2fca1acc2bd06b12ebe1b18375175d379609d80a50315367e2ec842b1bbe0d2c33e867f0da21b1434486771bca367a6f3c12d0856377c1a5867d0cfe1b4436286090cee05246f2c16906fd378e2ec83af080637640c88de18d2a0524309c6530c25377e098858106960f22220c427088122161d983af074a22126eec4e109be11aa6edc68d0d6f1ae435b4dd9884e0644201843c9baf00f46eac02700b1374e181831516f931a660183651a350d6628e835897672ecc1b28c689ba3285c1b28ab686b303941ac4dcf88b6005c0e64dcd805200f402c4dcb81b60d6a6e4c00f002e01626e3c21f1b7d371601380fb1b87004c02c4dc1886610bc1e04dbf807a07326dec43108660d5210fc4850902173a0cfc19f043d25b64b5834b12d936ee15e80db06b136e615e83589b6f11bc0db4db588ee00d4247805116e31a8c2f9c6870be5141e013805e88f72dc45be831d1711098e23d850704c6112c0e085e90d3936ce257807b03c913b627684e908d507660ce806503b136c61d683ab133d2c7658e811f02362c5a58ecb6302322c726d7cdaf1b620c0c5cb4db1860236be5bd831116f136b62e185769b5711c429b41b3805a06ca6d4c46d0b5a14da6d3c5af0a71369622b84590b21368e22784510b2117b624385ec9b4303c40a44d9f875e10f2197c42f01560cba6cec4db056e027c0fd4d9b8d861b143544d9989b612f427d4259884e176c1a3843e8373068412c81b89b2f0ae421a843305b9365603481d68c731af431c4973897e12ec4b941b9805e06e26c9c0ab019d3646235852b098d363e072835c84cb0ad41324d8d8572010c05a82dc9b170c4467f4d89862a2e026c3c07105e918ce36886329b0b109c21f81471b071a2c305c6c50c1536062c2858308d5025e25384f08127024c00480968397068c0e54d7f80e20bda2f6c1a30bd935f66be830506062e1a6becce3062a2dca6bdc171018535e609783ca9a9710d405a8d4a9aef01c417c4d7586220c4c5c34d7397060c5468446918d261a426b8c02d036d35be2c08131051535b626f85ce9ad7147407282289ad31434235854b0a75359e23e8037058935960d686bf809e17c630f86bf0be1357e06680589aaf03640158cc382ba03e265ccd57197232a4664830506020dd45b18cc317a200ac0af8d5f01f5354e0cc861d0d3e06bc293848e9973355c664837506e20d8c5e88cc31972036c6a94d6385fa32ba6a9c45308a20d8c6a94d5f9aae357c6644d61804a03340484d5f86c6036c65c4d5d811a05440c54d5b852a062a6acc455089e078a6abc46d198e0c2c6574d558ab2045413a4d5399720f341ad4d518ab204541cd45ff8c421a942ff46bb8c0e1a4c35d41038b0e0f9207ec103001603f2031c06f01190186031800700c1111e21784469a9f0aec257807b05ed353612a8247178d351e07c80d581ae03540c546279a8e189a6a5c4ef065d34d621a84ef066519660d382511a6918ae21a832e8bd317a431546558d0e19622eec5dd0ca9352632a8d478d7a1a7a316c6bd0c59351600c81008c77068431d46a188ee0b0a2efc5df0d4118ee12981b28bc3178431d46578bbe195a6a1c1a10365197606c81008bcb179432e41b7834206da6a0c6bd0c4d06ee0d081ba9a7f1a3c2fcc6ad0bf11346087811300451336268844f099934f6088810d004534ee2c3813707c917b602481cc82f705ec0b8857f051a16742f5c6490da21b0229fc4db0682176c214809f032e10fc344868f0bda17ac33e85f90d560f2c061830709f514e629f84510a71081e0d1820703bd34e61d883af1a6f0e8c4444d3581b2144c1144d33860a0c546554d3186e20d8466041ad833206b2697c02b020134b61af836917e9) (q (ReplayFast.packedGroup 6 0x262419c882e9e17121c02481ce9e13115c00881ce9e0f128c6bb4f05807e017a160c47705813c0e1e68d769e0300fc16d4eff8a2214d228ec0e50a3a08b277ec471036d3bee28982269a5f057c6974ef980de077a162c477006a0b1277bc477091d3bd61c28dba9de7036c07f4ef1844e0894777c451001606ea776c02908e206ea775c03d038d3b3e1d68ece9dd30acc2bf86988a2f146c28b4ee78afe1672772cbcd196e090c6164ee38106063c0a54ee182fe0fa274fc19701423a7c2204edf847e3b7602885f1035d3b6e09e858f07c937962ea8de49db3029405380229daf0fbc175833519c139be0cb833d1cdd099e2a3810b04cd3b560e98e529da710240a54ecf8212150c1bf49a18c961b3a4b7cecf12e625ba4c5c9a10676262a1f8c191025e0fc4705ce0b08793b4613f81070a8a099a767c973098226fa6d8cdb1199e159c6954db18ac615a4668498f90f236c44c74ecd875e21ea765c4bd0b413b2608a839e9c9b06547264ec7832a049a762cec513260ed443a4ec587520eac43d4ec38a8615b2760cdaf060a0c5467840df81c6037c0c5486d90e212ec4364893897e224a718c4ef016a0cc24dec1d31c6120e625281e2905b0cd41a1882c906b26f441a8341107126f61a1834513793afe289853a9d7b04bc1fb8da09adb104425d85d303220d0472a8d6d1bcd398e34c8e629af7063c2fd86111af53aee041818f06863ada75cc0a1031e0cf475bce551d6b34fc0614e6d8bb6065c736417d82fa030a759c02501193a9e753813904493ac601981c09d4f35ac75382269d5f12b40f24ead81d606340a44eab8afa167271ece3d029d3aa674881489d4f146c1f2405b804e016a752c10d04e13a7e18f86690d1d35be10d8d6e8d9b10040ca8e9e8c8319043664ea3822a0e72750c4011c2d3a7e1d88de5887a37942cd417b83a605ea6f3c5d51bcd3a7615e82bb07c53a6e29480f118053a6670081449d2f02042fe4e95830218aa749ce3502953a46308864e9c6f04b42bf8e370295385e25e83471c2d35b634785b91ad93a3e71a859a9d1b0acc32485e70516041410c82749d1706041f34e8981aa03fa743c0271b3e008a742cd9f00b13a0e6f2843c9d03120c16d4e7f804e03fa73ec44f08be14ea73dc471036935666a181b50012356273cc6790d1939de16382e09ceb03b40a34e739a7e395a738c67f0d1539be05080c29cdb136405085fc9cb312ec72c4e6b85d2352a09ac6750d121102099c133026a008a734c4bf09f5399e2888dba82fb17e40be46678cfe199a731c6a709f5367626d809f0d121a3c31985f90d56367473180c28a7f04c42c0853e8aa315442e74e6585d6137418f45178a2e173a0fdc4dd03f5398e0f684fa9cc300bc0dd4e5f891e39762ef861e9cb71a442204e59813e136c2fe4e57813e030a72ac4090baa10fa729c12d0afe0a32728c4a503c1393e0e9828c9bf737ec27d4e4d88822ecc0934e4b8c6617da724c58105d60f2a723cd3d04ed39162048e0c9c87163c1f44e0d83220d1c04082591c1a1a3c0b885f901853906096840903221a2c3058083029538fe015808e9c7b183430281229c7719f43044e398c16185a71bc59d1c6b184c3664e3383de2d2a718c1310b020a325a6cb4d03de3212717c1310795088e11182709c5b00f40e54e2b8baa10142608de79bce10fa6bdcd7b029538a623781b49c4f136418f4e25890e0b6a711c181019d38862be83ca9c1b06447064e178ba6385c12c4e1f8afe1af426d81d31bff1a9c31986491bfe07ea0bdc57f0b3a05ec360863303f5387609e858f07cd386e07681489c33064421f4e178d161a3c35286ab1c25385620a84449c2716742dc84fa9c23139427f4e0f88321112706c2591c17360c0a54e09825a052a703c071012938160a58d83087d380e2c383e69c03182c3014dfb9bf611026ffc17105190f26097857d06960f226fec43f1bf71a443574df98afa0f226f9c43d1bcf16746f2c6a50d15377e16e82e49b8f01cc03d862a9b3f00e401d818a8bc7178c30c46b18c6207da2fec0c309f617f43584d9989c60cc26cac025011a364600880589b0b138c27f4d798052350a6bac5d51ae7102421e4d6d8d5613ea6aec0e50a3a08aa6a6c0070026040236cc02b1a8d1b5e1fb8de68dab00ac6ae46d388da364229fc3ef0a7d1b462a18d9e84c7066c13146c58346371a361c1911b091af62e98d988d7335d46b946ad88623792349c4291bbd16162c28d6c8d0f12746ca4683885235e2329c2531a9907ee15b81fa83af06740eb443f884e10fa133c2b504cd07060cd81c0837f066c0df428985660a220d7c199035d06ae0cc81aa879710a41e5431f885a0c7a30ac6530c29190632986408bfb194c2fe46118d261842331c6930cc519ae349866a8ca31a4c34145fb8d2617ea303c6930c0d001632880048c4b194431245f58ca217d231ec6510c79178e34385e28ce31a1c33846ab8d5a1aaa334c6ad0cd118de35686368c631ab431846798d7219e2352c6c50d8519fe362867e8cc31b14330464b8d8a192a317c6c50c5d1a6636886988bcf1b442f3467d8da219f233ac6d10ce9199636886648c931b4432446438da2190a323c6a50c8d1a5e35e86968b831b5c2e046cf8da6170234ec6d90b811a6e36a85c08d331b3c2e0444b8d32112a34bc6970895) (ReplayFast.packedGroup 6 0x10bc219836f06ca2a9c7c98f12892b0cdc49c444b93ee06640748475086610c421a837506e637445658a3f057a35fc1ab8dbd14a2034400c801308b2140422f823705f62a3c225819f04ba0732225c5e1089612547c28ad093ef27dc5194a3b86ea28b2519c37506de3e6456049f786ca140c7cb8a2506de11c45538a6d14ba27246e0811913af15746da49d5892612544ea8a328a0727dc0ec89d70b8e10bc2198431086a3e542818a3b1bde0d844da8a729477171c7ca850303b2275c217843106c226d451d49f793ee3e5c5294a9b90b20e8c42a4a859e1e06ba53fc2551dd929de2d684c894eb057471f4a6d805206da533c36505fd294e1ba8a7680bb0094066805c9473196451749f786ca140a23ac47708f211d451c89f706be140a4fbc9f71f2a171a4fbc47508ee11e451c8a53023a172c2bb8569085e223c2198d368a0710cc21a8a371bde29b223ac50313ee11d42e58dc10ae611dc7cb836514d911d623c8475086610c421a8def1b2e004c1b28357146d140e23c847701d207644eb8f9913b6140c21884350606361c5334a53886610d45298def1461275e219843513ad292e6a085ee948701bc0f14a2b88da3c524fdc0d9198517d62fa865a93b7171c7ca81d90862276c7838fab13f60d84509ca8505fa2a6a500c0331db927ee555830114fd27ce01e89df804a357a2e3c1d9139a171c5098a0508623c1c17e8a0093ab10c421a807105f5171e0ec89cd086210d41818d8714010bfe2e382ff085e10c47d649bb8b8e0bfc4dcc42f086226d60af841c8b8f07644e689d513b627bc50785cb037215cc2e384f713bd171e0dc89f3141e15944ed85cd09fe3e544f18433086226e41a589b485ff18ec17f459584a606ca17fca0d05fe284c5158a170b2a171c2d98a4307da285c50785cb086227ec2b985651375290e50b8a0f085e172c4fd85730aca2702515c1d9139a27f60168efc85ff07647308dcf1399076617f8f8903b125b600c800901f5076618a81d9142628ac7ca8ab303723eea18bc02f1a85076617f8a0f12da0c5c18a8a130a0607647ca8ab28a0710cc21a847908ee29d20ecc431086a06647d489fd0a06076424982f28a073ea44fe8f7083b318b434b81d90a16140c1428a4b155e2b424fcc0331ac90c5e17f8fa912da27e47d48a4315420c5a520c22f01f90c5e2178431062e10745204aa19f52058418b8a4093fb07bc0f48a4292db3e2417fc9fd158a3e3c7dc82ff060e3e947ca8a7f151e283c21985cb086229542b9856512d90bfe54582ff154129d653a8def14793ee67c789fd158a3ee47ca8fa515663eee1b18ad09f4b058421784311f493ee656289fd03de3ee431dc02f0c753ee67ca842f086228940b0841f0b5e0d8c5164f8f958a27f421784311f1d3ede25281e49f6b00a41548d42959b16bc20d4ac5860a28024fecac5159a28341b88a1693ef10cc21a847908ee27dc6f789fc9f6710bc21983be9f1b3e342b2856314bd3e36560856914c5299e219843508f211dc5198def14cd2b365668ac51f2a3e341b88ab69f1b0d845664f83886610d47c14a39886610d451c8def14dd35be013803d00bd29de2198435147e37bc53b4acd958a2b2c7ca836315552b161828f9714fe0d845424aaf8a260364128822a941f2b347cb8aaf085e10c46b78361141e2b142d78f8c858700dc23e82c29f4310cc21883571b7a004c22c8d96959b3e845664f998b963e627d8cdf508793ebe22781e49f430dd41b18fa1141d3eb60b1841c9e6b113479a4fab885e10c42d5841a9f5310c421a807b095e0bea7d3c51304553e962d7841e9f4700440464fa19f2a2aba7cfc0d901fd3e76289853c83f7028c0fd4f8385be3e0a6b7c37506ca2b347cb8aae934316044d08d6e9f370d7c4f18f95886610c47ca4f998ae637027cbc5111b793e5606d83569f2715741e04f91857a35fa7c7c5b11f1b058420f4db7805236da7c5c243035d275e4eb8def13a5398623782531cc1276e7c489db1f0a27a27c4c431086a3e1e25182f29f0b10bc21885b108353e0e01f82d693b70c0418989da9f0317542d04f7f8832110a712c0491c493df606f8db89ef700dc0df4af983d22be27bcc5c909fd3dde1de84469eeb128c7a14f738b0e0f827b8c61d03593dbe25182f69edb078c22b81ca9ed712bc17c4f69883604dc2114f678836108c09b83e89ecb0f1c2a683be9ec711e401981be9ec30a3c1154f5f84722efa758c4791d61186e2f4861a9ebb0ddc2ae83c29d9315647644f5b85aa0b7401f82e69eb3006404a4d8f879a363a7aac5ad1ea93d5e236853c8237046c0284f5588da128c2674f5380563d4606d80fa9e9f16bc7a6c2570a713d2e005801901213d2600880909e8f002c7a2c019011d3d0e2d884ce9e83114422f84ce9e7f013c5b8848c9e7b15a42474f3b88ee123279cc5111b713cde11f81ae9e6b115c2674f33800e06da784c1e11e12077a798c5f31e3d3cbe23685351e5b117c2634f2b889a115c2654ec382123b0c794c6bb02453c9e17283c29e4b128c69d4f2388da16ac29a4f21879a0d52789cf13035d3c7e01a80509e3b15944854f1b82323b7278cc45f0a6d3c5e003801301fd3c562d6853c9e27187c2ef8ef69e2312bc03d81e69e1f39742464e5b9cb61912786ce5f035d26262f881ac8ce319c4311482d905a))) (q (ReplayFast.packedGroup 6 0x414e11c8bc490f721d41d2887aa0a304645f44ec588fe0b5267fc44d20a1263e762898e92fb0424083897c99ef33dc1b08cfea0a3113c278504f894e0bda826c06d00d6062a6adc343066a203a2e6c5cd2076404c6ad504b81c20a44112504980860b62823c4a903c521ce03b818a908b21140788872a08b001c0088094933f0ec44cf50438056025400c80faa07309fc81c5041882611127e1c0ed081e17541d88fc2a07f15fc366503d8bd63b9a7efc093170d35962048fdf1ac940ee25481e09fcf04242a183b305023f9a81cc5d1031a0ecc0768523205d40de29c8d26a06b101c361503390c605bc6f1c0ed1bc53d6e7ad82e0a05317548144d2f81b234ba818c45908be13c2810c42d19861604810502f820e15147944d37866a34da816c27504e604440e5502b8baa03ac2048fc2a017103c8054da1825a3682814c195076203bc2008fb0a04f127c26450258346069c1394fc3831a10f4346868b0c0a182c7e18122a04715fc360859aa04319fc367501f893e132a518c4eb14612ece5d98120a03b003c00e8094a037035407d4fe781de149c7944df5805603ea3bbc2bd05720e5a37dc6fb0dfa11aa3bac7750eee11aa431c3b1032a03b46fa8dd8907f3f9c43180f1107d40562ea9014a03315fc291859aa02f02dc0c55015880a10e24c5c98b0875043e1ce810f072d404e03981e2a02336e41f44fef832a0ffc1ba8feea01f330c3338d36a01b06540838fee932304b43058990a017166c804ce350291401e294890aa00b3b540969000a00714a460450018c96185a144c57f05113a0e7418ee69f97021c7e54fc78ba2148c7e34fff810e03b47fb4ffd821204827fdc0ed02513ca6794856c9ff30a3c0f04ff7898210440948e350b4117ee2fd864e9feb176422048b1810622c27f9c019002602da7f8c3b7088d3fbe6fa843a9fdb045413c4feb831a174420483b51f033a0c7c0410b82160dfa7f4c5b1088922de07680ef116d3f9e07680ef115d3f962e4857293430ad44d04fe3820e04244884fe1832a064c4084fdf9b0610f27eec5d912ad22ce07688b2947b28f46228ba3047630924c5cd83131517d601a82c50bea013a7edc29d045a096a7eccb850aca2e227ebc2a1055608aa314c62907593f562ea840108793f4e1a5837e821f043c1ad4fd1820e393272dc5d91cb53a6608380eb1d31396e0ca8e5a9f9f176c2204fcd8bb610e274cc18d1d32048a768c41307cd396e76883b51cb53f2e07581289f93035408b4fc7881616827e2c2c709e13df6070818a9ef702ac03680710e1a3e141964d339a662da41818b5e8d7706b401a86be824f049c35d856c8a43045413b43ad88fa3dea0b4c3ad10dd059e0708f7c829f037c1ad414d8a421a5a094c14d02ce053a092c12902d204927e1c16f02913f06409880f1f7f0cec4084fbd808a07327b0c24b1ec13eee47f8fb990a203ac44f4fb390b60ec44a84fad86160c3459b4135869604d27d4c13d05353e8e02481ca9f2711e47b1862709193e3e09e813705613e16023838d05b53df6148822a9d9b0ec47664f71810e2c82765c5d10a4a15b26b3c0071f4525c66228235184921ae43583a910d125a614088d4875b0ed41d6896890df21bc4b883ab12d519560158eca8c5318a432a8d669ebf01b40ab80949e8b0a540f24f2d9bea110278dc0d904513c5646b88e504fe211a776c16301253b765b8804e9da715946934ecb82ba3d1407c4e3d831a38f2761c0df06b93ace47088470756237a751c06f012125d6294852712e93a7e67a830517353a6e06e82289cdb292c0274e65804a0242730c8e30982256272acf971ef939261d68ec29c7f129c17c4dbd867a3a7a6d4c23d1e35365e2e98eca9aff0cfc7364d6583223b4a366c5d50d99357e2078e9a8da30ea43684a3981c228e2447c885111d28be0cb8a2e9a7303347594135875204d253bc46d14ed34de0518e64998704c472443c987ee0f2255fc1ed157d2bd60c88e548d0f067434349bb81d226ea568c0ab1b31105e2188416958b11dc23c8c5e957f019424b81d695670f3417c4aaf805e05841298100954300fc16f850694e7156475142658a8a099252ec23d04822bd252dc04705ad294e021818a947f11e40df4a3d947a08dc1218c9a947b3d7c5f84a39830628de28b822a8e1b10d4055818a8e171c2c386846a93670d2c1fb8bf4911f34e44478d39074e26ca122c21b048928c6273846a945f027c1a38eb504b1286625e85d309f50c86050833f09b20c824fdc5130a69278e03c83d505f1276e03781e4932306440a4498b8322052a2f0c505033d04d62ec8195026a3b3a225c503057e178422589db0b8e3e5417085cb0aee262c55f830b152d262e2e6842f086610d427f89910ad2264c4cf898b06f22a4a4c8c5cd09fe10cc52e8a6114b60de427b89908a6f144c29b45e193c6178422581d90b8e3e941b089e893ef11c412a81b493c717847cb89e3089607624eac23d035d274e2368da90b5a3cb22f0c5030bc20afc7d989f305c90fc62ec83f08bc311d40c385cb0896076417f85c713a628647ca8199146e17844fb82770cb228bc28589db035e28f430e89d50d2d27de1b18a3e8bc300ac11785e1147e08e44fd8a2e8bc3061c2e58a3104ee08c451c444b93ee112c2f0823d1f2e28ce1b28a5c8bc3112c7cb89f70a06) (q (ReplayFast.packedGroup 6 0x148c29389b1055625ea4c6c9ff085210ac514898c950310a4215898c93ff28a44ff8a8100f20be2541c5c906460e7a540ca81071227fc212818b00ea2aca540c349155a0d8c4f84a2993e20d244f3c3cd13cd281e006801f01f527fe25384ab069227c421285cf070e279e1b18aac86930c2c1a449d9870a0f34559845f06a9273e0fe886e8cdb00b40464473894611aa1a4c30d069227c41b189ed15620dc4563837515510d264f88473061a0c2417e89d9139e2a0c7a1866d085a109c2d88eed099a02e427983488cdb19b42ee82c106da0dd41b189fe939f109415d84a31a76132c26784e315020034016802b06c6428c4f38f030a3228a42358483139d279e1ba8a0693b327647ba89e6959f13f42e74a8180e229f610a809094cb27645418acf14f927fe22f84a314fa29945408ef513fd354e0148f04957301c46b04ab5802603ea554ced1142129d6192904894e308542664a2382c2092407e4a1d8012016250ac02b219127ae0388a7493c301c4048447393e227ac23989e114170c2c1848ac693c311bc1848a29139e0db455c83631552114477a83751415273e5388477058217746a94473861a27c41b18473139e113c4f0846f14463c0c17e8a1c93c30fac227830b05fa28524e7c9cf08de0c2c4f6447393e206a4239830d05fa0d8c22785b1099a08544f0809302be0dd455a49e186c6114422789e113b22acc1e6801906b52b3e76889fe959316c42664ab593fe3c0c50349eb93d627c2546c2c7076e0b82543c1f9042d27ae1b88363061a0bf422789eb15862a1c7818aac942b2b1c4f68a891e062ac24f8d0c7142a0c34184830b05fa27c45648acf151a128c78183651569433e03580710c550b06216842b05814336014805ea197177416250c982ba381a863c2fd151a0c3418489f11592431601590c4a03702ac80d50c582be381a861c50b033d39e67e78e79070143062ed843e9b8f138c6e388389e2340ec788862aa17f14ac2978a30a17b153c2e74f6b80f63daa243c049090d42ee2a68572a173003400d8090915f020c04288ae9163021445850b7831e38da243c48705b142d642e852310bd42ce2aa839c9d5f0a5c7574ee38a2e089a729c12d1ca63a447714ea9825a3aa472947eda00e1fb42938796a00f148c80345198a3214542e74c4786c6311a858c50f0a1a173a857c18f0102052a856c4710a793a5e2be83f50b2d03de0c78e9681eb03d407b80b094bf297c0c550ab8a96152423550a989b20cfc27d50a7816a13bc84a8d4a8883176c22050a5858e38c2220c197068e1102851c5850b9e161c6bb50a18a5615c284fc3a105cd427624185cea137149c84cc90b0a52256a84bc1a3041942566d9820c8edb010c16b45ff87ea0d2c68d40f3835e17fc079476b8ed61db40115093889a115c264509189560bca83dc5c509fd112e2258a0e9f4705c418f43fd929625541fe88a69ea7100c83d46d187da1b42768c15f1ea539662c38ed08a431564290486f890e3e8a435c3451cb105a6437816910d5423e6be8b7b86162dea5b4cb69211b0c2c18a8b60a11707b46394b69996a0c345b44ced83de304a5c7cb8f060a33b2844cb6118e607a4616508786260c245b050858016004c02f4e3398f638cc5c381e9188531463eb834b0fb92bce6288af317312dee18682fd16f5420e4988341125d41de006801500bd34765f9836f06be2fe2625c03d19812dce1808b72980f01e41ed813e974b34741b28c0697272e4c83b8bac97270d8c1ba8ba4892b312c1a08494969b2d345c9508181da074c5dd4e3398f6320a240c481039137f62ed8dfd09f532161d3894298f731ec0f58e3298f72cbc0f68c16983300d435f4aed986a2da40f48c7a95a72bb45694b4d969a30640f68b30989724ec19a895095db07b40f78aec972732145c981e9189541fe07d825aa0fb24a4497833b1261407e05480ce99ff33fc80f507b87da2292736c0331cd941e615c82e4979f2f641b18bce998312040e54b0f890208140e54aeb88f23c320cdc37506ca3302034c037033601a42f14ae7961e2b9c1b18aea961f0dd41b28b0ea0ef0d946244f5980163d62645c931066e24a257cc4e71aee415256ac445078d2b4e56a81eb15a52bce0f48c8a95bf2b7c57c8af2a0eb00cc35f4b4d83d62d3235fc6bf035d345668a835f06da347a68acd2706c63452839c5af04b541c601a803318bd262e0c8898a999f333c0f78c329d9b09fc81749938bb6264a31bc64d0c6e07ea6fdc0df06ad264e1a084bf1bf521ee43d83b3074e264a5fac36317e9267e076812090f33b344cf88789bc3378421e506f8bb637ea73ac18d1ce941b635584f8a013061406742e385720b8a2cec57f025a40242ce506b860a329a7e2c47f1f890a2e202843e84cb09940b7828a9c0b065c7024ec18a460ebc2008de49b5f36bc1898ec09c0b020c2038e04a0d335747645067806e070270dc40f1c3535ce2e883b51ae540ae14083b5205540f681e8e529c6f174471b502187e640822b1ccb30ac632da680ccaf1a0a159468050658d4a165a831c4130b6526264c48050933f0ecc4cf50519a060c0c66f48b381de22ca72ecb0920a232ba0d5ce5d0355262e096898a9d0710247415061897634a282fc47f05b9417616383c0a0b712ec6f35059975608ec61450578a2608a282ac0ab0659) (ReplayFast.packedGroup 6 0x28721ccc34712710e5e4f4839715963e5c555836503b10e5e1ba8363141a3e5455543918baa3e021b5c36b178e0d8c5e0436b86ea0d9464e4265916e216a10dc5250afe174410d827d04ca1b042cd85450d6618fc122836b1d950996321864904c90d2620481911bc905e61fa869282eb0fdc75e8e3b0d2505b60c88e0a821f10b40b6810f085224da0b6c16d088a0e420b6c39d0722043c1a4851f0b7610b40ba816d0b6e10ac20a8413072e05e41dc898682f30e4420a84130692043c21283990a6a117c8588501099e024c0bc4501841e08548184397876e0e5a1cec44707210e661a4846d089e043c5548d3b02f10e5e4d2887d129622fa0bcc30b02f104ee09d8ac28723043c216842712710ca62d684ce85a73a4c2cd413988da131a087c10f02720d24093c5af0889043e093855d0692109416985350a1e14342e7842b0652043c09c84291362385446482d3024e15741a4853909c6409c44580ed04ae0e42194c349024e157416985350a1a1444287850113f614e41178139021e147c2df85bb085216dc21583971c2a0ca42058a0b09c6409c46284bb0b2e2ac452486c701a6111c35b83530742210c2b6867304fe18f486143298692049c2ae82d30a6a143428784250b9e138c16990270692049c2ae85350a22043c28f85bb02ea05b42db894b0692147c1944397821e10a4215894085a704e40878349085210ac227846d1b0a0b4c70a89b1135a12ec5548d7702f10b4e087842b11460e641cb834908da043c212842b073a222c554830b01da0bc41e682d312f6406c1c843298b7605d40b685b70856221c25d832920150e761a4851f0b7605d40b685b70856252c42a43998692043c28f85bb085205d40b685b7085626c44a58882872f111409c439186162842194c3651561049e0938139821e10ac2138942824f043c1a48127088e10a421583bd135e3854820842b118e222428f85b7136e3ffc4b54127821e049c70a83490a3e16ec0ba816d0b6e10ac45d887512962652093ca81021f043c5328447076e043c214892c821f043c1a48425027242c409384471c2a0ee422284131e4614d455480af01560f3418582d392f6023c0bcc30d13d9049e0878425069204e4858842705a60ca419582bb024e0e1c0bc87bd13e22aea0bcc10f02720b4c093838706520b82093c139021e0b4c194854d0ab2170c2128349216202ac0c0839707ca0e8479183910692147c2df816d02f216dc21384ff05ca20d40268399068a209c09387f487332604093888c8723109c27f882f068a2672194c5c307220e62169c185084a173c16982b905a20c9416384270f7a2aa42c642d3873e0f641954139821e02ac0c283490b920ca4193839d073e0af428882d3077204e21f1c2e5078d0b4e2e4810f030a0ca41cf83490a220af419380ab030204e472c8aa90a6904e6271842715521bb2087c8770d6a265c08782d3077604e419686d306610b4e3dc88770d6a043c4cc83c68273266c1a486b50f72161c08782b9070a0e2c1698a8906460c2c1f483e3027604e42d5897b00452a262c38a0b884a173a4cdc877084e1ef24ccc99706920b1c19683311332115423382ab0a7526661a48999150614441e68473141526662c3834902fe0e242d783e48f7321dc35a810f06921ee41dd82c7065a36641988f2f12ee0bc415d842714160f3454184d112de25ea4bbc45508ce14d245ec811068a2542093c27f024d1ee643b86b5132e043c1a4897705de22f42b786d30f7225fe23684ce8da70bc417782bb0692109c27187bd0da60c244cc48bd90ee0f1c08748778d6a043c1a48425077222f44bb897f06620e2c43b87b986121ee24bfc2f105760d242718f2f061225fc29a845513330c2c56383cd150625ec268497f85760d24233851115061344185897b95620d941868a11005627b24bbc62b06162aa427190271511252e2078e8f1c3522f682086b490ef11b485885348f7310942e783d306162b1a35ac10f0852109c4bd8349021e0e84214894b12fe266443b86b50f720a0412589768d6b10a44cc83490a3e16fc2dd816d02f216dc794856d01da1ad445e86a51c1e11144cd83eb0616165a4cbc4eb05a20cc24bfc10f078e252e21484270772252a4bdc3b712951ee613f8d5512fd043e1a48429084e25ec556810f0a22265c1cb410f8b921ddc08782c706461ee45548a30955b25ec21484270662265e1638447132d1ee621487b888e70aec236847292f70d24212842712f618ac19882bb05de0b1c16889f1216211ac22387bc93e30d24236830b157a0d7c1b48ab1079a2b1a4bdc34913e225ec2368aa9079a282a4bdc34913e214442e4877709ce13ac4bd846a95530d24236830b15130bf454449f18b922ab41cb497b888e109c73b87bc869327c41a4897b15512b0e09c8022957728c4195833105de0614859846a955b17141918ee107350e660c0832507d10e5e1cc8397030a17241984aa986da2aea532c4270852252a3f0c32b065a17240c2839e8ddb28c43f083450dd928a62c383e893ff0cac19685c51d150f8e1f083e30b8a3a524f3c13d1c85265682089949357074c7544995885626524bdc97b13e20c241b1830d05fa0dd4532458d8b161634235497b92f60d24561837113e12636055833092f70d244f889e7131a27fc4f884290856109c4d583bd135e)))) (q (q (ReplayFast.packedGroup 6 0x2f861b18bf097b70ae415d82bd17c22f9c18e8bda9e230dd45ba815f17c13c1607d8bf09dc30d8c5c44ed39a320d8c6944ecb832a3cb265ec33b19793af6373833d068e1ed46c487c08eff0acc15b877e9c431b6c70587089b33136c26c86ff06661c2236ec18d03261b72417c197105d1dde15d82bd0d323ba42be87768e071194229846108b60ae415e85430a8a1c2c76487029a0b362468247a185720af42a185450f4119ae3358651066e0bac7d18e208e0b0aec15e87048f37114c23082bb099e36623c1c2b9057a1e6c76487c68dcb0ae415e86e48efb0ae415e877d1d921e0a69ac2b9057a150c2a28d349d7341943454eb584361bfa754c2150ddd3a5615c82bb067641543da47d989a60caa3e1c2b704361e1a3bbc7db13ce1eb238ac4d909b61f2c199878687471ddc1d187770e2a0e9c3834715874a3ddc38a47778fb20e843bb8e951d5239dc3df83b50f853aa615c82e10e0d1f6675487d508ca114c230845b0e160ecc3ec8f770f6d3aa6232845308c2116c7544715874e1c521d1c3a3074e1c42754c3b10e153a761a186c29d2b0e842234e93986e31f40f48b6a9d1f060c2e7499b84ae266a5cac01d08c2078c6f582e3169a03346e4465f8a9e09ca1a9c42b08520d4a002c0050cbe0bb2457c00f115d2e3e15d8b9496ef2ddc5c74e8b992208e4664478f8dc6382c3c7476b803a008400b800f0ed639de15c82e096ef0c041898b769acb17546b24b1d817a2c724cdc021001e266a171c2e30e912e565ca830519dd339e15d82bd06c6339a738c47d20cd396615e8bf31c9730041b28d169c871d8c39b875b0d7a1cca71dc4db1325389e1f7900e9c170ae415d905494530aec15e8a289a3b0e8468e4e05832e030a6f8c1971bcb3ad421f4d9d899e423a6cdc197068e37f26ccd01d211d362615c82bb161d086e107821a8827104c68948af803a02423f4c4bd20dd086e10d88af0fd135de15686f28fd31fa4156871a8fd31d8c37083eb06661d3438d873304220a7c3ad8743067e174c26c87e90fc91c1638789e70e0926862d8908e8f431e8476487d4915f050400e800f0422023c431c45308c20aec265908e8fdb0aec84747e99b362862369c2bb0da51f9625e8ee68dcb1b9476486e88bff1b6c43186dc88d3100c1f686dd17321baa10dc21b115d098613087e50bb61fa2130c5d70bb21f8a10dcb9906661194010845308c20af410882ad053e0aa42c8853d0456086c56184690bfe066c5d7874d0eb61cec3b187530e7e1d0c21684d90ba609844d045ff8042003c07f421b88ca0ab422982a90a7a0a7c5cc82b9057a1fb42ff8ec90e761d8c3af873f04361d0a2ffc2bd0ec61d4c2ff87509a770c0c67048af803a003c04688ae9a6b1c8476487269a47020475c4d1385760af47b94d0586860ce43e54cbd89b241ba457c8af08a6118410884ca915f0aec6d743f18e3e1e543c9890b115e0fc2341c40f08021caa333ce270cce1a0a653c3bb0eef15343bb4bff88a6118426784fe97d310545cc4bcf8a9a0ee43bb433389de0ae415d80b506652f0668983631a412b2e0e98aca973304dc74e4b5f88160fcc3ef4b0f89c60caa565ce6f1c9607ea563c0b51a692b0e2a7827504e6061c0888b0f0b9d2af62a782731be240b255dc523076640ba558c341097637f21fecf5307f92ab62e783d911892aae5ea836519792aa62d3909282db04b4203808702d92a26682837517d12a065f8836519f929ce20481911bcd29961df85769493120c2a68f00943b127c25085ce9427413480b480f868a0cdc4074a0d8a520ec45064a11875e241a506c4010721282e2ea8409207927ee2278f1893e324ec19e895093db0c0c65349e98a220d6a4dbc5c90aed26c6295852f08d526be7698d22935b255c140890884ab144412a85af215926964d28bff06da30224d2c36f06ea349a4cec5df0849266e0b081009333120c2a682dc932f1a4c5cc869306162e124cac54d0735261e19c8938930332cc1868b6692f72cac1868c2c92d7138c82f494b8772111a4a0c1971fe924de2828235033d24b62ac8fec916311e479e481b9162206a464cb71091d231e25583d305f112be03d84af03c5231628c835a917f0f4c84848bb9e62188a45bc511079a0d6a340c22f213519a68348d548aa3077c0578f108797113c22f853c863f10cc2a8416b85d616040988cc307961a040b58669063d223610181ca91130e5416e44eb852208b2063c071065e13ac7bd8446818303040b580c68c2b0ad40838614879710fc73883ca910f0fac2224883868638120fbc087098207da3fac1df03c200643fa487d93ee21de7bc857290eb113422c853c90e701fc6bf414f816a14640a7484383be01cc43948358a9e15da417c5db08820d1c6ce482786ca2f5a0cdc19b179d1fd622b845f045640b23ded0b521320a043dcc52312191ad635a8b9b06162e22376c16108891b4e263908e8d6b0c3418a8d108d270c3418a8d0c8ce7128c17c46439f92062a31fc46308aa133a31ec63d16c20bf45af463d861a41aa1fbc30b07ed16fe1868315188516ee1858d88898f118422984c68b6f069484b459b94e621bc2904501821a3df42a7827484430884138442588f212321fbc6b9061a0c245cb419f88f2097c247869f1a8218e40e08003033d0e5e1cb8431086a361c509439d8022) (q (ReplayFast.packedGroup 6 0x33740a5836506c233945ef899b19c1052e15d82bd06c63372047c0690ebe11940108453001e0aec15e808f0296279c2098be90a6a1ec42918cfd06ca3c120a5c08f003a36243af846508a6052c29a816d0a46079c22282bd0842057c54041e7860a079a0b6c7df05d61f420a5c08f08ca111420c82610fda05b479182eb0e52052c3b94261883240720b6c01d1b12106439284650fda3c8c3b7814b810e079a09ac06907d60fcc20684d31a261eac1538728811f023c1f5849d1a26134a047c06905760af404789e70f5a04d415e82bb13ce01a420b8723032228a4095875f0bb20e8c21c868b0c160af415d89e70e461da4043814a826b1d7c03482bd0576023c4f387ad0bb20e8c1f087b10af6148c0b6408f803a01a46c4808f0e120bac382408f8ebe00746c48179011e098417581350f0509863af801d07460ae415e879f1d920f041f8876a82f31f6c17587ca811f1d7c13f85450746176421c900d0d1a1adc1ba856c803b01a43af82bb057a05e43d789e70fba023c13087e3003a31441f983a305720aec15e87e10f9a0cd421c8ddb05720af476487a30a8a0e8c389810704fe3fbc2b6401d8ebe05e403487af003a11ec2328453060e14ec152853488f7148c15387ea860f0aec15e8ceb05fa33f2047c01d057a0aec03481790f5e279c3af846508a6023c6288e0f0a6a1fac26385231a3e0c2c67e408f82f2023c2e087cc811f00740bc82bd057601a43d789e70fba0e8c232845305d6023c628853f1efe339c29a8cee811f00740bc82bd057601a43d789e70fba0fcc3af846508a633a420c8cdd0a6a1fac263830b0a4633d200ec01d001e02540bc82bd057601a43d789e70fba023c3e682eb060e1f8c396847b010e1dac29f8c51061a337223dc179057a0aec03487af13ce1f7404787cd05d60c1c3f18465057213745ba908f06c63c8c23d408f82f20af415d80690f5e279c705872d003a003c15d82bd011e1bc404185c118a22dd417e8b7e8b830ae415d82bd0fc113763ee83f307460aec5bb84dd18a214fe1db87c0860f05e415e82bb00d21ebc4f387dd0e5a04bc1f9875f0746007400784370bb2376420e86890cca0c1c3c48d370f9a382c04786f109ba020c1b28e9c860f0af415d89e70fba0ccc76b87cc82f305e443141e7857a10a20bcc01d001e02540bc81e7115e033417182b908320f8a0f3c75f08ca114c15d8535098e079c29184bb19ea0bf468841e788ca114c29a817900d2007400782b905760af43d889e708421f7c369815f03ce1f4482a809083cf0aec15e82eb066e33945ef836719b905e63af846508a60c1c29a84c709a605e40f384bf0ef5134e206840b0b821cba183c45308c2132c18382bb1b5e0a9c80e43079a2601a43d583f3060e134c15d82bd19d20c0c68c44d380d2344c3d583f306961ea426984bf0ed1134e15d84d319e1137615d82bd19d20c145c544d385720aec15e82eb0fc21e9a24ec3ff07e61f6a0f3c2bd1da505e6291906082db101417e83031d7240520b5cdd31d3d01a63af816b0a7e05b43cd828500421194116840b0a46114c29a8017003a118422d82b905760af410d81e7039e05e46798d1b19b2327c6448c6b0a16034c23e849d00d105e622984610576058c6ce416d8a7e102c3af852308ca114c0b585350042003c15e817902da2e6407d8c6882db1a740bc82b9057a3b2429f840b0ebe17442bf816d02d60acc3688be90e4e10ac33e869909a613745ff872c8da30ae415e8ec90a7e1d7c291846508a605ac29a842307820e8c5c7815f1cb11a760bc853f0ebe148c0b68d3517d21b443d041798a7e102c3af852308ca114c0b5853508c20aec0bc8cf30606133c694417985720af4764853f0ebe1194229816b0a6a10840bc81630da505e66c481790ea519f629185d1204505e620585230ba205e43e38cc30cfa1a720bcc40b0afe0aec15e834b02f233ac33e83030d82165a368d03f0e051a7636090188b830fac5cc8b5e8a7f05ac3b1416d82821e6c0b5c53f02d6104c3af83a30eae17640b687328a7f05ac15e84170e3513ee15d82bd19d20d945f1416b82d611140b58e0f057640744d044dd85720aec26984d906561c92214cee116fd0c1e2298461099505ae3af816b060e1f6c3b983a307e3085437583ef04361e12183c16b042a0c1c1f6875f074611940108453001e0af415682ab083a14ec0808c690a4e0fc437143ef8686065c4a080851ce50c1e0b583f304361e1c6c487cb201e3414754410b8696042a0b5c4dd0ebe0ae415d82bd02d61e0418387e30fba1b443f087d6860f05ac3c0833304c20acc3af8a2f085216041f787a10f0e1c5437785c10d9e0fcc04f83450bf21aac33f84fb1c5e0c1c06181930e210fbe2c0842906660984159875f07460ae415d83ef068210e4348853f0fb21a7229fc5430a8a1df429f86e4945f1f6c3c286eb07fe0d0426d8197145e0c546fe416b84c20e8c10d8e2709b20cdc0b587db0dd60ffc0cb8dbd060637f2713c7e30fba1e2419a8e2689bb382c3c0821b1cd2136426e87889cd309841d1816b0fb61f741ff83351f9a1a3c3558e690ee505ae78c83ef066a05aa78cc2b30ebe1e84810478184c20acc3af83a30f961f343e484270da20d041f685810f0610e42a286910d3a136c10d878087c30aec15e83e91ed20f826a4cd491ded) (ReplayFast.packedGroup 6 0x7d4318864c82570e1471241258ade173a085c10b06821232085c69f0bba0cd4161408f86e60d9465d402188f2123a00ec54b0911005e5f98d1d1c95003e3a480170ed600741de846508a6118422d8775002e1bf400e8017011e008400782bd02160aa407d819b0a621c747e1877a8217005c0958766802f042c1f0801682170ad409281950746042c21b816f1f9e1a3c355821b09e604ac1b5873a802f37ac095808f003a157400b800f057206ec02f8afd15de3c4c58141bb843637a415a8125032a042c2ed8437011e0e8c15382bb06760d1c1f981091d8e1814346843d03760aa434185ff1c160aac3e841bb82561e3a092c3f1037600743a483bd054e1f54215810b0e2a04ac3ca87c3056a13cc04783a308a6118415c82bd05c614c426487e70ba612f465f8ca506f60d943bb860102490b8e0dd801d0e920ef40958795011e008400782bd03360aa407d42b58376007415a8711077a1c1a15ac12b0e02042c6cc83a3056a388419d82a905561bcc38b81910fd10ad608583a3105e3ad20ddc453021613cc23084cb04360e8c5ca412b8376042c1d182b505c61c442ed830703221bcc095843907d62e641f6870e82570ad41718711060e064409581bb0216086c37f868f0d561af46bb8716860f0b8c08582b50e220e8c0958d9913250b8e0dd822f0042003c07f82e28577042c047801d0746176c7e88e4d020a04240b6879c856b00747bb800f004208bc07f81bb05c61c1a0ddc1bb088e05bc0dd8e7682df042c0b787be8377042c00e81bb056a0ef41a286e6856b0ad40dd810b09e60aec18387cb0666085a15ac1bb021605bc1a382a706fe0ad215dc10b0db60d1c38841bb82160f240dd833b060e1c420ddc3c905720aec82a87b50f960a9c15a83eb07da06ec3e44307845e023c010800f057203fc0778307063a2f221e4c2b905764154117801d0042003c5e783bd0f6e1c1c3da80ff082603bc1e487ba85c703bc20b412b85c6003c0958021045e03fc15e808f01de105c0cd810b011e1194229853d0b562f5427b8bd6882f023c5e64413877e08bc08584f308ca0084229800f082603fc38387c50a7a131c07784bb20050ad6085833b068e388415a83f38f8e382c37442b58216176c04783a3032a04240778fb082df3a5475e412b825606ec0b7412b87461dac085808f003a0ae415d82bd1d920eec5e787e10f321ed43df8707020e176c19d812a83770af415d84451a262e6415c89ff13ce08bc08584650042114c00781010a7a06ec15a833b0e4a357c3e842b588ca08bc229853d001e008408087e71abe1caa0ddc465045e114c29e800f0042040411581bb147905be3b5822f003a1194010845308c2116c00782b507e60ef407f841702de1f5438587d307da03bc5f5441782160d141a086ee82df003c010822f0ed6007407f83bd0216023c1d1841706961f6c38785db02dd105e15e8cf906e62f9a1f9c10b057a1edc3dd86e706960d141f98cf8856b042c232845308c2116c15c82bb20aa11143ba876f06760ad2183c08f05762f2a15ac10b0bb6023c1d187710dfa05be084812b81de3b2a085c749060e0fc43ad873f02de0ad4047801d07460ae456882130e9a1cdc21680a30e920a9c7bb87510dee1d5c08485471d8e065430086050cea179c346810b02563f543a98a290ec50fc602690790e910f86026907887930d2c5ed437f87d611a2183c01d0436153c232802108a6116c8168fd70ae6092c29e42e388ca114c230845b0df5079e2018da082df0ae46e482e4828f16ac267408f8dee00740b7808f003a1194010845b028e08ac0f3854f043640b20a3c3a3028e0b8c18384f30eae065474a8fcf0d1e1aac10d836b8556390a183c147042a1d6a171d079028e033410a8862828f37240a342a7994e00720a3c2e3011e051c00e854f08ca008422d821b205a08ac152c24b0ae5051e0f3821b0552023c3a4801d077a0eec36e877f07461d0c37087510eae1cfc39b871b0856042404f812d080603b430a85e70d2a1804304843b024202f40a341e78e7609ec39f417995a62b7a0b7cf770e9105b62a78276811f0a7c047414b8baa10f209ac09f1c7242ba047c29d05420af415d89e70572023c764813501de008400780fb08ca114c29e876305760af42948be517f20bf45f041358f2e1c7c3c98791031a04bc1e486850c26386a047c4650542114c29e8021001e03ec10d801708b60af411481cf175e023c12f836a811f119401082290542114c29e800f01f61e94390878b0a5203b45e3823103762eb2034c34b06fe05bc6fc401d80d21d7c232802108a6003c15d82bd011e04d429a801d0296279c5f487b10a460bf4183836501f62f920a5c08f08ca114c09a8535003a111415d82bd084205e4186814b19d605b45be414b85760af41b18f10803b04d4269846508a614d400e808f1b1201a415d82bd054a279c20d82fd029504d600e808f1b1201a415d82bd026a079c15289e7054e1072152c7ad066a1e9a130c30d04c1079e09a808f08ca0aec15e8179061a079c5bd8b751e4609861b18b7c83cf098409a417985fa023a09ac445011e0bf400e808f1b1205e419a80690f4e04d4010800f03cd05e600e8d891a2604d40348021001e1eb40bc81e789f60a9c07d416d86ca057c5f2414b85760af4674836319e5023e04782bb057a))) (q (ReplayFast.packedGroup 6 0x11d478689d0872f046c1d78397085e10c44da85c68237046c185830d083a27bc17e86df1515107621a8431075e0e5c7c3811b06ea0bf47d58a8e830f144c7b0411b830e2a5c08d841d1525046e6e0855d0236283c7c18a6b05f63c4c5338a20883b3e5c7ca8aa506ea28120c3c18706be3e5c5494189804a03340c1cd910121046e08d81830312272a08dc11b03071b847cc411b8b96060c370857502360bec1d78397085e10cc218888f083a2b040a086e30a06282476f800301e51b8e1d78161072d046e08d86e3023627d408d80e903b227441d789b9072d1b8e1b28a251f2e28ea36fc431086a361a31fc5df1e750626371811b0dbe27120c3c36f06da285c1af8f95156d060e08d8a1b0312061c2178433030618fc52f83c10dbf157417d8a0f08ea3c3231fc42f0866172c1d08577111d140e08f863e8237046c21784330a0626ec1e0888f141218fc56089cb141e3e346da8a6f06ce3e8455345038236172c2b9411b941e0bfc4dd8f9702360d944e4411b88ea10bc219850302361ba41e0855d091e1a8c2f98051023228ca08dca0f0a0611d421784330b8e046c44288c8889700cc02842fb85f6172c2b986df086606240c3842f0306223c1e08a5e85f71b7c3738a45045e0ebc1cb81870b9610c421a8513089606f413b8229003216bc7ce844f08da0bec530830314a91b9e37386df04761b8453146e986ca2a9a373c5c7075e0e5c0b08a408dcb001c0e546df8dbe0bfc1198241137610cc21886e114a23e446e846e1875e0e5c217843115991b7e36f86e11f2e171c11e836514491b863708a2d048227d2370c23d047e285a36fc5cb0dc215cc6e085cb0dc21b7c2ba86e3885e10cc44746e1875e3e941cb46df958208fc51346518492355a31fc189030e060c52f89cb0232282231bc0a109b212f42fe40ff8012006407f4633a002393a2fdc45f08a2132a2fbc5ad09990ebe1d783010bed0ebe7c483ae8bef0c2453d4503806600d4281452d800e3d221d7c431086a361c188831313dd053e2778435029d01a636586510d8e19e4034437fa0b2090c82942eb973607a464642c58a6614b4235410182020ebc1d8885c820321641d9895281ef3524162401f9daa3a44704401b81023ada006c01b001a1d8200dc01f05561ce2006c6f5003e1ce400682a90e31003636f819306fe1cc407b809f003e1ce415b801b001a0504040808d08d20a748028740803f007c0d381a30dea0a0413d875d0cbe1cf200fc5f7003e03dc14f873105d604022fbc01b001a023400f81a703421b7c3988719010216de5958b6b04722d5a29ec24317790dae60881ed18510aee0f68c528203069c0d081a518de304c11c8c7c803f0dac117801f08ce28ac6c2401f82021b7c15d853d003e0ce43d9401f88c6006c17b822f08ce007c22a800d0672111c1de80ff0a761f3c29382fd034e06845f28c99046e30f229ec755067a1d2a15dc6df02020aec3a586df02020cf43aa87471eee16da15dc3390f190ae630590ae82d7074c31b8ed4820305ac08080f70dbe027c38c874b0e62063c04080c30bee18cc0fd81d305421d02080c6df02d6040414e80f70ec21c643988741031e020472b85fb1da9040639c846708aa14f40d381a1020228f20b5c46300360bdc85c82ad055218fc15c82bb0ef21d94294816a8dbb011c52946db8bb63862369c0831af504ce09981648da30cfc7df466b87f2136433546bd8ba612ec75546b78cd2121c290469d880a2ac223fc47f2139003e00789b08b1b003c2c6413b801e04ea099c00f02651a5600790aa81eb003c07a4685801e391a341c00f217d19f60078a308ccf003c76c44ed801e13b2326c00f1d0d18560078ddc8c27003c6b44601801e36022ffc00f1a79134600784d08047003c011446b801e11aa2f3c1eb03de2cea2e6cb2503da302a2e0cc5503d22d122dbc2a90556119c0d3801f03421154006853520fd16862a683bb0aed10ae0c8842a8b3f06446b245818ba621aa0f3c19103cd0fce10083f28adb095c6fb454789062222275c0e109d5088608682208a8b1524850453f80de3aba298c10f140513ee08789c689bb043c54e44d3821e2a62263c10f146912760878a5888f7043c50f4469821e2772232c10f153d11860878a7888b7043c5484453821e2a8a21cc10f14d110b60878a948163003c0fc80f7016110ae2ea8e82883309ec74c4417810e3fda209caf913190fce25485cc87e3176481943e18a2239521e4c18d1ae50e8e055862a86ff069c0d1810702121cf4496874e8203007c006810086f7043c523436b950e03da183c3431bc90bae0e9874085c724b41e04213975608cc61440f78e6a0bac07b821306d60cf436f421385c6084c3a5833b0eb103de39a80f7041e1b7a07bc2eb0e6a0b8c3a580a104221d642ed84d9060e0ab439880b90342006c0d2800d011a1c6463d80f6860f1d64398874b08aa118c2648761060e12f4439436b85c61d2a175c2eb0ea90cd66848c3f03d63202199cc25185a08cc5d142eb8e6a083c39a874705d6111c00a82e308ba0edc6ef43078342069439887590e960cfc71942eb802a003402c42e3816a13bc2db42bd85d6199a15dc1a1034a38ca15cc46708aa14f215ac38b05b50a9e2e984bd0b310a362e987e4843716842da859e8377074c26d8dff09f105be0988581051a) (q (ReplayFast.packedGroup 6 0x22f41a18341102526ee3028ffc9203241c480833b121126e628b8770936b153c36c49af935e12ba394ce310e5126c682788c7072d0d2649a891b125e0d2444f49af9c62353a4d1cbfd06ea34924d0c3611a2d266e22884c89187230c44a48cb83a623da461c8e111ce10ac46c48019186200419e88ca8da322a44ac89510856248a1cccfc113e23f043688398932719f41984967831a03b4207859c92cb369410f49418016370a034c3f500d123462e888d08d7b0fe435e49378822394a3ccc5d70f3124b60c88d7484470434111422d8a3608b22a3c0470a8d11ae26284c3042a00342354135831e04d2130c2fd04c1234613f8aba919b352c43748c99ac632a2442c885061627b2442ccab05fa32d23cbc3690f2d21ce44288728f2f0db43cb48c58e163b92457c12d1d591e763ce81a304e1224e3c98ce1060a2e0a3c9c3090f2522161848884911300440e54685a04a1a12442ccb5062232c2439cccb061632c2435cbeb06ea342a1cdc4d10735012e268838500951b1606f86c4887f175475c843e8f270c343c948638a9a15da421cb0b02322faa18fc31f072d1eae0e487ab038d12062728480901301e417a47fb808a072a3f6c0890116008a3f5c40510e11fa637186d908da168c26747e785ce236a162c4df09c20b147f24571843e07222a2c54f0ae215142d2852f0c2a145a3c1c47f0f051f9679a84fe8fc70f4c20d471f890a1c7a3f0c935125e102444f407d82fe01f42ff42798112022c13c47df82da0f023eec4050f8908b614c80e104591cd626284c30d2a1cd42d186e28fb7163c80842798bfe008c0c580e104f114d623685348fb30f4c2c847d7820e40a23eac5d51be51f4e43782e48fa3388c6c987868f9f252442f83ab12a91c3e275870e8f9b36e400b471b886a1c6a3e5c403080222b23e4cdc71072004416e45358aea14d23e3c72b07811f1620888a68f87421c658830d16c917062e08c0e8343068423882c503691f060f581ef16a11efe06a8df48dcb06d46a1844d0dc91eee22684590a691ede57b81eb15e11ed66398b6103da32d23d9cad715de07bc58247b1966a07b460e47af83be1d242e747ad925e21441d5892a8f57113479947a9836a350c227800905ed1e9e486885f0502256a3d2caed0f4a07b467647a5965607ac5a3471f848e09d2385c71f0e1608fc5f847a383261ffa3d0c7a1046a09045df47a197e208cc64d479f84fe20223cec55304e901de03b8f448f3724842bf89548f3317642e889be8f2f0dbc601479582322fba258c5c309611cfe39f85ce81cf0e1c073479385fa2de23c8c5ad08da1b6426441e1895a0782258c4b10aa51e3e2c78fa8830700940c1478d8b0a02523c5c46308aa13223c4c80904f61fc23a4c0110e911e1e08d82dc83c30a5c0f047858a3236e21cac395064a062a3c1c11b05b51e0602281c68eff130c26285a70efb154c1cb477b8b860a4c13a423b986e308c11d8ba08ef30aac15087779a8606d40048fae8eeb1cac0c547738ee60b923a5cc350e962f5a3b9c2e70776417a392cd43036a001c3924771843e07323b7c191031e2042377c3730ddd1556377837518d10c7e18f855508d51dae1e390bb077d1da60ca8a0c80a3292c02847678802379a007c00f1fc91d9668885651a191d8e6d889ae8ec30d941ba8b8c8ebf14643adc0df1b711d66591836316351d5e26088928ea70dcc1ba8ccc8ea30dc45e9474f91a2100446645538aae154c235474d871637ba255c4ab072d1d2e11b8c928e93006408b47438dc2039a3a0c44507811cfe14a818a8e7b0e3c08b473b8b4e0e5a39cc51b0b211c3e387818a872b011c1ca4583899e160c2354737858a1cd634a85728e67021c04287fa8e5f3f645b0472d8aca24da395c2e5071a0b9a394cd4f211d1c9e03c8f6e8e4b11340e6472382322b9a390c5c30ae51c7e3858ba28e3b13cc79d471b822e062a0a3c46d028d1c5e01984791e7d1c562bb857908da1a52389c0c903151c4638887f301e21fba388c0ed01de1fe2300c6010b6504ee09d83e48e1f037408b470b847a09046224709894a3fe2383c50304511bfe37f870716de07a463f470783d607bc5a443dd87ba3a3a1f3c58d07cd1c162c3813e8e071c0c11e8231177d1c0e5e68237191d1c0611b823d19211bfe5968c3b03da305237ecc1b166607b46264395872a3a0237dc667019d1bde291840f043502c6058820c8deb07f42574045808a01040c546f38a420d62378c02708391bbe377836106e22fe2377cbf518051bae03b818a8dd3153c2b943498afe0d2236ec50f12ca12ec4b3450f897e13044d1450d88da3d5c1e5850d0a1e1b8c264411b82361b72373c11b1d0911fe08d847e8dc7046c567412582360492370c11b1dc51b7e08d8a128db3046c50e46d582362ab2362c11b1189190e08d86428c9b046c74445cf8236210a280c11b0a01172e08d8dfa8b8f046c51b45858236413228cc11b0a3115d608d90b08a2f046c85e45038236145a06fc11b01bd11d608d864c886b046c6cf420b8236082a219c11b0da910c608d8584843f046c10f442f82361b1220ec11b1a8d035608d80d4875f046c36c43978236173a0c5c11b03150b4e096857f05a50bfe08d85191d850bee54d83b1190907662578e1c8237046c0ec811b05f60e5c4e68f9b13ca37042ae8a0f05fe) (ReplayFast.packedGroup 6 0x1f9c3b587d50a9212cc172842306260b4416583250e1e14cc5c28b89167e1cb45ac45338a66205c1a189548a6720143ee834316b62d0c12f891285a326640088f6e803b1e4c14e82ab0552085400682c50a3e14cc092857b09421f9c39b801d05a224ac36688c3010222b444e903f114d0b4616482d1077d1b3614e82ab125629547f086cd11e6229c49080ed081e26aa534c21505520aac04984230f85297e315899b01660b6a52dc1571443085400689b1858a13fa461c8170d9a20423a9c789100d1d463a9875117b10fbe03a82f882af055c1e38792859f13cc4c0897b0dbe06b20abc157059e0b9c10883ef13611fbe40a82810fe10fbe17384b314a6085415482ab053a230c52f87d5053a0aac3f78a2114b6299c1f78343080e262c492407d830a01f2533c8ab04fe226a402c805101620443fb81d314151f260f0847f0f91055e0ab82cf05ca0b9c10a84f30c7a1f0c4c084a30b62051c267846f12f61b7c0d7822f1bee231482e89868f8f3a4c7c5830d162d1b7e30f85df091a11e462c830d1679055e17282e7042a024c0ab905d05ca046c10882e7042a1f1c36f4a63912e074c44e42cf859e1dd252ac2ab053a29524d8ca5f0e011dd67bc83f7211e361417989b107aa1dd2530c2531bed297e29083c08eeb25ac03a877494b71e7c40a42cf946a0b3c1e0496b89fe0b9408d896a859f084416748eb855a024a167c2151b0a0b9439582cf0dbe055c04943ef84fe1e7c48983ef11d51fbe42f884f107a212449b87f08d67065c0c887ee8ad71acc2b54a59930e38ca413c827197d295647c8927102e24fc565895494a70e8451a4a51887634fc525ce051cde027c4774a47960e090c57148fb8a320d52380c70111f5261e6ad89871021245e0098916948b238c25d88e6948312f449a4a3da07224ca51dc21f0ff528de6678b6687270e4c3ad4a35888e1e4a243c15f01250b5624382d484cf099c6474a338b5e108a518c1e1072d07760ee820c945b13bc56380b521291f9e4708803112a239c46c8e4112591e4e3c987e687bb0f740c547e182ba024a16ac52105aa296c24182768fab021c04287f68a8f09cc2a382708f271f543c987e105ce24c4428892f032a083c71d88ec8fc31e4c09182a905560b9c498880d125e1f8470b8934944f13bc5134a1f901a0d0c4974793945a15dc2a7854b0f2608440e44793945a048c2bc8a1f0faa1e4c0dc8a308f270b9c11782a90f2528c610a82e714622c241868ada946321444068b1d1cb928465088850945f02f44064793842a13cc406889f01022e445988793168128b617387d50422085449988ed101a0fbc4974a27816a0832510c91304fe254a50fc123055208540494a11921e09fc499497d8a4206146c6855704ed24de0e98936925721643f8883d10be348c429455b872e11fc2ad4917802204fc02248cd800e2ad2431c55304e50aee59c82bb18411bce1b6836f17b11476379851c840f0784784903b040e0e5c137873e909b0574821482f919a37ba3eac10110c60bea384c21110dd0ebe06483ae8bb30a8447e43c9897a06542ec840907923fac3ea868f0aca16e483647018e02217413e884c8e030a0448b46a39422242a322ccd1186a090c11c8bd71e36324a303c6510f49048e17381228a6f0804823449398e632d40f58c2c84cf32dc11c8c2c843b13b410b412391b6048c51281230e1223fc0918e7b10f2147c512893310a224bc65c8c2f0bb2065410e892b1d7e099a248ca1f11fd099e6aa87011d9a243a10ec851032a24cc2ec88ff1972147c7248fb90e020ab429b4123945a15745138e7b136e36b413384f3042a15dc00685170c0e32e46178cc50d2a066447f8851121e12442498fe10d3e048c23c8697043a324432c86e117a20a7c7dc46078aee15343d64267945a15745138e7b14422c046178cc510a224bc4988195037e048e62d88ff1b5a26dc2bb85170a9a243c495897d04ce26e432280130c0e415c3808122837f008401984790d3e1a8c6a085f3037e20bc0274a2d91fe214413d8835121d28a614f820f109e387c4244a278af2289c384c8791992236c5148cc7197206d46178cc911fe090c7458bd101b219445b181e918ea1c2414782010b8d28a643c88db197206d461781ef16c628a432a8bd1048623fa514c215195e331427b8930944f15e4512c9e71265288642883b1125d287e428827b121d244613d8910943b235450dc84704f6235a50bc0e10455284e25f8e60934f12ac17b83db064e062a4cdc67d0655224e6d98d4a8d73117c4cd43f787ee1ae2419c4ff1b0a413a3c9c47915090c4e3c9831311250cf619e8833106e0cfc4d3483386760d1c4194a0f804e05543734a0d98822e140f78d0c94130ecc42a49cd9f5a2732502c4ef20bd0c4e1898b729407021c0fa415b82b6062a273c32d131a139c4f149ff82ba281a4fac157031527c60708ea48963172425848fb921623ec13f884a93df08ac81885c693531084222433d907626fc19e89a893db0854377c2ab0999122627084888aab1bbc2aa49e791fe0a0442849e588da1b642d184c88d8b397c0d642f389560bca1eec3dd0d89038607080dd0315277625582f8922f09ec48b49d191ca25a64b48846939b16fc59744ab894e12aa4e5c80712120d1c48349c9989626324e3c67d131927161e68356917b))))) (q (q (q (ReplayFast.packedGroup 6 0x25442eb8952926f057c1d7492b82be410a321c0d501f2190a487c1ef18591f2675787c891e32c4c59081eb1621235e0ca81210c0a1a3421e814b0bb62562465c3111a7518ce159809f0c651cce0308a34808f0e3402341cf9e161ccc0e740b7807202da461c18f067d23065098a449127013c5b88ef690fb31945869075188520de16c83b705b90fce0f083f3072d011e023811683b307643c74757842a1d5a40dc3890eb512c623c81c083ab075425848099dba123a16dc47f05b51ee65b480750c790f7e29387b880f301e41ef8e8e8e07060438148058aca0aea19cc8930671200622780768fff401c4ba895e8e07037c38147fd98ee30c40f58cca8fdf33545868c1918850f7e1ef82f889e3169c39d820509e11c0e3ad90310f090e7e26f839e86671c0c19947e987aa20223f3ce25041a289c76247c18b8627923d8caf30f821ec23eec4c114051f063e08af28fb707ac5aa47c589060b7205fc177017d1cd60cb8a5081f3054c07c46478696253a2adc5190ab518de3818ba3046630922cbc7cb0f8a2552254c5d10b2d11f6172886f003906ae0d5848e8507191c14141399e5e04e42b786d8867f174c19f41dd886e1cd2056c0ad03b9082625482088097001c025410b88fa042a09ac2b702690cfe19f86368e47299c41e45539002154c1a388010e46154a3ebc0091a891f2629b83968f8f254c489827f10b11e663ea82228d6706543594793810a1fe2104c209202508861108cb68acf0b84173803f1ba9158e68085630ace15a4687477581c208923b5c76b128e0e9c42e476b874a28222fec18f068a020c2fe47599a9621bc3ac476182a610d21eec389070e0f7239bc73706820d0c41d439b92da3d441cd474f8e9e100c20789c082ab05544664759865a0cac0598cc080eb01d47b74753901a24c41a3892e8e6f20dc1a289be8e6b1e642ea85db138513c627883968e6701041984673866202bc339472386761ff2387c4db09b223ba130c30d05fa09820aac15503151c164bc8345103d13c610f84f084c309845ba429983160a6450b46eb92ca072a2c4c5890dd51b7e4878935113e28f442846558dbe1952375cc47189d1b7e1b88369134119565e0836d06be346a116c1c90f0208b410f40e381c6301a2c4c37106c23122113c22720621b822a9c8010ffe0cfc46044df8b86172418f43e981c208a219cce310bda289a177c1150ab20f7476441c78392087c2c481c9038e1e0410f801100261c12168cba506ea0d8c5fb42cf8d021ee448542238ec21d62110c3631959006e0cb801a83ab0bbc2a9416f9e720fa20a6c0730dd5048e0f58bb881d303642e3401d803a03a40b78123029a075422382a905a21ba424841d5824603a410a801d03aa05bc0a68211088e0b443748491053a246c49a889f11b6203449b88ec83ab0854006873482df0ef417340e981d228d40ea814c81d3048c00e84450b623d04108870f146a12cc0a68215076e3c8c0748e1505520a7c0b083551c5227443d3816f15ce2ebc26f9007023202145d687ef20e905be42487f1109e215c04281d302dd03a610a801d029a048c10884fd088a16c41f58a35076e0b9419c87c91e823cd4387800d084203a47148df705623e3c01882230fb6046c01182f105b903a62d883eb06723d0479184b3053a08843c282bf07d628d41d080e9108e200c472889511ce23640c980831c6d03a61f587d5059e137c0748a2304e209cc08285410caa298c45688ab0a462d5232ac1290c1a183c33c86310702280c47881d3123d137e3918758867312cc3808f1505520a743ea82cf14ce03b4094860f0c2218c43658a030672232c492433984fe3f1c48c42cf90ba1fc441e885f216e213a091c123003a1c3c0a68a35077a08540068e1109fe361426f82c51fca124473d865f1ff2236c4068929067238ca091c14d003a08547088f79059e09dc0bf865511b62894154829d0556048a167c70f029a1dd450841d587861484508414d8e1e13cc4c082cf0f8618f425181470e661b7c39b821511b620343a2808515ae2cf47c9847903f21234257869f168e16c40ea814d12691cde167801d05ce0ef43e185b10f8618f425181470e66133c340846f035e25ea399ccb7061a2daa387c01d042a3bb422246cd8e66206a32ac2e7076e25aa167c01d042a11147768b68854b0c3467d836517dd06861858b7f06ca2c620abc3870da9048e476891b101a24d449b889e803b007409182a502ad048e091801d02ae294c10a800d0422068425984fd0e6a1d4c50e8533010a15ec202890d059e217a2bdc343032e10ec345868f0cc217e418c8a4b1c0a0ba404c862a8a67244c483827b10b10b3e13d891883430074091821102ae085427f8d85059e137c2708fe5002206848238a1d14b200440038a7c859f13fc6c287730921048e00e815702460a9632f816d0a9e1484088810d0aee15cc7d382930a2e138c3b983be824700740918e2902ae21f4091c01d054a055c09182d1042a13cc1088533059e1f0c31e897b130237dc25786df035e1f1c46245338caa3bb43a842d18ade1fa2152c157054a007410882d11a6612bc3d288e111ae211c46a87d711cd0b4610a8eed10e50a9627f8215001a137c270800e803b00740ab865f0a9e0a9200eca6902ae0854529821105520aac14e879314b6007485d85730126) (q (ReplayFast.packedGroup 6 0xaac0ba885e8287213c41e812d108e21240e98d791096086420e82b103e218d40fd88530aa2307460b8b9d164e13dc1208143183e30842d58c1a850b085442d88590bb60ab442f840102f5086642588471092213c0e9823f04620864156885f0afe0a242f582a68433212c11888471092213c0e9883d025a0a1c327861103cd0526066820f0196015c10a8149050a0aac1568d7913a21074150884910b6212c41e884f025a074c0f8863503f6214c2a88087162608f459341f18c5e192c1438219046208cc19981f109ee2ea2142c149041e0854424885d10b6211c42f8285109e06ee70f810f03750a1642f885d041e212410a885b108e175c0ba884b0a4a12f40658057053e20f420e853901e2133460441bb897a175c26d857f089215840dd4175897a0aa414e883d109e074c0bd8a0b07d6111442c4149841e013410a8175050212340a48285092e0aa414e889d12462364493818d079212f44908447076e03b437b891f13761b1a24bc1750502052447e829f02ea08544d685d70502052414287a713a222642918ffe850b0aac2ec414982ea0a040a4828505560ab444c448d8742111c2464285829205d4140820f042a125c2bf85d1050a27444d688e9097a136c70f81bb021e126a142c5d10afe083c10a82a91152225444b84bd050a136c0dd84270937158422444978f4e0aa44564285841e0854142844507d60aa4454817b112d0a1615488a6829305d41078215028204b414282ab0292257c6f1859711c22544479817b12a912361d0888f076a166c3e34149809a0854223844507420edc1f580ed025a06340a4860d0c0a048408489451292237c2eb84bd0b390a160968141050a05d4140848d088e0e841db82b101da240c82085430dae2412246c1750502378c4834175842a12340a0818d092e0a1424d890b093e1e9c0ba895312be0ec46f681e682eb111c82083b7129e05d44a3449f8b260ac224dc497091a0854155895711ca256c25e85d312cd125e10a849b092e26b224dc48d0282032c02b849913a2242c20e892509360a843d3449b81d6033410a8593097a13347b84499853a249224bc29d130512362468925053e22aa246c0cd041e032c02a8057042a1d744ab88f711ca22ac156895b0ba605ec1f58133055219320bdc4db097a05ea224c57f0bae3ba435386c109f215942cc430f84963e9a17ec8751f4e40b2129c215100e021446a414d8e9205320d5cdad136e26e20a3c5ab028e3d0479a849f1e460236236808d024902f63398f86811b12842c1406791c60cdc46e405393aa04642f8805280cb326c0d58653011a30ac0328c5700ce196c5ae8025193602f44f082fd193102f605c806518ae02346158c9b04a62bec05e9075061a08bc5ae8309126e327a129cc9b019a06ae1868b5c817b02346158bc700ca315c033cafb006636a464a4065994232540468c2b061e2bec12981fd18e207e403281eb092e06b430e862d00ce075c5ae80011275019612981fd18e20234615830f15f6325403281e916ba21345e3825b023208f4425406584a607f4638808d185632540fc8a4f149a06b430e861f0c5a177c3438c99017a235412d8a1516ba01940d540bd861e2bec12981fd18e207e40468c2b035a187431686871932187c2ef86230be632545278a4d047a2f1c50a8b5d00ca075c224849b0932123c24685d70ac20a0473180bd00a50c3e38e830f0d751c760468c2b04a607f463881f9192a1c7411789f316ba01940f481ad0c3a187c31685df03ae11244b4848e8e3b094c0fe8c71011a30ac64a81f9149e29344f98b5d00ca07a40d6861d0c3e18b42ef81ab83ae112424d8499091a06ac2eb8561061a398a35dc9f316b90c7601a898884a7094c35d8afb1dd60c7437489d119291aee0468c2b10de325c18e81ad0d76187c05c871c863b276c5ae808d185607a44f28c71052a0a5c51d4253811a096c4ed8b5d04a62bec7168dd7089a115c10a82ab09920c72129c22f011a30ac50180b904a5280e117808d185606bc30f871d8bbe1c72129cc1904a527960468c2b03de07a46518e5118e11c76650886f192e1c7410b49db992a023461589f315f621bc64b8035127736a4329c84d178d094e4378c9680cf07e40fe825280cb019c032893b19310236046865303662d7249dc6f518e1194e4ed831d861e328a129cabf18e102364ed8ca3011a0c545ae408d811a08544ed8ca3192a03346508afb193613dc42d81190ca50236154825313b6328c0168ca1042e35c4226808d00e232646b38c9b1a9613dc49d8399063a111c41b8c9684a7094c5e389e51ace3d1c6b8844d08a2365400e81cd06ca35546dc8c9c93cb094c5e3816306e6327a4edc65b1b9e2d724e1ceed105f16c4538465b861a326a312c385105d17a65b88f1e861f0c3c64d427d8196062a0e0c4790cb617742f486250d3e07040d7827d0041184e1cb81251cfa184a334c52110de19a24e0c0331311180622b844f1cfa18024dfc9db137d1d0e47d8742937f01dc0b249ab9036062a4d0c7210b65260616a8ec892f33abc104839692eb0e4c0c5496d853a04fa4b5c1e918f11efe6dc86548d372f446008bfd0af23c7233fcd6b1db63a9a33bca7f1469057e0af87be82e7150c2be834b1d9e19dc33c867f0d3605cc6fc4965842a255446b885e92bf257c2ed8fdc92bf) (ReplayFast.packedGroup 6 0x134c182853108a60d8422d851104ae28aa3aec36f08590c16182846508d30c54234430586ca116c182837309a50c1622984690eba0c14230475d89462acc00c88b68eaf1f0481381251e5d0d4e20a813702c9034e28580d306a51cc61c389dc88a71cc4229831508c91cfe06d8aae8e6b283c6e2445388a60c14398c73108d1114e23084530e6a0dc42d884d28e6b0dc42698f4106ea0d8c2988d8f08b51cc6229837106c60dd4269845b1da214c238ec3730a611c6610a8f071c2a024a38bce0f09990a662e1829904e91c3e27480ce8c57432c2f7455f8aca0b4216bc5c5118e18aa08dc11b05ad14f670785388a6b12f46fe423b91e207b40f78b9c846f08ec29a82fb046e019229ac2390a79090e7498243176e07a458b450f917606ba26dc0271b8a1d8402c443f8b5a14d2213c427061a0c546324427968a0c2c59f4349840a312a0eec92f126a24c449981dd101a1d4c0cb840121821a3c46d86ab0a1e28642dc8523087d07764998931126a24bc0ee842710f22144387889f125a40ac34488ff041e23b426d829d126a246c1a4855f1dd11c3e497829f123624d42bf8851032a3b0449946d784660192094c37302511b0611f82fa8d7725844d989628d4f009c32e4605a0fa0854416408d8aee02342b9450186da0dbc17d43018a02338c1808d08829338c4257814883c3013451a412986e20bea090c841010e219207cc1fd03c203e451d40bf831e04a4306860f0c0a17e405f812087f722a404088e2857b0fec15e4687907a03c442545ab8b5604e2339c03308f2202232dc5111de9185623687150c2a0492329c3851e71193e43789c88c9b00f46b780551ba9192e10a885a8c870e143214645879a3daa321c9c50032276231ac3750f2e0dcc6904613805200fc6a9860380aa01622f8c735125d17ae01a88928bb312fc38b459d886a4332091cbef02462e8a2c1c70f20dd05ae49a891b125205ac44f4561a07628c22a8c08902a214962ff8712844f0854112904b044e0374386428393ee15ca12ec25d0505146e3ab821510d9012e008804a81f3060407c45018616232a27cc05505cd052e200814a89d3010444640ad89d202b2224c215089113c62e489a689cf19f452f44df845e19121cdca070735055e0ab8784854b0c5415241a1862a0682025c01500950a6628d8298872706141c944a18302139a24fc58720c5126e0b88882829706541d8814a892f1f5444a8083100512365c9815f0b11112610784cd05423942215c4df0d2a0f1220ec05500bd05ee2e9817a87db08541f0c7910ae50f264b58c3287570aa44b64391842a015483e437f85ca0cee107886e865b15a408f8db485fb03340304025804a278217dcbf1061a2c8c184830b1806270c60442a7846201920e7c21f039d0a5e288881a85133894513876d0fcd0a166f78272843311340e54209841234c466642099a620d8c65d41fb90be246413f895a83e3170c2e4861282eb01cc4bc41498656082419640f982fe1cfa06bc0d701f104ee42781d31091015602a813b019a085456487c282870854471413b80aa03345b44133890a115c278909280af153c3fa8297051e2b0a02ac1490b42015c02a8f77019a032c026814303e204ec39888e111be3acc2ed810911c2085409982ab055222543e581748267065446a80ef02421934302868d087a37641f58133112907c60a181490b423ddc0268215128a254408483ab032a07c415582ad0542242445482871246100c0908e011b4107c64ac840111ae03b407788a90552242209dc1491eee083c065813b055a0aa414f81fb03e214ca0fdc6e90a9e140417e41f18bb6015c02a81491eee168409d82fb019a0aa46bc829f055a050c10780cb009a085432187750f5e3f8c0f882df03f63f9419882190f1604cc1f588d701de243447e817b11d108663d88e3309ee0cec480837f127e40fc48e41fb8a1a08620f8c5790a1a2d3209dc143029216847bb804d027607c44aa85d3097a250c08488a7031a0bec2cb80ed12ce04844908603053a1a9448385291b2d07c60a1805702923ddc2d0813b12860424453818d041e23cc065804d05560a846bc841d120e248417d828703a604b409081f10c0504ee0a181490b42015c02a8f77019a083c06581fb05560bec142840307d61c6444c827b07da226c45286e90b0e0f8409d428781da03bc44c4285832a176c2d0804d087a1a3430282850dd23f8c09088b301da09ec44c42859af20a8429585a50b5a285c56187af04330d0471941fb828605242d08f77009a07ec3e788ad129204243e580ed12c907ee3e584bd028606542ed81490b42083c026821503f60864451889702120eac0bd839111ae2274120829d113108660a181490b42013410a903d043203b414283a1075620d44888902850b06541c888d70a3e1ba47f14219828605242d08f77009a085414241fb897a050c0a485a1041e013410a81fb04310a1614e82fb123e03b408488d6843306544518a6302120eac14e88d70722090444c41fb828606540a485a11eee01340fd829d05f624b4215868d123e1814084899e83f7050c0a485a1009a08543b4890302120eac0bac0ed11ad050e0a48f77042a216c42c814305420a7c42f8d6d1079050e0a4820f10920334423821510b6015c7bb88590bb605d4065884f050a050a0bac21510b6))) (q (ReplayFast.packedGroup 6 0xc22234c0950e921e320f0c539200e0bea012c469195e078458088c9061a00945b14469995e078458080cd061a2d8a104c209054e1622232c153031508ee11d88f1175607a45dd4089811217fc4fa436797d633e41b38d0a88c30e5c14985c688b70cdc49f891d02f623ba229c3ff0816255221fc75319f505f6050817c854f08fc15343e984d60fa2031cf4700c602c221cc2930fb110d62f385c088672c6418a8bee86132f341868b1708660c244e18bd288670c2c5eb442d8b4e1dc418f826b040a1cea20dc5ad1e5e0f7e27e843e873708bc29c8681072b03f417d437b86f6055c523437b95de2974570435d88d6005a1adc39707a6368a142cd5505ba120c14242c1878228d2098c13105810d560848fd2865b056404580890a490bbe16380b509de0bba194c3c3088d0a561ac85211ad50a264a0806107763ce20aac75907a60f5451d407b9a960a2403d87c91b660a541ca403b857e2b1a01cc03900760552173c8d5097e2422143c2870d0d09f643a81ca84a311ac2d9421d872e16344ee4157847a1b02081c1730b8e006418280e081e328b410b40a99c1e243446a84c1088a111c1f58415120a23fc7bb80a912150396305825081530e842be8593076e240c1ef854300d212a204bc0a9012e144c125816709f203947eb800b0dcd039604b82e7015103760548097049613e41aa852f012e169428981a70a2e151410e40a98152037404b883481bb02a415685af0b5a025c289824b02ce196474d8efb045235ac33f8995051e002c77e80dd01ca0ca45a680f081cb03c43898b4c81bb16bc12580dc8153092c054835481bb35ac32c8d2c8153025c289824b02ce16bc2d680e50152055c136832d08e20d6408180dd146a0ab419486a710f60d64227827d01e322544ae80f10d7509f65a6828f1b96285a06ec27d146902a607280a90b5a0ca4289824b02ce16bc1ac81030542144c11580191c7e36ba054c5130496169405482a10b9208ac00980dd063e09da054c24b0a2602a41508a1681cb025c2898d5101ca3f5a04bc5af088a106c1e3851306f616bc222841b0736069c1ae85a5077e15640ab84ed0cfa045410a824b02da260435b821f01ca025c1ad441b86f601542d78445042a0d74289824b034e0a84115801308360b9410785af0b5a0f0430085591f8a055a20dc5a50a2e1a0c3b94097812e38721cdc52f078d0dee2d785ad06520fda1aec24b06ab0a8477d432d8a26092c29d43298542144c12582ad1e8e08aa18fc21f03950c160ff81de85e334fc2204173840240ea011c02302e50b060118632826b008c09a417d804605f2129c0231d19094601186168417008c367416f80461a620abc5a5072d05461ab8eef06a904de1058a3a822701140e640d18f2e18d40948bfa802f128c10a80d11e82044c00b813705c2054416389410f7d0546251821505ee0e7408941378226128c10a8137073a0bda09bc4fd02260b7c05e84a3042a005c06882f106620604006894108ea055c2aa4017826e08540898017094600940688151076e25046e289c500db05bc036822282df1e644014151826e108a036c7d500d904de27e8113002e0b7c05e8e1502c2128c4f183eb099e11bc79a8f41086a0e8425180d1096608541ce89411ede38c419881cb030a0aa414f822b04e204dc483880704a615ea09bc215118a08dc3c483430a65005e25180d1026e0584223841b079a005a09bc4470845044e172810f8e120072079c7211371036e17282e700d63c9438c905c81a713f42d885a7098a128c10a800d0e760c7c34a80d3088a036a069c4c5042a0034251873b0d2a169c18f85b10e82034a06dc3c50e65034e06982e080b3002400880590039034e2d885a7098a085400684a30e761a5418f877f0ab611fc2f685ad003a3c0416f865481a311b4194406d81062252035c215001a01ac036852b0986168c30a406d80d611b410a800d00da15dc6d68715136e15242a5854d0946024c7a580d106ba034c06d90cf09ce358417340db888e3d6c30287ad19ed034e03685770a9a152410a800d0e2a3d2c0358dad0946024c068835d088e3d9a068c13702dd01b6035856f0db225fa035c2150a5a13f439089b903120072011c2c1087201ac011836108b5008e011842d08a6196c38e406b80d6008c216806d08f61274087830508a6034c22d83850cb6194c1ac853101a20ccc08c805301e602e40a08f4681a70d942988251046206bc33880d280d701ac27d406d88a627f4182402386de008a035c06b007e277c182406b858210e2011c32d0a6201b418284530a2236ec089800d01b600ac160806b0046010c21c406d860a114c2888dbb022605440bf806d0865054618284530a2236ec01583a112ea05741cd411381b600ac7a889ff02a21fb4333811303150cb61af845a85830b041bd842d09ba13ec196849c8583137423284610582177434f8531093a22c432684c688cb0dec21644618eba0dee1bd830508a6116c234844f08da1194181846106223c0c269446988d2177434f837b08b6137423b848f0aba114c77f86570b5a119232bc4530a220c1418186568cdf00340a3465788c20c4403884d3079a1cc4790437b86c20d941bd865701a50dee2988251860a114c1bd84d304a234ba32bc66f0cae11a616084dc860b0c1423484530ada14c2234c46908ca) (q (ReplayFast.packedGroup 6 0x264013850705321d8406b8445053a0e44368892f10a206542c140999fb623fc248823680eb01dc0308215210a36dc0a780990bf63f6c380822900e9026603b829915a901de03b80991dd610bc6df82111551026615c814f030601dc1a4826100aa25043748d550f0a053c04c418380ee00f421682b70422133205bc70704d6118204cc0990abe066a03bc077016e147402a8941041a060c15c814f00d902de03b805512820e7416f829d05220a4c1a5821109fa0d743718707065609b405b818a86970a84266420d855a0aa414f85c7045613f4228902680ef015403b82ad0572053c6db82611282083219fc23504822e7a106c33f04b61ef42ae85a11fca1e141688b9306962eba03bc2b9029e36dc02a818304c20e741068fb7107212946e58077054208440c586b91036066c1688b93175e15941a5c15715d508360a78db704b601544a0820d067e1c042d08fe50f0a01b219fc37506110836006827104e605fc0c285c30b920a6c10682b10efe085a130c2610573015426d4261829e0bec02a89411b6e0b7c15c84f309fa0cfc1308b0f06960d74032837d1fd2005a1aec503045211842ab835c86fb201c1a1890686970aac00b4261829e36dc16f82fb057213cc19f84fd00aa261c02a839d029e36dc16f82fb09e60cfc4a08ff10306098219fcd0f196e311466b8477026909863c28f6f04c10ae602a814f05be085c71882b907320af65648444857304a45648d0a856f3cd4716406585f601941198236853300e4283414f88da053c2d68756829f08540c1866f0b5a11b426784a3062504d678789d4826316dc1538299167104be23a8083010e2062051c9330133239415c8953013223dc10889570146256c25e820f102a02141a284cd025e22ac42e8193067e24f405a84ef151a1d7c70a89470c8e33ea097c0a3013223dc10884cd041e20544ab834511ca02144ad84bd02823f7a051c2b912a6410415c8953013223dc1088957041e20541a28e0f0126239425f88ab010e253c051893d029e2a342038b7e81470d1426c80a1057a16d42fe409991ca0ae44a982b70262205422280551fe221741f589470ed6042409a895b1c1e4104455894f010e0634097834b091e39d404c80a30c1a033c49e867908260afc1be413591ca0ae44a98131102a11141f5821512ae05ec49285d30b26217409a8415115603b420b829d200d04d614f89a882630adc47282b912a6027c7f8894710ba11140848193010a0fac247895b026a22ac70a894f0afa0a7c0988924826b239442e814101da04d41cd812d0932242a247c2b912a611141f58e0f208222ac247894e880f0d2c4a342b991ca127421b84070e9e256c45584b112ae085440a84c30037006c57a817105721a2a261c4b112ae08541a188148963101c4ad849d1ada22aa203c2a1086e101c4af849d11560644492812d0806217408080ed1bc1101e10a8815093a22ac0c8843711ca02041a18407020210ec34785f90422395c47b449d91ca0a7c156892512b615fc2ea84c1080a3b9c36586910962205424e885d032a0a2a258c197068638aa254c40520b5127610a834112ad0a2e2ea828a8903064420484bd0a6a16e4539446383be173c0048011027e402220eccc10fca072a193c5090c3500d601a8ede864b05e43d2811904750c8e012836f061107a65cb81e9190d0ad63c782f8838b113422b81c510c50a6611a8b2884eb0aac07e40e98b861dec13a824901d10a266fb844482cf1bcc012407d854e099a02cc98d072100c610a89f7006213fc271904f00b2139427084e31112413a018c21500620ef42b6806100f900c62d78a2110ea036c5198f6902c200c483d82891ecd01f610a800d136241ec2d78875003a15bc06d812509ca1204816851302ce00c610a800d003a00c402287fb039a13940fe82030a2e01f414c4289842a0a2206dc2151dd903464e18f55142a034415a87191572036c03583c6856b2ae415a82e5056a28547aa8f25064a0c8c16389c30ebe155215aca151eaa270c06884cd0b4e17ec7958f251e0e270c15a841d064e118c0bf89ab07c9118e7928f0700e241042788a83077d10764c688ea856b3c9453a8f85064627d439d904505690b6616c83bb05b90fa63a98b0f10590f8e27284e31fe50e566a0869f097e1092142c83f0729097e1e38024844f00e409f40038c72350412f85e1000612c210fc23f0aca3c4a09fc60300bd039e0148dcd007a1072024cfe905560ab42d68e290092015406583910de2231447f4075846e23fa024c2ab1c520a841568fe9041e0124073807508c6115426540e7855a00541078cff0e7617ec51a82a10b5a16c47f48f591e4a03247eb80e7157a0a141f140e78e7a062c2c2813f1ee60e1c381407599fe1cec51a85b11c46033c80480751c06087c11380fd01ce00c433340e781fa039c3a1421f8a421f7a00ac007002a004c82286fa8093012410782ad0b4e087c18f8a3b1c5a411471140498092085c10182051e5636fc15685b10e7609bc0c5872701260c4a024c0490db228d43a685ad055638a41f44049899611b423783e9009217b4216828487d3085c2fd8203040a0aac2d8873b07d20b9415680931fd20e6436687c3165e0a9c47f40838106021444a448f825e039473a448381fa3eec184447b80aa0b1c17244758f262252235c83f01fa) (ReplayFast.packedGroup 6 0xab443a90bb078d03d60ae8aa1021e035c02182ad001a1bb410b8203016a03d40ff897d062e0e6414f8107211238cc380909305b1035e0ae80d503c60aa40b08465008e1ba406b83f683c71bb4232838d078101b610b81e3148601b219fc2e51019084e1098c34866f08f41188bc486570f2c38a4307804e233409f426581fa0992182ce330542077a008c011001204fa17ec88500e22da217accb5185a124c0f7806f16c10b4e12b810a85a3211407680ef11690b16038866c811f023c1844019879a22dc00c82f485871e5458642a7960a27e462e42958cd61abc85442858baa101418342678a022a22132c2cf050e0bea129c03f05b5093e10a87168497287c10a908283c3164c0f042398ede1acc3d1421b8a6e13fa0fbc0f91699079e140802483a31ffc14241938496369a0c7c471049e3e720bac521088a0efa0a5c0d11ec9041e470884711aa239c15388d881af0ab428640bb81ae1b8200fc0bb10b6052c48a810703a2242413d902912a2007c409819301de23440fb80a28297052c0fb814b031e22a405d81d1121214a442d80ef0b26007c4098193014626b429c85d11fce0bec4a281150ab2057423288e3062e05d4749414b92a2238c42d80bb03a224240a5868b0c16007c40982a7017e248c14f88a883a302ec00f881305520a7445483fb1246063c09689511f66167a05fc40f01023fea05dc959055a22a40c7895108063ecc42d80ed003e204c0c982a10556248c1fd8909025a099c0f3898b017e10642da895f0c1202ec48a854f04a5006e204801a831f07dc0518141003e204c1fd818f043625642e8840f0a460b4c491885b03ee0a740e8421b83ee050400f881307f6030c22383a112620edc42d894501da042471e82ab135907de7bb893083a3242407581410735007e471820f11ea192c16188a9031a0a544ac84cd1182030c04381d1053a007c49141d181860a544ac82c31152192c48482651f96183c30886310d961f740fb821b03a206a411c823f1926181c18442c3853e248c4718295041e23d40e982c302c6133477c88c10186321a161c29f1246238c10788f503a60a5423184cd1182320c1868b52854f14a481f42958c960a544a88195055624244718fb3055a22a420182a112463684133812d0c1216d43248e4f041e23d214ac2ab1212238c3258e0f088a22a4107904107d623d44a68fcb0c120a8432489bd1245070e003801103861a12136c44f08be128c4cd422587ee1fa484740d7844a035c3ba410b804e04fc3b08d4c80730aec0f787da806f00dc02a8029027e14b435a4037806e35e415586dc806f00dc17e86b4806f00e417d89a505be336c6888d2b006e314c0738c6d005201544a081b708a2334408583651a3e36e413683b7038314843e340379a5600dc23c847718da336c32682df05f60dbc69340379a22334401b82fb06de275409a8d270c3a0cdc35a82df0bba27cc66d82c318d900de668864d006e336c16f82291e1a34541178295054d00de3268c6d1a22334401b81c10d420b1430f85df066e1092162ccd1004e06bc1178f9f054d0ade2bc80a28073009c09f8039018634a214bcd9319150a4e490895502f623ca068c0d1042a17da136c3bb0af1034602a8a35042a13341368fe500aa01241d180d11b2509b610a84cd0b6211141e0847b0091099e0ca843d1b0622ba121c4110da508de26683f680fb099c03e897080f701ec170413d85a22e4c5758bae80cb08dc032823f067d01ee03a82e480db006400480550df5011603d8e308063111c018821103220aa410689f70c7608540228a6d00c225042288ff11b7201b2022c2110062064412389f7003a1eac55e8d5508fa0f0a018c4470062085403a839d031220cc8474031808a11140b082151dda0aa470780311eee14f405182cf05f602a407788470fe209b442f4031808a11141548e0f146a04f46d3850d006104f602282a9015211140b082151dda0a7c462837b11b604f40818293048625ea149c157145e2c441208b38827b08545178130808b1114108804520820a842d4813d00390556143823a827b245c18f4045946a0844210813d056200740aa8215001a11f420e804507ae0f442b8898107860b1428b413d8422163c09e8a3b003905ae0b588ec832335e4372801c8187030c156888708a5050e14080a2818710341ff8887114d027e470809f06860d040a18802813f2254470819107d60adc401849705260a5c0618171013e40d446985db0422238a14bc1910bf21a3c14b42b98baa126c75d42b7912a0adc47388e1042a238c6b68894856f23841f5821511c61b6c345860b108e0aac46a88af0542236214bc43b0762211a149c0ed108d09b6294808509822dac7e381570d621b22135c29d037706ec48d42618ad2028a0f5c2a702620aec11a836a83d31bf40f481eb03de2d3a105c6a5041508a66d88763004908360d982a9042a359c1088d710432081e0a7801c800708d40014049842a01220e2c3a706a9060e0fe820680f312ac03c414f819a3652099c45d038901ce039830481af08541f140cb8a2a0e4a011c3f5004502661ee875e80ef061414b4075829e01dc0308215041e01d437483c30a42193c0998e2c80eb01dc030820f01960854842814f00ea0fb485d8fe50a92292438d898d009213ac0308215210a36dc0a783a10966)))) (q (q (ReplayFast.packedGroup 6 0x8f45f6403f8062238200cc06b003202cc02f807b00d600fc10a84f3035a187c2ef83031e763d2c1b78365011a334c66f865319b9023600b808c816700fc0598017042a0c4418089eb17d502ce01f8303002e0854243808d17bd017e02f8035002e0854049815d02c6048c1b9833480f7036c03d812910d50236038883280bf005c02f806f043501ae01a806b0026005c2df406b806a01ac5d1807b842a1f82035c0db006a0dcc61f403f806a005c01f8c42806b083401a403f802e3de4035803f0aee0984681403f835201ac03d8019011a007401f82df00b902360d4806b0e1201ee00b8cd508ee310c00c821509e604d43f08bee80d7005c65a40198422004c00c801709e601ac00b84f3035a0c5430f8d0d0c7e3352035c2bf035a0c5430f8d0d133a0b4202fc0350422005c2798013003216fc18a8693035a187c2ef805e803300d410880170031017e79d842505a100d600983150422004c00b8cb503222884154803514fe1d940514035842a11f43664021921e32d2009c05f0006005c0358b851c6603e459f8479170e13cc5978199084a35f41fb84b90d3e36cc3228697051e2dfc2858b58800700845c4800100d62cbc009800315b22d8401a8f3716da188c43785f308962cfa001c0211712000c1b68b8080072d840358b2f170a1cbc00140218042017e00988468043000403585f7003338cc257908e800300045c0801906de2c6200cc01916da004c0108ad9170a275c0464021800200645b681f90c9a2e0459f862906ee0de45bf8e6706da2e2200cc001146a00045c0803f06de2c64013813e800300042ae801900422b640358b2f16c201ec5c4823f00bd01ee5b0855d00422b640358b2f00be08bc1188b5900f608f458c407b81ba15bc32c80d910ea070c23084ef05b1017e0358b2f002628040d78b3f0c4209742f6402185be00fc550805f1632002c5b080210ca60d945bf402180d62cbc0018b84803300042ae8b6d03f22e1400c81fd08ee01ac59780131b6a1b1456c80751c6500665c28b3f075a189c010400183f20064000801310a1000600f80a30002106c397400180d62cbc16f8ad900262e1c03d81ad1382262430e8b3f000212d431689cf03ae2d2a03dc4bf170d00660598e3100f60b9402a8b8700d6087c6be83f700321cd40d040b3811a01d446d806b0e5238ca046cb8516da01ac597801315b20cac18e8db50a1e08bc25f8b870a4e274c5c4406b811a2e24035837506e202cc58c408d970a004c0dc8efd0cee29fc58c800b15b20d945bf8f390ca60ddc5b6862b1e3d01ae5bf842906ca0232009c01307662e040618b8300d6004403a872f170e423c05781a1116e00643218ab31282129c4c640af804e089a035c01316c2030c5c18ad902322c642b6872e802702f40578a7f16c201ac5c080bd015e2e145978013027e002c0138b19047a0d947898b7f0ca62db2009cb2f170a004c01e803f06c608bc11e8e7f163102f65c28b89015e01ac5c08b6100062cbc0738b3f0e5a2d641ba8b1901b2093473f4003971208fc79b8f130c3a2db416f842902560e1459f800306b22d62057c06b17022b640578b6102322c645c280bd0ada288c5c4821f16b201f4282819f08522cfc3218624817b2e0c1b88b89017a0d845bf40bd8cb6399c5b6837701ed02be0578ad916c2046458c8b8906e210a4059c73f170502be56c8b61023202360dc8b1880d72d841b68b89023a2c640dc811f15b2047458c8b2f004e19345c28b3f15d60d7c1178ef316fd016e2668017802e01ac03d401786ba00c403580170c0a016c79a84e30662060471887fb0625016e00b806b0c0a138c10a83e9017a003413684c50b0e10ac1cb4017802e043c0358b0f09c602f402d806b1c620854006826d09c613142c3877d039d016e087806b09c6005c19880b31c62107200bc0171b6e007200bc06b021e2c3c069810f011a01ac27183310166085400b801d00f6016a046c4e3042a094400e4017802e0234236801d00ea158a046c06b021e0854006826d099d005e00b80a3021e01ac2718331015e2c3c46380bd079a0854006826d0e2a0494462813c802f043c0358b0f09c602f41988181042a00341368165011a0f640518715024a087c00b86cc811b043c0358445161e138c05e83310302085400683e50b86162c2448473011a1d3c1b3410f821e0d74087806b05c1043e03a810e843f2d845b68b85165e087c5c4432b96da2b645c285e91e75043e51a83a100d60b9410a833f11b6030c0428031042217c2035c06b00ea043a189c075003909468678e6480d7094410a806b002e1cca035c2150e6601ac2bc8a351b6e094410a8f410422159c0c4832b0b360c4c380863c865728d410a89410f990c4e2b389411fb501ae1288215001a0f7c03587150946111c19582a908460c4a128c5a708fe16b42d8825109fa146432a4363958a3c321aec2150e650d561ba836317cd0b8e32f82e286970e1c3c243438a02268a18bc52106b2197a179c8c105560b9a168ccd510de3192153c2a718690b3e07e82d10611078e4c783c50049076e0ed87c8829b05343e4411b85e612ac17b87490d5903d62e084350b99035e3d881790dfe306440285ea808703d437680d70086032405582a90236034415681e30a720b3c35a41e393320b6443a8572823702ac0c0811b2092) (q (ReplayFast.packedGroup 6 0x1f410a82ad146a00c40c8873312820e740ef80bb00ca036a05dc0171b0a171c05d84e1069214847ad40db8af21a8c34d8b4d107d034e38080a78f4a11aa043c2ab055a03f203ec0171c22005c10a907b055a359c18f82068037000c406889f125e006c46d4057963e2d9408c8adc80a7103c7fd404f8006004410a8296808f013c0238049855606ca023c049009e06cc1548047005a0bf404a4047809e00446b881b30552091c51a802d041e000c029878d012a41147ac807104320b8c23480470e5641543024053809e00b40d982a91c0e35c4228844d048e27f410790451ebe3d6410c80530a4240b42e190111351014e23490bb1fe22842027c049009e2da2024c05b08de0122027c053002240240678d93014e015c0278f1513ee021c17288da809f004480480531b26033c05380570c7627dc00880cf014e364c51a800300fa034417280cd009e0b3408d8b7a809f004451a82e50fa20e1402740cd87161f12043c9990ae501f60088d93041e124415482ab053a05aa02bc01102da09dc13885210aae0b7417282471449014e0088e232012083c3fd87810e3e1b92027c003061a088a010c02b01aa154407d4003800600441bf80030676036c46d84bf000601f400880dd004202e4027822f13da1fba027ca2501fa3c5c24882ad041e09f4374400380ae000c631808700fa004451a80530042036c10a80b9006641d44fc804f045e09ec25f85ef01fa350415680431ce2133466a400380fa004451a80b9019a028c2f5867318be010c03e8011146a037410a904301fa000c117831501a601640a583e0819b021c03e8011146a014c010821501720a042b290750d7e319c83880c30086410c63085ab084d021e06e80530042004405c8af11882021c0668c0c810f021c4378011146a01f40219043203d021e06e8c4100222bc451a80b905ca30e42f58f5d0be901f606e80530042085407380d100fa2304155808705cd039e46d80530042036c0088215097e01f426685b10186210a06ec63b0022014c0108215041e037415582a11a8606cc73d8e290016364c03e89ef0f420bca06ec63b00a6008410a84cd118201f2066c0e704fe19ca024c011009235c46c940cb88660dd435a405380a6085406e82ad0196000c09080d1042a000c18a80cd07ed032e1568053019200b42ca89fd0f1a00d413380cb071215cc1e090410b950376029851b042a133406682371a1216544fe8128819b29845f7837506ca344412a8cfa80a70044010884701ba014c42f820f0556212c04383af0fae0c146c98048810f0334385405381ba20f442380db097a120442c80870042004405c84451256270c5f78b0d00a6310a043c847042a021c00140dd908e036c1568a2910bd033604b833280fb0044161402181b600840688cb5097e0334616801115fe02e44fc807c819b00840688cb5002228d4172888510e6423432189fd0441008646d80cd01ba00844e180c31961037606680111b9e364c3dc80ce819b004457f80b9196a236c06e80cd18b2176465940dd9966236c2498cb501f231640088aff01721762066c20f002208540de807d01b621bc37282e50556290465a8dcf21261c3a03ecc590022083c3e988da80db004480f8e23201228d4222806d03461fec3e9886f1476113422b84590ef616a42c883c3079e0e7a036c011146a402429082770aae1f447934055904e13dc55540298fc60492008c01100aa013410a908300ad004602c80cd005200445b44029888a015406680590c2616742508224802300a402c8055042a111414c806d002203344a5855d009a01f402b8997211e109c4e68c8b118e11e47868253047a052411d407d80220334222803d069226e4463908e80db015446d4059842a0af2014c0cd00522da402a8215144a0164107829d003e028c46d8935037623b2014c02900ea111a014c02900aa0372014c02900aa01661558a24805301f40088055210a41dc07b80290722083c3278521019a085450888db03ba01b2014c39100aa35e401486130b3a134402c905515060f6c1d540f780aa08540f1893100aa289410780a311b623b4135893481bb097c02a887880fb013402b406d96ce0f242248a3680af015c03e8aff00da034458680db097e085450d82f280db015c03e806d15fd01f610a8055019a000c46d806d004236dc536859d1002022a036c8db01b601f42484021842a000c01084492111015e02b806d00aa036c46d807d841e0a7415588ed1236387c49a406d80ae08bc036821511b603441798b0c80db036c10a84bf0dde2c3202bc0f7042a042c0688b0d05e6034451a83a115fe083c06d805701ba211c4e88f770776238446f81951f9e03bc0848bb280af08540d2807b00ae35640368e7d00f903765868af701ba07b40d9801282172bfc10780db11fe236c4768a2500ae2bdc0e9891b05420a7c49a8fb9113e2b942408289125d03de10a8055019a35e408588ff210a236c4628333030e38cc4e989b514ed039e7368eb081bb1edc58640db842a007a069c0b910f9022e8458cb48113022c04440bd80ca02ce09289fa811b00943d2816880f70a3c081406b8062017e00b80191b0a181201fc0171b0900d61aa8a80803300fc01a8019002e283402f803f807e005c00c83111a1900fe00c8d07006a310401f84371966027c154816111aa) (ReplayFast.packedGroup 6 0xab408f414b855a16bc09c809307ed04a61a380810bb604a20a4c2ad0795051e2e4834a823b0d0425440e98b8a03a2000c0010239008e2e88022827f00c4053413d84760dd401c413b868e0bc4702409981323b2209cc05b0b621114000412f840a02da08fc093023e004a00bc11b0025000602d812f002e029c09a80d7000104d6156811a825f0ab4049412b802e04e2094c6c302e237c200dc01b1269049616f8e30819303f406481e08247423c79083f68007000c1624121800608e208fc003025d0476001843e80c7000c03140f1800603c2006c00d0439046e0018496822f000c3994111801a0752087c0030e6d043600187048217000c366410580061aca07dc0030a5903e6001898681ef000c19e40e7801a264a070c00313950376001855281b7000c4a040d7800622f2069c0030edd034600683e6819f000c33640cd80061e7a064c0030e21031e0018ea28177000c40740b980063d2a055c0031dd9024600180908127000c04940a78006085a052c0031039025e0018824812b000c40f408d80062082044c0030fe501fe001880280fb000c403407180061fda036c0031055019e001880a80b3000c414405580062032029c0031021012e00187f0808f000c418404180061fe2010c003102d0056001883a8023000c411400d801a000e0018215002a004401090091c461c3424a4021802a000c125801105ca085424a82c7004201040048071219e11a43ac85c904e6194402340418022000c10a8015092a092c17282c7004202540158041008f0054001824b0042085400f8011146a0054001834111c2229c25f83c110b2034400880b90aba03b45d88ae90ce63012020c021002a000c125801105ca085424a82c9208a083c0e540218042000c10a801501561252010c215003e004451a80150006033c125849501a20b94165804300821fb401080e1008e0d0447084bf01862384030890705460abc19c829280830d043aa4015808e0052010c0c9011100560108011042a012c00a8d93019e407c8048e2300820294274886f0f0211146608f6d063e113422b84590f3a064c07485a90ef61ce4264843906a60ac4699822f0006004410a80b901ae019a00ac0210096014c02a801100b2083c15582a9002a1eec0e540558096014c02a8059888a058c512848280ab00440108445041e0a7415582a91256096c116801504d21bac18f83d70e25014e010801106fd012e22280210346004402584e9019e083c0e481cb065a0052025c94b0042085422c81a31eee389422689c71916000a010c04b00220084804844504e2407c6c9805301a23ddc02a8003042a028c0c98a2300b20a74231806701761ec202cc0a30022274403d8039064a149c425402180a63ddc02a804b019201b4010805900fa11540d3846712ee1114839853a80fb0044025852100a63ddc02a80c900da008402c876b05ca28d42228f77011a001c03e802100fe0fac10a801f1eee028c2eb82bf0a3e034429085410b86172406683a3041e049c4d48193095e23041ea829b04e2041404b8847112a239c4b388d8812f025c456889702f6227204bc09710be23e48408926812f365c20b86c701da19e41c08854811b01f42228e07011a172419781930a8d0236222807f832609ca03ec32d0889008606489ff004101b6290875b06b2117c228846710c5016600880b9091a2b9c5d7815720e9014e008804b00a64024088818502fe14840018215017228d400f83c302ea157432f854f105e24ac0d382791916031c16b88db10a2227c3c180ed097e2f7457485eb1809015602585210006004410a806d00a6402408680591e7228d400f81750e8e24ac0a3805480b300440299009030a148404683c302ea0c5c02c406d809601b406880c913e2148410a801f00fa221443984bf12562714413407d809601b406880c913e2148410a807d110a21cc460892b138a049c0cd406d9eee01b402540538a42013e0b683288097014c008804b203e033c6c9804f042a007c222807f012e03442d8824f0dbd025e0088a35014a402400180b90f4a1ecc51b81a51b96077c1f984f7089e117c14e81f1186a317426f907480ff000c10a806680a70044025901f1b26013c00182150e02007c78a844505560a741f5845a8097013c03f804b042a007c0518f150e02111410782a905560a741f5872303f6148c25e8d970d961b24308863100a604ec0fa408d8886057c0b340599256066a025c04b01a2000c0088215146a0b9400f8445110a190c4958054809701640278011146a0f0c50880c9088a24ac3a38309042a007c001801110a2015406f804b01da1fb444f404f9eee013c222894b1eee000c10a8c8b0156031c16b808d082a05643c18412811b004400a8f59022e0b6c250871280fb004405c82a680c31d2c19b8212803b0044030400f803a27dc108801d006201f400b821505560a8404b85a5001e2b0c33480d3073a077c06d808d014e274206dc0310781034e108801d012e003c15582a10cd2169456180310581003e00b8f79055a084400e85a505420aac03e8215001a005c21883970ac2138400780d28177159401cc2bb00720baa053c7a5169a021e13087b0803b0aac0438031003a0f0400b8876803b08440c882ad002e0a8403e8215217619a438081c7003a0e7410d80a6810f084404380170542))) (q (ReplayFast.packedGroup 6 0x340888dde8137029c0048007040617b40e6845708b2039c17b403f801600241d589dd0316121401f40578016002405386f5036a04bc158844f056900be0008037146a00bc00183c1078e026c15585970846046c02b409b8e4a0bbc3d44091810a00dc51a80a70c760aa40da87251a861ea422786e9002e002417782f906a60f02042c0850113024c1548082810b1bd4042813900721e943d88565014e081410180d5011208bc15482ab01461ba409c87b10bda1bfc23b811b022a3c3459b40898f4a004405b81ea810b04e437a813c8007000c15481b280c3020c0d98163055a0044426805d025614e400c80b9061e018404280f10802043c31b4085810a08cc11e8c26810b2f0c1188ba6810706cc0b18011109a01740328d5d0aa901f644f801f125224d4461805480bb0a7c049403b8a720742000c001003d00161a285d30822090c35786cb1c25000602583450106001400080cb10bd00ae15480108003000400282ad112100160028847097e000401588590b26016c2ae8415055200ea026c0111b563d34030403b8b260222015c847009600ec026802b10a5013601d80050bae211c25f804b10fe42a435486a51f8d00ee42b8847014e012c04283450d7a1b2c3318e6b02b9001600280a28057174c25f8294800b000400c88588003012c0008085032e02a4438869d0b720472000c0a7015e012c75080a5015e000402584bf1afe0ab44404001815e12fc0258345000a00041638ac705d2012c01583ff04b100ae02583450d1619841ff8318800313bc21b8139002638c4867809100562fbc1b78d03070a0d940004005815e001401d80a9111500ee750804a800b02bc25f804b068a00ec002867b0cea17e434480c10882013484f403b89de04e40cb80131c6203ec02e90cf01220afc7128b0d005604ec6868c6517de0dbc0df4005809602bc1ff84bf1afe176c1a282591be2366c3458177013602742de84d709aa18bc330807d06320014174803b070502be0258197068a1be405488710fd612ec14585810d1a1a2c43086790cc20c641748865015e0c6c56382bf058e21a4142869d02ee026c04e85bd09ae13540028382815f012c1a28197015221c4145868f0d5612ec2ed90a910cd02a615680a580960d140414097a14a029a044c40b01b5004604480a90021022600880418196006429c82648023004446a400580820bb400285e506a2186203ec199033a07ca020c34f069a178a008c07d120e007c00884031c19004600f801111320ab44864011920e3a840088089120e12f4020829f014a15fc3b34089920e06540cb8088812b01d400e408d815e013a011c0af0039004607080110032242a008c345012a023407080cb012e016c25d80110aba401c1d290368023032c04b855d074202248038023002238540644095868a038406c83b70129036622380e080333ddc05380d9003a252c065804500b6045c00c40d992961bb4053804501b101467b1803300a100de01b801c8197111c06582ab1c1e03f40928139024e127c049804782461ad41db801f008e0432065c2ab1c1e03f409c80cb054a047a065c139019604d42d783f6826b383c7ac904113d1032e1558e0f01fa04e404980ca824b0aac70780fd0272052c24f83b90126048e84781250246172c22f83ee824b0a9411140db8a72401c69440bb80ea04e405d82290616099a057c075004a0c8c1b6836901b602bc66640db80ea0b4c191403794fe02ec03a8139006e3ed418383230aca0d0a05dc2b700eb01d406b801f0176049409f40758312004c09a818902be02bc16f80db0312004c03a83bd076e046c1a982a906ae369c01a407580ea108c154829f1f6a041c0b28e33157202ac1804165935e423c0378d6080c741145028062813324d425e801e8033006404c40d98032036200fc019003d057e00c8236806f006401b410f8032043a000c019000104de00c81dc822f0064645411580322302086c019021903de00c80f681c3006407040dd8032037206bc01901ad03c600c896e802b006400a40e98032233a062c0191309029e00c80a6807f09bc7de40318d6a10cc1208b68803300fc00c803101f101ae04e80c480bf30b40f782f51a72004a027c04f02722c12027c30b15fd005e027805f210601ac1568093002d01ae027805f00d60074841813901331b745f78cb5161a0464428405f80be013e02782a9053a026401880e901e20362074c13f0132148402282d4809f026429080e9030a013a074c099003a27c42908a35078600c405380990a9e197c23084ef0ae6036414f8fa6813300c408a809901d20a4451c8205014d03a6018809904d2057a04cc0e900d6026408a82ad00b6045c1e182ad00621ba473d88c100c202a2074c031014e02640744115827e0aa404c803101d3011406cc0931916005a04cc559022a04fc08b8203040a02640c582d500f2352a035c06b0ab204546aa852101b203a41248137025e0a44334406b80d6059c0b282570dd10596144816482cf0f0c08b416582ca153c5324165a10604e44c783c51a0616ec6c590c520a1057e0c58203014d01a60a58578808f0d142938046804717442a181c5004601a474b867509ea15aa0aec4bb07f20c6209dc3470752150c73c81770275047e04980128107024c0418012801f0aac00780e1023d05660a589a0823f) (q (ReplayFast.packedGroup 6 0x3e009801b0146000400683b500220004012800f002e3ee40048894803704e40ac40138196004c2ae809f006a00240344013850e03f4000800d061100160038009146a004c00c801f000a2552009c013068e007a009c0810282053c00940198296001c0408141003202ec1558011006e2134013865d0261006600380091469005e00880eb0502003a00ac2a903ce0042007c025061203f414f80fd055a003c00480a70016041a007c00f0aba00d446d400f878e032c29c805b109a03f400187ff0d69002e00a80b5088a38c42778d4b002e062c065800b077a016c00780190076108414e83d31b660ce41cb826f144d00660218e150552004429e80470061005e065817f07aa056c2104015888a032c1db805b001e01d4172908f044a22fc23f8786801f0ef40658089007e14e2005c01b0013005c00c84370782002c02e8019086e005c001813905420a7407e800f00120a3c0c781548013002c150829d0006005c00c843700ba003c2b7813900120b8c0a6878f083e0ff473d81e8801f03f4008800f0ae63f942a484230aaa1d443ad88fb005207fc0ec400f81fa0d6421185548017006421b8017000604e4005801d002a003c0ac8093055603f409c802d06b201943bb815100520f34699402d8556066c0ab8b930eee1ba47788028803b052c0054015803210dc016400b8032000c1d08105014e00cc0058fd508021a2c352801f097a0a3465e80591c8a22e2005c43701ee005400588ac802b03a400a80c5080602044c5400b8bb6100c6ec8e0d00161a2c03680ed1321006600f8019003a029c00b80531286034c002808112aa216408482a10066248407c8939056604b40be402d802e0f02002c4bd000a014a00ec00300ee000400e801f097a010401686f71c6a02fa016c5d112ce0a74033401d800206340658017000601044a480ed0212032c0108081014e0a740198927127e0acc09681450142039200cc01d0032005c00180a31146000c06588ad014e150c2e88523003e010425e829d113a00cc159857f1142166426c820a803b000c453401780060edc00b88a70742000c1dd83b7002e20f404b812101ba029c00f88a11f9e1a2433281f906ee00240518071064218a472d85211135005e1db80170016216200bc3bb002e007405180ed0806007c09480cd07e100760048520802f0edc0768017000604e418482cf109a18ec14e87a51b6634ca00bc3b7077600240e0400b880600b2001c003000f006c053400385520a7c001877702e6040c00882ad000e12b405e80030012029c00380ad0f92113c22b82a9053e1ddc0398173020636cc008816102a61194068838f05fe05241044007853e0aa4001877703ca03fc0818011001201944df8da7077615bc32f814c80070aa4008829f0006005c053801b006601d401c863b036a350c2268451000e002c1158029003a0b9441b80f88073005c1548011000604e43d28039048208ec0b0803c805304e402b82fb046a2c545da81ed1789005e053829f0552000c09c81f9003600cc03a8e7b0f62005c02680f91c65005e09c800901ea05e4192805080070ab409c884d00ba029c00182a9002e058c041830900520804037853f01660792019c009214d00be25e8768805b007c706804a803b04e43da4003805a000c067801b006e0b9400e872b0b09000e0178017000600b4017801b008a012400d83b70065012600d8d4b03f2023407c8139001232d462c80791965011601b82e48067002405c80c701f62814058401d8012018a00dc0090036289c00e82ab0552018200ec045003600744f38034803b04e465a808b0926026402480128037011401a855d027201f4497801b00f628946478cb3196a04dc1568779003a017c51a401d808a00d4659801f027232d427a84b70916295c0048c5900aa065c3a285d703f20e8400e84410d121a3c2fc804f00d600cc131832702dd006e15582a9003501f602280350aba07e409c80090196026400e8d0d161a319465a805102321d94006825717dd011600481170496289c6a58e31088e36cc022838b03b501ae7b1806b147d01e61ca8f6280af090436b403580ee00d41568935003e0154750892e806b028c00480a700f2052c155801d146a015c3bc82830c76350c513800b0c0a051c01a405780f20aac0a58011014e002413a805700f6289c30288c480f3092c00d40778032028a030c10b00f9013612b80cb003214e2017c0371469002609c802f0012423a017c04d00c2213402e81830272024c0558017005d01864f98a3480af096c0328010809b06cc01fc2a9012500be184802986e61ff200bc2a900c1002600b80a7040a002409c8575005202e4049805d05520ab41878115009900a600489f70052005c09c86f5012a00bc7a7803d818607a2017c9f702720c940004029802e002409c86f50cee28d455c81f7010e1e9200bc017146a00f40d54017802e0064004814b014e080c10281390dea15bc0148079031601dc01781e90032052c229402f812621341548061011d005e4fb8009810a000c0538203040a02440048d43036e1134227863b05560a7400b855513c6062c089826f06b5005e06f80e30daa062c1378112801b050c0084009800e029c10280f3010a00dc0538205000602440048007040604e437a802f0196015c12381b1007e026c09980171aaa) (ReplayFast.packedGroup 3 0x50016001c000800d11c2229c00480030146040400a4003800e002c00688e10012007c0078973000a229c00185d300020aa400888350a5203bc4898533053e24843cd82450c821662006c0030802000c0028001001a01c403f802b005e007a006c003000a002c007800d112a0a7c1548106801b385c00f4003801e001445680010552239c0088003146a008c006827b106a2462002c00f0026002c010800511cd004e00580d70026001415c88e08027007c029848100fd002e00380a70016111a007c2ab055a032c0078053114e0064470400f855a003a003c00711b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23421 : (runProg 6 (evenMask 217) (s23421,get4 s23421 0) p23421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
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
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h36 h38 h42 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u50 := (R u42 (R u38 (R u34 Z1729 34) 38) 42)
  have u2 := (R u42 (R u38 (R u34 Z1730 34) 38) 42)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s23421 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1159 88),Z6140,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2360 42),Z7166,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3432⟩,⟨⟨Z261,(R Z5035 u76 76),Z261,Z261⟩,⟨Z1410,Z6611,Z1410,Z1410⟩,⟨(R u113 Z2633 113),(R Z7470 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3738⟩,⟨⟨(R Z510 u106 106),(R (R Z5227 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z6824 u92 92),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2912,(R (R Z7824 u104 104) u116 116),Z2912,Z2912⟩,(R Z4068 u76 76)⟩,⟨⟨(R u79 Z748 79),Z5647,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2214,(R Z7017 u104 104),Z2214,Z2214⟩,(R u63 Z3140 63),Z4340⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1264,(R Z6208 u104 104),Z1264,Z1264⟩,⟨(R (R Z2399 u102 102) u106 106),Z7201,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3493⟩,⟨⟨(R u15 Z309 15),(R (R Z5065 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z6648 u104 104),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2731 113),(R Z7631 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3794⟩,⟨⟨Z587,(R (R Z5254 u20 20) u84 84),Z587,Z587⟩,⟨Z2002,Z6899,Z2002,Z2002⟩,⟨(R u42 Z2971 42),Z7845,(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z4140⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5786 u36 36),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2242,(R Z7041 u92 92),Z2242,Z2242⟩,(R Z3203 u30 30),Z4456⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4911 u36 36) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,Z6336,Z1304,Z1304⟩,⟨Z2479,(R (R Z7275 u104 104) u116 116),Z2479,Z2479⟩,Z3570⟩,⟨⟨(R Z376 u24 24),Z5168,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6688,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u38 Z2773 38),(R Z7677 u92 92),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3873⟩,⟨⟨Z671,(R (R Z5298 u20 20) u84 84),Z671,Z671⟩,⟨(R u38 Z2044 38),Z6927,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z3018,(R (R Z4206 u20 20) u84 84)⟩,⟨⟨(R Z941 u20 20),Z5871,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2291 u76 76) u106 106),Z7101,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u63 Z3247 63),(R Z4580 u36 36)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4937 u76 76) u86 86),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1350,(R Z6488 u92 92),Z1350,Z1350⟩,⟨(R u113 Z2535 113),(R Z7379 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3672⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z6731,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2837 127),(R Z7799 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R Z3984 u20 20) u84 84)⟩,⟨⟨(R u94 Z716 94),(R (R Z5376 u36 36) u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u42 (R u34 Z2141 34) 42),(R (R Z6975 u92 92) u104 104),(R u42 (R u34 Z2141 34) 42),(R u42 (R u34 Z2141 34) 42)⟩,Z3080,(R (R Z4250 u20 20) u84 84)⟩,⟨⟨(R Z1071 u86 86),Z6079,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2342,Z7146,Z2342,Z2342⟩,Z3324,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4771 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1171,Z6152,Z1171,Z1171⟩,⟨Z2364,Z7172,Z2364,Z2364⟩,Z3451⟩,⟨⟨Z275,(R Z5045 u76 76),Z275,Z275⟩,⟨(R Z1469 u30 30),Z6623,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2645 u116 116),Z7485,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3758⟩,⟨⟨(R u15 Z519 15),(R (R Z5232 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u38 (R u34 Z1935 34) 38),(R Z6864 u104 104),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u49 Z2930 49),(R Z7828 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u79 Z755 79),(R Z5764 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2219,(R Z7021 u104 104),Z2219,Z2219⟩,(R u127 Z3154 127),Z4360⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4841,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1285,Z6219,Z1285,Z1285⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7225,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3505⟩,⟨⟨(R u79 Z334 79),(R (R Z5070 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z6659,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u113 Z2739 113),(R Z7662 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3827⟩,⟨⟨Z591,(R (R (R Z5269 u20 20) u36 36) u84 84),Z591,Z591⟩,⟨Z2022,Z6904,Z2022,Z2022⟩,⟨(R u42 Z2984 42),Z7851,(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z4172⟩,⟨⟨Z864,Z5836,Z864,Z864⟩,⟨Z2248,(R Z7050 u116 116),Z2248,Z2248⟩,(R u94 Z3213 94),Z4492⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1320 94),Z6443,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u49 Z2514 49),Z7282,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3589⟩,⟨⟨(R u88 Z382 88),Z5182,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1797,Z6699,Z1797,Z1797⟩,⟨(R Z2801 u86 86),(R Z7681 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3877⟩,⟨⟨(R Z694 u30 30),(R (R Z5302 u20 20) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z2055 u36 36),Z6937,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z3045 127),(R (R (R Z4216 u20 20) u36 36) u84 84)⟩,⟨⟨(R Z965 u84 84),Z6008,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2318,(R Z7109 u92 92),Z2318,Z2318⟩,(R u127 Z3257 127),Z4632⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4946 u76 76) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1381,(R Z6575 u104 104),Z1381,Z1381⟩,⟨(R u113 Z2539 113),Z7387,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3684⟩,⟨⟨Z459,(R (R Z5208 u20 20) u84 84),Z459,Z459⟩,⟨Z1871,Z6746,Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z7804,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4028⟩,⟨⟨(R u15 Z727 15),(R Z5404 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u42 (R u34 Z2147 34) 42),(R Z6980 u92 92),(R u42 (R u34 Z2147 34) 42),(R u42 (R u34 Z2147 34) 42)⟩,Z3091,(R Z4268 u86 86)⟩,⟨⟨Z1082,Z6088,Z1082,Z1082⟩,⟨Z2347,(R Z7153 u104 104),Z2347,Z2347⟩,Z3328,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4780 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z6163,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u38 Z2368 38),Z7189,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3456⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5053 u76 76),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u94 Z1479 94),(R Z6631 u104 104),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u50 50),(R Z7573 u92 92),(R (R (R Z2673 u20 20) u36 36) u50 50),(R (R (R Z2673 u20 20) u36 36) u50 50)⟩,Z3762⟩,⟨⟨(R u79 Z555 79),(R (R Z5241 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6884,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u113 Z2946 113),(R Z7832 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4108 u76 76)⟩,⟨⟨(R u15 Z762 15),(R Z5776 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2229,(R Z7028 u116 116),Z2229,Z2229⟩,Z3175,Z4400⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4866 u36 36),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1290,(R Z6248 u92 92),Z1290,Z1290⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7234 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3531⟩,⟨⟨(R u79 Z343 79),(R (R Z5078 u36 36) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6667,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2750,(R (R Z7669 u92 92) u104 104),Z2750,Z2750⟩,Z3832⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5274 u20 20) u36 36) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2028 u104 104),Z6912,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3004,(R (R (R Z4190 u20 20) u84 84) u86 86)⟩,⟨⟨Z910,Z5856,Z910,Z910⟩,⟨(R u42 Z2255 42),Z7066,(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R u94 Z3223 94),Z4512⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),(R (R (R Z165 u2 2) u20 20) u36 36),(R (R (R Z165 u2 2) u20 20) u36 36)⟩,⟨Z1324,Z6448,Z1324,Z1324⟩,⟨(R u113 Z2527 113),(R Z7290 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3613⟩,⟨⟨Z406,Z5192,Z406,Z406⟩,⟨Z1808,Z6712,Z1808,Z1808⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7687 u92 92),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3881⟩,⟨⟨Z702,(R (R Z5307 u20 20) u84 84),Z702,Z702⟩,⟨(R u42 Z2093 42),(R Z6943 u116 116),(R u42 Z2093 42),(R u42 Z2093 42)⟩,(R u127 Z3056 127),(R (R Z4232 u20 20) u84 84)⟩,⟨⟨Z1023,Z6036,Z1023,Z1023⟩,⟨Z2328,(R Z7113 u92 92),Z2328,Z2328⟩,(R u63 Z3265 63),Z4648⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4951 u76 76) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1388 u92 92) u95 95),Z6587,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2576 113),Z7422,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3704⟩,⟨⟨(R u42 Z478 42),(R (R Z5216 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1912,(R Z6757 u104 104),Z1912,Z1912⟩,⟨Z2855,Z7813,Z2855,Z2855⟩,Z4040⟩,⟨⟨(R u15 Z732 15),(R Z5413 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u42 (R u34 Z2153 34) 42),Z7008,(R u42 (R u34 Z2153 34) 42),(R u42 (R u34 Z2153 34) 42)⟩,(R (R Z3118 u116 116) u128 128),(R Z4292 u86 86)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),Z6099,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2352,(R Z7157 u104 104),Z2352,Z2352⟩,Z3352,(R (R (R Z4734 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4785 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,Z6172,Z1235,Z1235⟩,⟨Z2390,Z7197,Z2390,Z2390⟩,Z3464⟩,⟨⟨Z300,(R (R Z5059 u20 20) u84 84),Z300,Z300⟩,⟨Z1492,(R Z6639 u104 104),Z1492,Z1492⟩,⟨(R u49 Z2713 49),Z7611,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3771⟩,⟨⟨Z579,(R (R Z5246 u20 20) u84 84),Z579,Z579⟩,⟨(R u38 Z1948 38),(R Z6894 u104 104),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2955 113),Z7838,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5781 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2237,(R Z7034 u116 116),Z2237,Z2237⟩,(R Z3199 u30 30),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4901,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1297,Z6276,Z1297,Z1297⟩,⟨Z2475,(R Z7258 u104 104),Z2475,Z2475⟩,Z3553⟩,⟨⟨Z353,Z5130,Z353,Z353⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6675,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2763 38),(R Z7673 u92 92),(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3861⟩,⟨⟨(R u79 Z657 79),(R (R Z5288 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z2034 38),Z6916,(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R Z3014 u106 106),(R (R Z4198 u20 20) u84 84)⟩,⟨⟨(R Z914 u84 84),Z5866,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2274,(R Z7075 u104 104),Z2274,Z2274⟩,(R u63 Z3238 63),(R Z4570 u36 36)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4933 u20 20) u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1334,(R (R Z6467 u92 92) u104 104),Z1334,Z1334⟩,⟨(R u113 Z2531 113),(R (R Z7336 u92 92) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3649⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1814,(R Z6724 u104 104),Z1814,Z1814⟩,⟨(R u63 Z2814 63),Z7793,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3885⟩,⟨⟨Z706,(R (R Z5311 u20 20) u84 84),Z706,Z706⟩,⟨(R Z2133 u106 106),(R Z6964 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3063 127),(R (R Z4242 u20 20) u84 84)⟩,⟨⟨Z1048,Z6071,Z1048,Z1048⟩,⟨Z2338,(R Z7117 u92 92),Z2338,Z2338⟩,(R u63 Z3270 63),Z4688⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5017 u36 36) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1393 u95 95),(R Z6603 u104 104),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2598 49),(R (R Z7431 u92 92) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3719⟩,⟨⟨(R Z506 u76 76),(R (R Z5221 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1922 u102 102),Z6791,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2881 u24 24),(R Z7819 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R (R Z4057 u76 76) u86 86)⟩,⟨⟨(R u15 Z737 15),(R Z5548 u36 36),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2191,Z7012,Z2191,Z2191⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z4310 u86 86)⟩,⟨⟨Z1129,Z6112,Z1129,Z1129⟩,⟨(R u38 Z2356 38),Z7162,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3395,Z4754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1161 88),(R Z6143 u104 104),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2361 42),Z7169,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3433⟩,⟨⟨(R u38 Z262 38),(R Z5042 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1418 u20 20),Z6615,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2634 113),(R Z7472 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3739⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5229 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u38 (R u34 Z1930 34) 38),(R (R Z6826 u92 92) u116 116),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u49 Z2920 49),(R Z7825 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4072 u76 76)⟩,⟨⟨(R u79 Z750 79),Z5705,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2215,(R Z7018 u104 104),Z2215,Z2215⟩,(R u127 Z3151 127),Z4348⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4821,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1273,Z6211,Z1273,Z1273⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z7215 u92 92),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3495⟩,⟨⟨(R u15 Z320 15),(R (R Z5067 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1532 94),(R Z6651 u104 104),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2732 113),Z7632,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3799⟩,⟨⟨Z588,(R (R Z5255 u20 20) u84 84),Z588,Z588⟩,⟨Z2015,Z6900,Z2015,Z2015⟩,⟨(R u42 Z2977 42),(R Z7846 u116 116),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z4144⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5787 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2243 42),(R Z7046 u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3208,Z4460⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4915 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1308,Z6344,Z1308,Z1308⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7276 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3572⟩,⟨⟨(R Z377 u24 24),Z5169,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6691 u116 116),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2781,(R Z7678 u92 92),Z2781,Z2781⟩,Z3874⟩,⟨⟨Z689,(R (R Z5299 u20 20) u84 84),Z689,Z689⟩,⟨(R u38 Z2045 38),Z6928,(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u63 Z3024 63),(R (R Z4208 u20 20) u84 84)⟩,⟨⟨Z960,Z5872,Z960,Z960⟩,⟨(R (R Z2292 u76 76) u106 106),Z7103,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3253 127),(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4938 u76 76) u86 86),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1356,(R Z6492 u92 92),Z1356,Z1356⟩,⟨(R u113 Z2536 113),(R (R Z7380 u104 104) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3677⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6736 u92 92),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u127 Z2840 127),(R Z7801 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3996⟩,⟨⟨(R u94 Z717 94),(R (R Z5377 u36 36) u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u42 (R u34 Z2144 34) 42),(R Z6977 u92 92),(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,Z3085,(R (R Z4252 u20 20) u84 84)⟩,⟨⟨(R Z1072 u86 86),Z6080,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2343,Z7148,Z2343,Z2343⟩,Z3325,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4772 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1174,Z6155,Z1174,Z1174⟩,⟨(R u42 (R u38 Z2365 38) 42),Z7173,(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,Z3452⟩,⟨⟨Z284,(R Z5046 u76 76),Z284,Z284⟩,⟨(R Z1470 u30 30),Z6624,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2652,(R Z7486 u116 116),Z2652,Z2652⟩,Z3759⟩,⟨⟨(R u15 Z531 15),(R (R Z5233 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z6865 u104 104),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u49 Z2932 49),(R Z7829 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4098 u76 76)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5766 u36 36),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2223,Z7023,Z2223,Z2223⟩,(R u127 Z3162 127),Z4372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4848,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1286,Z6228,Z1286,Z1286⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7226,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3506⟩,⟨⟨(R u79 Z335 79),(R (R Z5071 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z6660,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u113 Z2743 113),(R Z7665 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3829⟩,⟨⟨Z618,(R (R (R Z5271 u20 20) u36 36) u84 84),Z618,Z618⟩,⟨(R Z2024 u104 104),(R Z6905 u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2992,(R Z7852 u116 116),Z2992,Z2992⟩,Z4176⟩,⟨⟨(R (R Z886 u20 20) u50 50),Z5853,(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z2249,Z7051,Z2249,Z2249⟩,Z3220,Z4496⟩⟩,⟨⟨⟨Z139,(R (R (R Z4923 u20 20) u76 76) u84 84),Z139,Z139⟩,⟨(R u94 Z1321 94),Z6444,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R (R u49 (R Z2524 u33 33) 49) u50 50),Z7285,(R (R u49 (R Z2524 u33 33) 49) u50 50),(R (R u49 (R Z2524 u33 33) 49) u50 50)⟩,Z3591⟩,⟨⟨(R u88 Z385 88),Z5187,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1798,Z6700,Z1798,Z1798⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7683 u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3878⟩,⟨⟨(R Z695 u30 30),(R (R Z5303 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u42 Z2084 42),(R Z6939 u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3049 127),(R (R Z4222 u20 20) u84 84)⟩,⟨⟨(R Z966 u84 84),Z6012,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2319,(R Z7110 u92 92),Z2319,Z2319⟩,(R u127 Z3258 127),Z4636⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4948 u76 76) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,(R Z6576 u104 104),Z1382,Z1382⟩,⟨(R u113 Z2540 113),Z7394,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3686⟩,⟨⟨Z471,(R (R Z5209 u20 20) u84 84),Z471,Z471⟩,⟨(R u38 Z1873 38),Z6747,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2849 127),Z7807,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4032⟩,⟨⟨(R u15 Z728 15),(R Z5406 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u42 Z2149 42),(R Z6981 u92 92),(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3092,(R (R Z4274 u36 36) u86 86)⟩,⟨⟨Z1083,(R Z6091 u116 116),Z1083,Z1083⟩,⟨Z2348,(R Z7154 u104 104),Z2348,Z2348⟩,Z3335,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4781 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1218 88),Z6164,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2377,(R Z7190 u92 92),Z2377,Z2377⟩,Z3458⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5055 u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u94 Z1480 94),(R Z6632 u104 104),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2700,(R Z7576 u92 92),Z2700,Z2700⟩,Z3763⟩,⟨⟨(R u79 Z556 79),(R (R Z5243 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6886,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u113 Z2947 113),Z7833,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4112 u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z5777 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2231,Z7029,Z2231,Z2231⟩,Z3177,Z4404⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1291,Z6264,Z1291,Z1291⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7235 u92 92) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3536⟩,⟨⟨(R u79 Z344 79),Z5102,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6668,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2753,(R (R (R Z7670 u92 92) u104 104) u116 116),Z2753,Z2753⟩,Z3858⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5275 u20 20) u36 36) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2029,Z6913,Z2029,Z2029⟩,Z3006,(R (R (R Z4192 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5858,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u42 Z2258 42),Z7067,(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R Z3224 u128 128),(R Z4558 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u20 20) u36 36),(R (R (R Z4929 u20 20) u76 76) u84 84),(R (R (R Z167 u2 2) u20 20) u36 36),(R (R (R Z167 u2 2) u20 20) u36 36)⟩,⟨(R u94 Z1331 94),(R Z6460 u92 92),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u113 Z2528 113),Z7292,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3620⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1809,Z6714,Z1809,Z1809⟩,⟨Z2806,(R Z7769 u104 104),Z2806,Z2806⟩,Z3882⟩,⟨⟨(R u94 Z703 94),(R (R Z5308 u20 20) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z2109 u33 33),Z6944,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u127 Z3057 127),(R (R Z4236 u20 20) u84 84)⟩,⟨⟨Z1025,Z6040,Z1025,Z1025⟩,⟨Z2329,(R Z7114 u92 92),Z2329,Z2329⟩,(R u63 Z3266 63),Z4676⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4975 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1389 u92 92) u95 95),Z6588,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z7427 u92 92) u104 104),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3706⟩,⟨⟨(R Z480 u2 2),(R (R Z5218 u20 20) u84 84),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R Z1918 u102 102),Z6762,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,Z7814,Z2859,Z2859⟩,(R Z4052 u76 76)⟩,⟨⟨(R u15 Z733 15),(R Z5414 u86 86),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u42 (R u34 Z2154 34) 42),(R Z7009 u104 104),(R u42 (R u34 Z2154 34) 42),(R u42 (R u34 Z2154 34) 42)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z4296 u86 86)⟩,⟨⟨(R Z1099 u24 24),Z6100,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u42 (R u38 Z2353 38) 42),Z7158,(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,Z3357,(R Z4737 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4789 u36 36) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1236,(R Z6188 u92 92),Z1236,Z1236⟩,⟨(R (R Z2395 u102 102) u106 106),Z7198,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3467⟩,⟨⟨(R u15 Z302 15),(R (R Z5060 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1499 u95 95),(R Z6640 u104 104),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2718 49),(R Z7617 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3773⟩,⟨⟨Z580,(R (R (R Z5248 u20 20) u36 36) u84 84),Z580,Z580⟩,⟨Z1977,Z6895,Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z7839,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5782 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2238,Z7036,Z2238,Z2238⟩,(R Z3200 u30 30),Z4440⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4902,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1298,Z6280,Z1298,Z1298⟩,⟨Z2476,Z7263,Z2476,Z2476⟩,Z3559⟩,⟨⟨Z360,(R Z5151 u36 36),Z360,Z360⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6679 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2767 38),(R Z7674 u92 92),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3863⟩,⟨⟨(R u79 Z659 79),(R (R Z5289 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2038,Z6917,Z2038,Z2038⟩,(R Z3015 u106 106),(R (R Z4200 u20 20) u84 84)⟩,⟨⟨(R Z915 u86 86),Z5868,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2276,Z7080,Z2276,Z2276⟩,(R u63 Z3239 63),(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1338 u92 92),(R (R Z6468 u92 92) u104 104),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u113 Z2532 113),(R Z7338 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3651⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1815,Z6726,Z1815,Z1815⟩,⟨(R u63 Z2815 63),Z7796,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u94 Z707 94),(R (R Z5312 u20 20) u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z2134 u106 106),Z6967,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3068,(R (R Z4244 u20 20) u84 84)⟩,⟨⟨Z1063,Z6072,Z1063,Z1063⟩,⟨Z2339,Z7139,Z2339,Z2339⟩,(R u63 Z3272 63),Z4696⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5019 u36 36) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1397,(R Z6604 u104 104),Z1397,Z1397⟩,⟨(R u49 Z2609 49),(R Z7432 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3721⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5222 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1923,Z6817,Z1923,Z1923⟩,⟨(R Z2883 u24 24),(R Z7821 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u15 Z738 15),Z5572,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2203,Z7014,Z2203,Z2203⟩,Z3124,(R Z4312 u86 86)⟩,⟨⟨(R Z1153 u24 24),(R Z6124 u92 92),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u38 Z2357 38),Z7163,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3397,(R Z4758 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),(R (R Z4769 u20 20) u84 84),(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R u88 Z1162 88),(R Z6144 u104 104),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u38 Z2362 38),(R Z7170 u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3434⟩,⟨⟨(R u38 Z263 38),(R Z5043 u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1447,Z6616,Z1447,Z1447⟩,⟨(R u113 Z2635 113),Z7481,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3741⟩,⟨⟨Z512,(R (R Z5230 u20 20) u84 84),Z512,Z512⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z6827 u92 92),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u49 Z2921 49),(R Z7826 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4076 u76 76)⟩,⟨⟨(R u79 Z751 79),Z5706,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2217,(R (R Z7019 u104 104) u116 116),Z2217,Z2217⟩,(R u127 Z3152 127),Z4352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1282,Z6212,Z1282,Z1282⟩,⟨Z2401,(R Z7220 u104 104),Z2401,Z2401⟩,Z3496⟩,⟨⟨(R u79 Z328 79),(R (R Z5068 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1533 94),(R Z6652 u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2733 113),(R Z7658 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3823⟩,⟨⟨Z589,(R (R Z5256 u20 20) u84 84),Z589,Z589⟩,⟨Z2016,Z6901,Z2016,Z2016⟩,⟨Z2978,(R Z7847 u116 116),Z2978,Z2978⟩,Z4160⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5827,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2245 42),Z7047,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u94 Z3210 94),Z4468⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4917 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1311 u30 30),(R Z6404 u92 92),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z7277 u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3578⟩,⟨⟨(R Z378 u24 24),Z5180,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6692 u116 116),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2790,(R (R Z7679 u92 92) u116 116),Z2790,Z2790⟩,Z3875⟩,⟨⟨(R Z692 u30 30),(R (R Z5300 u20 20) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u38 Z2046 38),Z6930,(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u63 Z3025 63),(R (R (R Z4213 u20 20) u36 36) u84 84)⟩,⟨⟨Z961,Z5964,Z961,Z961⟩,⟨(R Z2293 u76 76),Z7105,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u127 Z3254 127),(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1364,Z6571,Z1364,Z1364⟩,⟨(R u113 Z2537 113),(R Z7381 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3680⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z6741 u104 104),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2841 127),(R Z7802 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4000⟩,⟨⟨(R Z719 u80 80),(R (R Z5379 u36 36) u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u42 (R u34 Z2145 34) 42),(R Z6978 u92 92),(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,Z3086,(R Z4258 u86 86)⟩,⟨⟨(R Z1074 u86 86),Z6084,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2344,Z7151,Z2344,Z2344⟩,Z3326,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4774 u20 20) u36 36) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1181 u95 95),Z6156,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u42 (R u38 Z2366 38) 42),(R Z7181 u104 104),(R u42 (R u38 Z2366 38) 42),(R u42 (R u38 Z2366 38) 42)⟩,Z3454⟩,⟨⟨(R Z294 u86 86),(R Z5051 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1471 u30 30),Z6627,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u50 50),Z7488,(R (R (R Z2670 u20 20) u36 36) u50 50),(R (R (R Z2670 u20 20) u36 36) u50 50)⟩,Z3760⟩,⟨⟨(R u79 Z550 79),(R (R Z5234 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z6867 u104 104),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u113 Z2940 113),(R (R Z7830 u104 104) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u15 Z759 15),(R Z5774 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2224,Z7026,Z2224,Z2224⟩,(R u127 Z3164 127),Z4390⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4860 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1287,Z6232,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7231 u92 92) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3517⟩,⟨⟨(R u79 Z340 79),(R (R Z5072 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z6663 u116 116),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2744 113),(R (R Z7667 u92 92) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3830⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5272 u20 20) u36 36) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2025 u104 104),Z6908,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2995,Z4180⟩,⟨⟨(R (R (R Z887 u2 2) u20 20) u50 50),Z5854,(R (R (R Z887 u2 2) u20 20) u50 50),(R (R (R Z887 u2 2) u20 20) u50 50)⟩,⟨Z2252,Z7052,Z2252,Z2252⟩,(R u94 Z3221 94),Z4500⟩⟩,⟨⟨⟨Z141,(R (R (R Z4924 u20 20) u76 76) u84 84),Z141,Z141⟩,⟨Z1322,Z6445,Z1322,Z1322⟩,⟨(R u113 Z2525 113),Z7288,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3594⟩,⟨⟨(R u88 Z391 88),Z5188,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1799,(R Z6708 u116 116),Z1799,Z1799⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7684 u92 92),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3879⟩,⟨⟨(R Z696 u30 30),(R (R Z5304 u20 20) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u42 Z2089 42),Z6941,(R u42 Z2089 42),(R u42 Z2089 42)⟩,(R u127 Z3050 127),(R (R Z4224 u20 20) u84 84)⟩,⟨⟨(R Z967 u84 84),Z6032,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2326,(R (R Z7111 u92 92) u104 104),Z2326,Z2326⟩,(R u127 Z3260 127),Z4640⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4949 u76 76) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1383,Z6580,Z1383,Z1383⟩,⟨(R u113 Z2572 113),Z7397,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3689⟩,⟨⟨(R u42 Z472 42),(R (R (R Z5212 u20 20) u36 36) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1897 u33 33),Z6749,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2850 127),Z7808,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4034⟩,⟨⟨(R u15 Z730 15),(R Z5410 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u42 (R u34 Z2150 34) 42),(R Z7002 u104 104),(R u42 (R u34 Z2150 34) 42),(R u42 (R u34 Z2150 34) 42)⟩,Z3094,(R (R Z4276 u36 36) u86 86)⟩,⟨⟨Z1086,Z6095,Z1086,Z1086⟩,⟨(R u42 Z2349 42),(R (R Z7155 u104 104) u116 116),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3341,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4782 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z6167,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2378,Z7193,Z2378,Z2378⟩,Z3460⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5057 u20 20) u84 84) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u94 Z1481 94),(R Z6635 u104 104),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2706 49),(R Z7577 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3764⟩,⟨⟨(R u79 Z557 79),(R (R Z5244 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6888,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u113 Z2952 113),Z7835,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4116 u76 76)⟩,⟨⟨(R u15 Z765 15),(R Z5778 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2235,Z7030,Z2235,Z2235⟩,Z3194,Z4408⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4899,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1292,(R Z6267 u104 104),Z1292,Z1292⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7236 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3538⟩,⟨⟨(R u79 Z346 79),Z5111,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6671,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2756 38),(R (R Z7671 u92 92) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3859⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5276 u20 20) u36 36) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z2032 38),(R Z6914 u116 116),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R Z3012 u106 106),(R (R Z4194 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5860,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2261,Z7069,Z2261,Z2261⟩,(R u63 Z3232 63),(R Z4560 u36 36)⟩⟩,⟨⟨⟨Z174,(R (R (R Z4931 u20 20) u76 76) u84 84),Z174,Z174⟩,⟨(R u94 Z1332 94),(R Z6464 u92 92),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u113 Z2529 113),Z7305,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3642⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1812,Z6716,Z1812,Z1812⟩,⟨(R u63 Z2808 63),(R Z7780 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3883⟩,⟨⟨Z704,(R (R Z5309 u20 20) u84 84),Z704,Z704⟩,⟨(R Z2130 u106 106),Z6945,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3061 127),(R (R Z4238 u20 20) u84 84)⟩,⟨⟨Z1027,(R Z6056 u92 92),Z1027,Z1027⟩,⟨Z2330,(R (R Z7115 u92 92) u116 116),Z2330,Z2330⟩,(R u63 Z3267 63),Z4680⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5015 u36 36) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1390 u92 92) u95 95),Z6596,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2594,(R Z7429 u92 92),Z2594,Z2594⟩,Z3716⟩,⟨⟨Z491,(R (R Z5219 u20 20) u84 84),Z491,Z491⟩,⟨(R Z1919 u102 102),Z6763,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,Z7817,Z2860,Z2860⟩,(R (R (R Z4054 u20 20) u76 76) u84 84)⟩,⟨⟨(R u15 Z734 15),(R Z5417 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u42 (R u34 Z2156 34) 42),Z7010,(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,(R (R Z3120 u92 92) u128 128),(R Z4298 u86 86)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),Z6104,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u42 Z2354 42),Z7159,(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3359,(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4814,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1239,Z6203,Z1239,Z1239⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7199 u116 116),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3488⟩,⟨⟨(R u15 Z305 15),(R (R Z5061 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z6643 u104 104) u116 116),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u49 Z2719 49),Z7622,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3774⟩,⟨⟨Z581,(R (R Z5250 u20 20) u84 84),Z581,Z581⟩,⟨Z1978,Z6896,Z1978,Z1978⟩,⟨(R u113 Z2958 113),(R Z7841 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4128 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5783 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2240,Z7038,Z2240,Z2240⟩,(R Z3201 u30 30),Z4448⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1302,Z6288,Z1302,Z1302⟩,⟨Z2477,Z7271,Z2477,Z2477⟩,Z3561⟩,⟨⟨Z366,(R Z5152 u36 36),Z366,Z366⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6683,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,(R (R Z7675 u92 92) u116 116),Z2768,Z2768⟩,Z3866⟩,⟨⟨(R u79 Z660 79),(R (R Z5290 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2039,(R Z6920 u92 92),Z2039,Z2039⟩,(R Z3016 u106 106),(R (R Z4202 u20 20) u84 84)⟩,⟨⟨Z917,Z5869,Z917,Z917⟩,⟨Z2285,(R Z7095 u92 92),Z2285,Z2285⟩,(R u63 Z3241 63),(R Z4574 u36 36)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4935 u20 20) u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1341,(R Z6472 u92 92),Z1341,Z1341⟩,⟨(R u113 Z2533 113),(R Z7341 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3668⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1817,Z6727,Z1817,Z1817⟩,⟨(R u63 Z2826 63),(R Z7797 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3980⟩,⟨⟨(R u94 Z714 94),(R (R Z5330 u36 36) u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2135,Z6970,Z2135,Z2135⟩,Z3071,(R (R Z4246 u20 20) u84 84)⟩,⟨⟨Z1065,(R Z6075 u104 104),Z1065,Z1065⟩,⟨Z2340,Z7143,Z2340,Z2340⟩,Z3318,Z4700⟩⟩,⟨⟨⟨Z244,(R Z5030 u76 76),Z244,Z244⟩,⟨Z1398,Z6607,Z1398,Z1398⟩,⟨(R u49 Z2610 49),(R Z7433 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3733⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5223 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z6820 u92 92),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u88 Z2889 88),(R Z7822 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u15 Z741 15),(R Z5611 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2211,Z7015,Z2211,Z2211⟩,(R u63 Z3127 63),Z4320⟩,⟨⟨(R u88 Z1156 88),Z6136,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2358,(R Z7164 u116 116),Z2358,Z2358⟩,Z3399,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4770 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,Z6147,Z1167,Z1167⟩,⟨(R u38 Z2363 38),(R Z7171 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3437⟩,⟨⟨(R u38 Z267 38),(R Z5044 u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1468 u30 30),(R Z6619 u116 116),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2636 113),Z7484,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3756⟩,⟨⟨(R u15 Z518 15),(R (R Z5231 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 Z1934 38),(R Z6828 u92 92),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2927 49),(R (R Z7827 u104 104) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4084 u36 36) u76 76)⟩,⟨⟨(R u79 Z753 79),(R Z5762 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2218,(R Z7020 u104 104),Z2218,Z2218⟩,(R u127 Z3153 127),Z4356⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4834,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1283,Z6216,Z1283,Z1283⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7223,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3498⟩,⟨⟨(R u79 Z331 79),(R (R Z5069 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1536 94),Z6656,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2738 113),(R (R Z7660 u92 92) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3826⟩,⟨⟨Z590,(R (R Z5257 u20 20) u84 84),Z590,Z590⟩,⟨Z2019,Z6902,Z2019,Z2019⟩,⟨(R u42 Z2981 42),Z7848,(R u42 Z2981 42),(R u42 Z2981 42)⟩,Z4168⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5834,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2246 42),Z7049,(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R u94 Z3212 94),Z4484⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1319 94),(R Z6423 u104 104),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7279,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3585⟩,⟨⟨(R Z379 u24 24),Z5181,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1796,Z6695,Z1796,Z1796⟩,⟨(R Z2800 u102 102),(R Z7680 u92 92),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3876⟩,⟨⟨Z693,(R (R Z5301 u20 20) u84 84),Z693,Z693⟩,⟨Z2050,(R Z6934 u92 92),Z2050,Z2050⟩,(R u63 Z3037 63),(R (R (R Z4214 u20 20) u36 36) u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z6003 u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2294 u76 76) u106 106),Z7106,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u127 Z3255 127),Z4628⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4944 u76 76) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1366,Z6572,Z1366,Z1366⟩,⟨(R u113 Z2538 113),(R Z7382 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3682⟩,⟨⟨Z455,(R (R (R Z5207 u20 20) u84 84) u86 86),Z455,Z455⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z6742,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2846 127),Z7803,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4012 u36 36)⟩,⟨⟨(R u15 Z726 15),(R (R Z5381 u36 36) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u42 Z2146 42),(R (R Z6979 u92 92) u116 116),(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3087,(R Z4260 u86 86)⟩,⟨⟨Z1075,Z6087,Z1075,Z1075⟩,⟨Z2345,(R Z7152 u104 104),Z2345,Z2345⟩,Z3327,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4776 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z6160 u116 116),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u42 Z2367 42),Z7186,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3455⟩,⟨⟨(R Z295 u102 102),(R Z5052 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u94 Z1478 94),Z6628,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u50 50),(R (R Z7571 u92 92) u104 104),(R (R (R Z2671 u20 20) u36 36) u50 50),(R (R (R Z2671 u20 20) u36 36) u50 50)⟩,Z3761⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5237 u20 20) u36 36) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u38 Z1940 38),Z6873,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2943 113),(R (R Z7831 u104 104) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u15 Z760 15),(R Z5775 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2225,Z7027,Z2225,Z2225⟩,(R u127 Z3166 127),Z4392⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4864 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1288,Z6244,Z1288,Z1288⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7233 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3528⟩,⟨⟨(R u79 Z341 79),(R Z5074 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1545 94),(R Z6664 u116 116),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2745 113),(R (R Z7668 u92 92) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3831⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5273 u20 20) u36 36) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2027 u104 104),(R Z6910 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3002,Z4188⟩,⟨⟨(R (R (R Z888 u2 2) u20 20) u50 50),Z5855,(R (R (R Z888 u2 2) u20 20) u50 50),(R (R (R Z888 u2 2) u20 20) u50 50)⟩,⟨(R u42 Z2254 42),Z7062,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u94 Z3222 94),Z4504⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),(R (R (R Z4925 u20 20) u76 76) u84 84),(R (R (R Z164 u2 2) u20 20) u36 36),(R (R (R Z164 u2 2) u20 20) u36 36)⟩,⟨Z1323,Z6447,Z1323,Z1323⟩,⟨(R u113 Z2526 113),Z7289,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3595⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5191,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1800,Z6711,Z1800,Z1800⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7685 u92 92) u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3880⟩,⟨⟨(R Z697 u30 30),(R (R Z5305 u20 20) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u42 Z2090 42),Z6942,(R u42 Z2090 42),(R u42 Z2090 42)⟩,(R u127 Z3051 127),(R (R Z4230 u20 20) u84 84)⟩,⟨⟨Z969,Z6035,Z969,Z969⟩,⟨Z2327,(R Z7112 u92 92),Z2327,Z2327⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128),Z4642⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4950 u76 76) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1387,Z6584,Z1387,Z1387⟩,⟨(R u113 Z2574 113),(R Z7411 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3699⟩,⟨⟨(R u42 Z475 42),(R (R Z5214 u20 20) u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1911,(R Z6752 u92 92),Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z7811,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4036⟩,⟨⟨(R u15 Z731 15),(R Z5412 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u42 (R u34 Z2151 34) 42),Z7007,(R u42 (R u34 Z2151 34) 42),(R u42 (R u34 Z2151 34) 42)⟩,Z3100,(R Z4284 u86 86)⟩,⟨⟨Z1095,Z6096,Z1095,Z1095⟩,⟨(R u38 Z2350 38),(R Z7156 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3351,(R Z4733 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4783 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6168,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2384,(R Z7195 u104 104),Z2384,Z2384⟩,Z3462⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5058 u20 20) u84 84),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u94 Z1482 94),(R Z6636 u104 104),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2707 49),Z7604,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3765⟩,⟨⟨(R Z562 u76 76),(R (R Z5245 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u38 Z1944 38),(R Z6889 u92 92),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2953 113),Z7836,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u15 Z767 15),(R Z5779 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2236,Z7032,Z2236,Z2236⟩,Z3198,Z4420⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4900,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1296,Z6272,Z1296,Z1296⟩,⟨Z2454,(R Z7237 u92 92),Z2454,Z2454⟩,Z3540⟩,⟨⟨Z349,Z5112,Z349,Z349⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6672,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2757,(R (R Z7672 u92 92) u104 104),Z2757,Z2757⟩,Z3860⟩,⟨⟨(R u79 Z648 79),(R (R Z5287 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z2033 38),Z6915,(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3013,(R (R Z4196 u20 20) u84 84)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5862,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2273,(R Z7070 u92 92),Z2273,Z2273⟩,(R u63 Z3235 63),(R Z4568 u36 36)⟩⟩,⟨⟨⟨Z180,(R (R (R Z4932 u20 20) u76 76) u84 84),Z180,Z180⟩,⟨(R u94 Z1333 94),(R (R Z6465 u92 92) u104 104),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u113 Z2530 113),Z7331,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3644⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1813,(R Z6719 u92 92),Z1813,Z1813⟩,⟨(R u63 Z2811 63),(R Z7781 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3884⟩,⟨⟨(R u94 Z705 94),(R (R Z5310 u20 20) u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z2131 u106 106),(R Z6959 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3062 127),(R (R Z4240 u20 20) u84 84)⟩,⟨⟨Z1046,Z6068,Z1046,Z1046⟩,⟨Z2331,(R Z7116 u92 92),Z2331,Z2331⟩,(R u63 Z3269 63),Z4684⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5016 u36 36) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1392 u92 92) u95 95),Z6600,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2597 49),(R Z7430 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3718⟩,⟨⟨Z502,(R (R Z5220 u20 20) u84 84),Z502,Z502⟩,⟨(R Z1920 u102 102),(R Z6786 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2871,(R Z7818 u104 104),Z2871,Z2871⟩,(R (R (R Z4056 u20 20) u76 76) u84 84)⟩,⟨⟨(R u15 Z735 15),(R Z5546 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2189,Z7011,Z2189,Z2189⟩,(R (R (R Z3122 u92 92) u116 116) u128 128),(R Z4300 u86 86)⟩,⟨⟨(R (R Z1102 u24 24) u30 30),Z6108,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u42 Z2355 42),(R Z7160 u116 116),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3392,(R (R Z4751 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4816 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1259,(R Z6207 u104 104),Z1259,Z1259⟩,⟨(R Z2397 u106 106),Z7200,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3489⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5063 u20 20) u36 36) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z6647 u104 104),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2727 113),Z7629,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3793⟩,⟨⟨Z585,(R (R Z5252 u20 20) u84 84),Z585,Z585⟩,⟨Z2001,Z6897,Z2001,Z2001⟩,⟨Z2965,Z7842,Z2965,Z2965⟩,Z4136⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5784 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2241,Z7040,Z2241,Z2241⟩,(R Z3202 u30 30),Z4452⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4905 u76 76) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1303,Z6292,Z1303,Z1303⟩,⟨Z2478,(R Z7274 u104 104),Z2478,Z2478⟩,Z3563⟩,⟨⟨(R Z374 u24 24),Z5166,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1765,Z6684,Z1765,Z1765⟩,⟨(R u38 Z2769 38),(R Z7676 u92 92),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3868⟩,⟨⟨Z669,(R (R Z5291 u20 20) u84 84),Z669,Z669⟩,⟨Z2040,(R Z6925 u104 104),Z2040,Z2040⟩,(R Z3017 u106 106),(R (R Z4204 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),Z5870,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7100 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u63 Z3242 63),(R Z4576 u36 36)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4936 u20 20) u76 76) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1343,(R Z6476 u92 92),Z1343,Z1343⟩,⟨(R u113 Z2534 113),(R Z7363 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3670⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1853,Z6729,Z1853,Z1853⟩,⟨(R u127 Z2834 127),(R Z7798 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z3982 u20 20) u84 84)⟩,⟨⟨Z715,(R Z5339 u86 86),Z715,Z715⟩,⟨(R u42 (R u34 Z2138 34) 42),(R Z6974 u92 92),(R u42 (R u34 Z2138 34) 42),(R u42 (R u34 Z2138 34) 42)⟩,Z3073,(R (R Z4248 u20 20) u84 84)⟩,⟨⟨(R Z1070 u86 86),(R Z6076 u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2341,(R Z7145 u104 104),Z2341,Z2341⟩,Z3320,Z4708⟩⟩,⟨⟨⟨Z247,(R Z5031 u76 76),Z247,Z247⟩,⟨Z1404,Z6608,Z1404,Z1404⟩,⟨(R u113 Z2632 113),Z7459,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3735⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5225 u20 20) u36 36) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u38 Z1928 38),(R (R Z6822 u92 92) u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z7823 u104 104),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,(R Z4064 u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z5612 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2212,(R Z7016 u104 104),Z2212,Z2212⟩,(R u63 Z3128 63),Z4324⟩,⟨⟨(R u88 Z1158 88),Z6139,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 (R u38 Z2359 38) 42),Z7165,(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,Z3417,Z4764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23421 ok23421)
