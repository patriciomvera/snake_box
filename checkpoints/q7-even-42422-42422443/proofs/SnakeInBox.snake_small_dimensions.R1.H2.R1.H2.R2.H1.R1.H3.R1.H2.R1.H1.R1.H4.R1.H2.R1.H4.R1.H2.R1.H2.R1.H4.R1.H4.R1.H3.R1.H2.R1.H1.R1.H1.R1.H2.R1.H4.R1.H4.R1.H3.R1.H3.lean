import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s19171 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1135026961187029032) (lf 155655) (lf 155655)) (node (lf 62126769446953) (lf 6051198663690790535176) (lf 62126769446953) (lf 62126769446953)) (node (lf 1794139) (lf 936852081955274800) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 1140957189) (lf 8043645209526441345082) (lf 1140957189) (lf 1140957189)) (node (lf 12953526455) (lf 909808493555515404) (lf 12953526455) (lf 12953526455)) (node (lf 7852630117) (lf 7453367414664683094076) (lf 7852630117) (lf 7852630117)) (lf 3383707)) (node (node (lf 10330428900450144256008) (lf 115461539381260) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 12027736546106338197510) (lf 738671705970737172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023543) (lf 1135007172595253302)) (node (node (lf 10773348927598900822020) (lf 1004417078058942514) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6510223377) (lf 990882084149395492) (lf 6510223377) (lf 6510223377)) (lf 2056431) (lf 79172353818640))) (node (node (node (lf 1089541) (lf 8265006131814288850990) (lf 1089541) (lf 1089541)) (node (lf 8929061901273685835922) (lf 8707601867903835865096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 990906273405468720) (lf 53332555817045) (lf 53332555817045)) (lf 3260743)) (node (node (lf 7600842263877932630150) (lf 1008911877164236864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548349) (lf 828755793682972684) (lf 1548349) (lf 1548349)) (node (lf 16846250187) (lf 8707773037675025088580) (lf 16846250187) (lf 16846250187)) (lf 1008913528579162128)) (node (node (lf 990895282853200020) (lf 1004410478975811604) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 129207314800843) (lf 936830091722620948) (lf 129207314800843) (lf 129207314800843)) (lf 8389615707) (lf 107215269527616)) (node (node (lf 22542605918217) (lf 1004411581171810364) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092909203) (lf 7453331372673524531236) (lf 133605092909203) (lf 133605092909203)) (lf 17249050849) (lf 9298113855443775946768))) (node (node (node (lf 13221798021) (lf 1135007169977434164) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864341) (lf 6789203534629336137736) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101305045) (lf 7453367409167124955186) (lf 15101305045) (lf 15101305045)) (lf 3473755)) (node (node (lf 1204243) (lf 105012487356424) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 891813885987192844) (lf 516151) (lf 516151)) (node (lf 13577380161132323242064) (lf 9003074068540780544074) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 138549404860456)) (node (node (lf 1826971) (lf 1004411579561197604) (lf 1826971) (lf 1826971)) (node (lf 6241787973) (lf 7231970434992514236436) (lf 6241787973) (lf 6241787973)) (lf 68726792364093) (lf 117658683834454)) (node (node (lf 15772115115) (lf 1062972120760156228) (lf 15772115115) (lf 15772115115)) (node (lf 7852499029) (lf 828753594659766310) (lf 7852499029) (lf 7852499029)) (lf 3326217) (lf 102258474123304))) (node (node (node (lf 2751602697) (lf 116555749425204) (lf 2751602697) (lf 2751602697)) (node (lf 7010591510958326464662) (lf 8707745983091911983112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1013431976714698912) (lf 7674728341350577111096) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3482023)) (node (node (lf 14295408787) (lf 122605478772748) (lf 14295408787) (lf 14295408787)) (node (lf 1153027620231119008) (lf 990899676335603724) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16846315731) (lf 105564055535668)) (node (node (lf 12953329809) (lf 105015708942384) (lf 12953329809) (lf 12953329809)) (node (lf 131405666967755) (lf 9002947938064399990804) (lf 131405666967755) (lf 131405666967755)) (lf 9445872513900345131196) (lf 963849490866176016)) (node (node (lf 96218744414351) (lf 1099000918584492112) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364932) (lf 7674728333653995716650) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3309861) (lf 1008911876090232872)))) (node (node (node (node (lf 1204357) (lf 819750793317351470) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 6789068426640514777096) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 936856480001851440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3408193)) (node (node (lf 3154255887) (lf 927847083871420480) (lf 3154255887) (lf 3154255887)) (node (lf 67623924949035) (lf 801730896981164044) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564517) (lf 9002893916859104002108) (lf 7852564517) (lf 7852564517)) (lf 878297594512916496)) (node (node (lf 1269899) (lf 129757338238988) (lf 1269899) (lf 1269899)) (node (lf 963883583311200390) (lf 7231862348601457147924) (lf 963883583311200390) (lf 963883583311200390)) (lf 2023607) (lf 927847081589604387)) (node (node (lf 30239724199943) (lf 1099000916571226162) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027448465) (lf 6936777502612443775012) (lf 14027448465) (lf 14027448465)) (lf 2023647) (lf 7084387473004291375120))) (node (node (node (lf 4630585349) (lf 8265069182209072152622) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864371) (lf 6789149491433807593480) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369947) (lf 1098993765584617520) (lf 8389369947) (lf 8389369947)) (lf 3359055)) (node (node (lf 44533509398541) (lf 8265096221399022469198) (lf 44533509398541) (lf 44533509398541)) (node (lf 68723839311925) (lf 107756703318028) (lf 68723839311925) (lf 68723839311925)) (node (lf 1941613) (lf 9002947964452679057476) (lf 1941613) (lf 1941613)) (lf 95668450738216)) (node (node (lf 270351) (lf 1004418175557320724) (lf 270351) (lf 270351)) (node (lf 1053962173196812426) (lf 6936777493816350752788) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16980599019) (lf 963883583041880142)) (node (node (lf 31339370061861) (lf 1062972120223285308) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206032956583854226) (lf 7453367401470543560740) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 17248821441) (lf 8265123208911926280208))) (node (node (node (lf 4765048839) (lf 927847081589604404) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 8707664918298619166728) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 9002893911361545863218) (lf 794719) (lf 794719)) (lf 3408225)) (node (node (lf 5570453523) (lf 1004392885984198664) (lf 5570453523) (lf 5570453523)) (node (lf 1564855) (lf 990893079265738764) (lf 1564855) (lf 1564855)) (node (lf 13577380161132323012656) (lf 9003074072938827055186) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 864786796906020910)) (node (node (lf 1826959) (lf 1099000915631702052) (lf 1826959) (lf 1826959)) (node (lf 6241787917) (lf 8117414150532183326740) (lf 6241787917) (lf 6241787917)) (lf 114852675792889672121417788) (lf 119857707090010)) (node (node (lf 15906349227) (lf 1004417079401119814) (lf 15906349227) (lf 15906349227)) (node (lf 7852433429) (lf 1098969576328527910) (lf 7852433429) (lf 7852433429)) (lf 3375377) (lf 123151745187880))) (node (node (node (lf 79174032212100) (lf 117655261069364) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653868811560468630) (lf 8117504215927661133832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 9002893914660080746552) (lf 843877) (lf 843877)) (lf 3277173)) (node (node (lf 712727) (lf 12818186252) (lf 712727) (lf 712727)) (node (lf 680003) (lf 1062958370958917644) (lf 680003) (lf 680003)) (lf 2007157) (lf 119859854393396)) (node (node (lf 303139) (lf 111063492804656) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 9003074038853966594068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9445872510601273245884) (lf 783705503489703952)) (node (node (lf 855780147877691534) (lf 1099008064269221996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839151175) (lf 891810587452260400) (lf 5839151175) (lf 5839151175)) (lf 3227943) (lf 1008919572671741992)))) (node (node (node (node (lf 1204359) (lf 95665028235310) (lf 1204359) (lf 1204359)) (node (lf 92487031301390908245950482) (lf 7748299118475156291592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139083) (lf 936857579513495600) (lf 138003542139083) (lf 138003542139083)) (lf 3522881)) (node (node (lf 9731956871) (lf 954868681635692608) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393267) (lf 936838887815544844) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315742763) (lf 9002920938456868274236) (lf 7315742763) (lf 7315742763)) (lf 864780748316999696)) (node (node (lf 14698373275) (lf 860278798225293332) (lf 14698373275) (lf 14698373275)) (node (lf 14027382921) (lf 747678905225494548) (lf 14027382921) (lf 14027382921)) (lf 2023669) (lf 963875879145439267)) (node (node (lf 88859811084653856798556166) (lf 1004417078461595704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 6936804524210208047140) (lf 1728595) (lf 1728595)) (lf 9445859000902036996286) (lf 864770300809052176))) (node (node (node (lf 2483200005) (lf 8265096203806836424750) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 765686706665242632) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369941) (lf 6936804531906789441586) (lf 8389369941) (lf 8389369941)) (lf 3162451)) (node (node (lf 82209907429036952849072136) (lf 1008919573745631310) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 120952453464076) (lf 16980091067) (lf 16980091067)) (node (lf 1957999) (lf 8707854102468317904964) (lf 1957999) (lf 1957999)) (lf 105564055535656)) (node (node (lf 1319067) (lf 860278799299035172) (lf 1319067) (lf 1319067)) (node (lf 7315529803) (lf 6936804515414115024916) (lf 7315529803) (lf 7315529803)) (lf 16846315707) (lf 1135020366734786638)) (node (node (lf 1400875) (lf 909834889686761540) (lf 1400875) (lf 1400875)) (node (lf 5704933445) (lf 7674755351953225105444) (lf 5704933445) (lf 5704933445)) (lf 3285391) (lf 1134986279256981520))) (node (node (node (lf 13355786375) (lf 105560632983604) (lf 13355786375) (lf 13355786375)) (node (lf 30239992635415) (lf 8707691939896383438856) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 9002920932959310135346) (lf 1843423) (lf 1843423)) (lf 3514795)) (node (node (lf 14161191059) (lf 1004406080123928584) (lf 14161191059) (lf 14161191059)) (node (lf 96716463925156082222497824) (lf 891816085010481164) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 7852679219) (lf 981880387217866798)) (node (node (lf 532513) (lf 1004403883113906214) (lf 532513) (lf 532513)) (node (lf 7315431437) (lf 7453367392674450538516) (lf 7315431437) (lf 7315431437)) (lf 141304224719069) (lf 138549404860528)) (node (node (lf 15839084708) (lf 1004418179181199434) (lf 15839084708) (lf 15839084708)) (node (lf 134705007206611) (lf 8707691956389057855526) (lf 134705007206611) (lf 134705007206611)) (lf 3277077) (lf 954863182198259752))) (node (node (node (lf 5033271307) (lf 1135026961187029044) (lf 5033271307) (lf 5033271307)) (node (lf 3825655861) (lf 8707854069482969071624) (lf 3825655861) (lf 3825655861)) (node (lf 942183) (lf 8707773031077955321912) (lf 942183) (lf 942183)) (lf 3449251)) (node (node (lf 12282159239) (lf 122607894986764) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 1062960569982205964) (lf 1728707) (lf 1728707)) (lf 13724936101522781667380) (lf 138551552344116)) (node (node (lf 1351843) (lf 129755190755376) (lf 1351843) (lf 1351843)) (node (lf 1712209) (lf 7674593222366639472676) (lf 1712209) (lf 1712209)) (lf 974959) (lf 8264925050528321617936)) (node (node (lf 8781505959233624260750) (lf 74770012012552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951382) (lf 846777889042399280) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3359023) (lf 1008922871206674472)))) (node (node (node (node (lf 1335435) (lf 7600923345159537033262) (lf 1335435) (lf 1335435)) (node (lf 837769598262853778) (lf 738665108900970504) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675162) (lf 990902974870536240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260741)) (node (node (lf 13892706443) (lf 963875880890449984) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029098) (lf 801731996492808204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906726091) (lf 8707755023276515573828) (lf 15906726091) (lf 15906726091)) (lf 963859940119330832)) (node (node (lf 14832607393) (lf 1004400583371014164) (lf 14832607393) (lf 14832607393)) (node (lf 1712265) (lf 828743699055116308) (lf 1712265) (lf 1712265)) (lf 17248985273) (lf 981891934036115520)) (node (node (lf 95668720124038) (lf 1098983324787834936) (lf 95668720124038) (lf 95668720124038)) (node (lf 120410953392339) (lf 7748461263454904713252) (lf 120410953392339) (lf 120410953392339)) (lf 8657969249) (lf 927820695592353808))) (node (node (node (lf 11074084997) (lf 1135002771931398190) (lf 11074084997) (lf 11074084997)) (node (lf 33538930286613) (lf 882780298319101960) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103053766869) (lf 7674692309255023198258) (lf 139103053766869) (lf 139103053766869)) (lf 3277145)) (node (node (lf 114358941237384) (lf 1008922872280514644) (lf 114358941237384) (lf 114358941237384)) (node (lf 16980123837) (lf 891810587452260364) (lf 16980123837) (lf 16980123837)) (node (lf 16040943823) (lf 8707854103567829532742) (lf 16040943823) (lf 16040943823)) (lf 123156241842216)) (node (node (lf 1826977) (lf 1004403882979688484) (lf 1826977) (lf 1826977)) (node (lf 5033730061) (lf 7748461254658811691028) (lf 5033730061) (lf 5033730061)) (lf 2072701) (lf 116561319690324)) (node (node (lf 10994736881380117200906) (lf 945863686705791044) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135158341) (lf 8707800041680603316260) (lf 64327135158341) (lf 64327135158341)) (lf 3383707) (lf 954858784151683112))) (node (node (node (lf 13356032135) (lf 113257214492724) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957911) (lf 7453367386077380771848) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 8117414170323392626744) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 1004418174752014344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557171361) (lf 891820483057057804) (lf 106115557171361) (lf 106115557171361)) (lf 16443662547) (lf 107214061568046)) (node (node (lf 6510092321) (lf 1004403883382341674) (lf 6510092321) (lf 6510092321)) (node (lf 44535523139655) (lf 8707745989688981749780) (lf 44535523139655) (lf 44535523139655)) (lf 139104664527037) (lf 837748699420753936)) (node (node (lf 26941189349415) (lf 1099000918181838922) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007206597) (lf 9002947947960004640806) (lf 134705007206597) (lf 134705007206597)) (lf 3490079) (lf 102262098051112))) (node (node (node (lf 11476885643) (lf 7822284278442500816950) (lf 11476885643) (lf 11476885643)) (node (lf 35737953542185) (lf 801722100888010764) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925283) (lf 9002956965054864048184) (lf 1925283) (lf 1925283)) (lf 3391869)) (node (node (lf 3825377289) (lf 122608700391436) (lf 3825377289) (lf 3825377289)) (node (lf 116561454579844) (lf 1062964968028782604) (lf 116561454579844) (lf 116561454579844)) (lf 16980549875) (lf 963877534855512118)) (node (node (lf 1351717) (lf 1004406082942500914) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 828752495148138532) (lf 62128917192783) (lf 62128917192783)) (lf 2105583) (lf 864770297587728400)) (node (node (lf 35737416622097) (lf 909801896485683208) (lf 35737416622097) (lf 35737416622097)) (node (lf 712789) (lf 1062950674377408560) (lf 712789) (lf 712789)) (lf 3195187) (lf 117655261069352))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123152819290152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695639569) (lf 6124985639985762959368) (lf 62125695639569) (lf 62125695639569)) (node (lf 51133398278219) (lf 1062952873400696880) (lf 51133398278219) (lf 51133398278219)) (lf 3440955)) (node (node (lf 1206973497100812292) (lf 864793390553235514) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12886417590) (lf 1062930883167813644) (lf 12886417590) (lf 12886417590)) (node (lf 7315693637) (lf 7674728343549600366652) (lf 7315693637) (lf 7315693637)) (lf 3506559)) (node (node (lf 1269787) (lf 120959097602060) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 6567779561946705330196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7986667575) (lf 878307492936286266)) (node (node (lf 11074289796) (lf 990896933328093234) (lf 11074289796) (lf 11074289796)) (node (lf 7583965201) (lf 1062939679261065252) (lf 7583965201) (lf 7583965201)) (lf 2056415) (lf 1134986279256490000))) (node (node (node (lf 872488965) (lf 864786793483468846) (lf 872488965) (lf 872488965)) (node (lf 33538930286643) (lf 9002749773083725561864) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510321755) (lf 1062963868517138480) (lf 6510321755) (lf 6510321755)) (lf 3293511)) (node (node (lf 1187857) (lf 9298167925027583557696) (lf 1187857) (lf 1187857)) (node (lf 35738222026805) (lf 97859890708492) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846250155) (lf 9002920942854914785348) (lf 16846250155) (lf 16846250155)) (lf 89619862257680)) (node (node (lf 120958896832666) (lf 1004411578487455764) (lf 120958896832666) (lf 120958896832666)) (node (lf 1053962173398212802) (lf 1062930883168043028) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8389615675) (lf 1135012670153392192)) (node (node (lf 31339370061863) (lf 1004413780195098684) (lf 31339370061863) (lf 31339370061863)) (node (lf 8929206034056162730178) (lf 7674692301558441803812) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 17249050817) (lf 8265105194513416765456))) (node (node (node (lf 882795696851320965) (lf 864793387331960884) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 33538661720085) (lf 6936777487219280986120) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980386013) (lf 7674728338052042227762) (lf 16980386013) (lf 16980386013)) (lf 3490139)) (node (node (lf 3422724115) (lf 122604673400840) (lf 3422724115) (lf 3422724115)) (node (lf 516143) (lf 909828284765110284) (lf 516143) (lf 516143)) (node (lf 13577380161132323242032) (lf 8707854109065387671632) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 95668450787374)) (node (node (lf 1237135) (lf 1004417077119418404) (lf 1237135) (lf 1237135)) (node (lf 7315529797) (lf 7305757411287486660628) (lf 7315529797) (lf 7315529797)) (lf 114852675792889672658419804) (lf 117660831318102)) (node (node (lf 8633913991695749628042) (lf 1098986074036666436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241820693) (lf 882796790993518630) (lf 6241820693) (lf 6241820693)) (lf 3178765) (lf 105557411659816))) (node (node (node (lf 9740061023700435124228) (lf 1135023662652096564) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653869361651925158) (lf 9002893888271801679880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 7748515317645549535288) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506545)) (node (node (lf 14295408773) (lf 105014366601228) (lf 14295408773) (lf 14295408773)) (node (lf 565315) (lf 1062957271447273484) (lf 565315) (lf 565315)) (lf 16846315699) (lf 116561319460916)) (node (node (lf 15100813457) (lf 122607894986800) (lf 15100813457) (lf 15100813457)) (node (lf 114912858300559) (lf 9002956945263654748180) (lf 114912858300559) (lf 114912858300559)) (lf 9445872513900345000124) (lf 1008885487810969616)) (node (node (lf 131403384971431) (lf 1099000918718709842) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364884) (lf 828760191729549360) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326245) (lf 105560632983592)))) (node (node (node (node (lf 1335429) (lf 837765192095268910) (lf 1335429) (lf 1335429)) (node (lf 32439284441139) (lf 6936642379230459625480) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 990899676335603760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440961)) (node (node (lf 5301739535) (lf 9298086860234290741312) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124558541550665770) (lf 828752495148040204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6778560549) (lf 7453376421863937851452) (lf 6778560549) (lf 6778560549)) (lf 89619861766160)) (node (node (lf 1532059) (lf 134153237331980) (lf 1532059) (lf 1532059)) (node (lf 14027382981) (lf 7305649324896429572116) (lf 14027382981) (lf 14027382981)) (lf 16577880279) (lf 927847087293972544)) (node (node (lf 56628540203047) (lf 1004406083345154104) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085573265) (lf 7231925407792333471780) (lf 123709085573265) (lf 123709085573265)) (lf 2023615) (lf 7822284257551779889168))) (node (node (node (lf 1409392645) (lf 927837188266770478) (lf 1409392645) (lf 1409392645)) (node (lf 33538661834789) (lf 7674593206973476683784) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510321749) (lf 1062970465587003440) (lf 6510321749) (lf 6510321749)) (lf 3408207)) (node (node (lf 44533509398537) (lf 954876378217087054) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953559227) (lf 111055640854540) (lf 12953559227) (lf 12953559227)) (node (lf 8389533805) (lf 8117513256112264724548) (lf 8389533805) (lf 8389533805)) (lf 107214061027368)) (node (node (lf 221199) (lf 1062954525352886292) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 7231925398996240449556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980599003) (lf 981897979403911246)) (node (node (lf 26940786647049) (lf 1099000917242314812) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206034056095482002) (lf 7674728330355460833316) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3162371) (lf 9298140877041540218896))) (node (node (node (lf 9597689991) (lf 954868679756480564) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 9002812823478508863496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778331) (lf 7453376416366379712562) (lf 778331) (lf 778331)) (lf 3440993)) (node (node (lf 10134659219) (lf 105012487651336) (lf 10134659219) (lf 10134659219)) (node (lf 1564847) (lf 1062950674377408524) (lf 1564847) (lf 1564847)) (lf 13577380161132188794928) (lf 878307492130979886)) (node (node (lf 8191210140627507527822) (lf 105014500917286) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315529741) (lf 8707709960891962720276) (lf 7315529741) (lf 7315529741)) (lf 139105067245789) (lf 123156241973344)) (node (node (lf 15906349221) (lf 1099000917913403462) (lf 15906349221) (lf 15906349221)) (node (lf 64327672045637) (lf 7231925408891845099558) (lf 64327672045637) (lf 64327672045637)) (lf 3457297) (lf 7516618792))) (node (node (node (lf 1138699) (lf 1135024762163740724) (lf 1138699) (lf 1138699)) (node (lf 1515577) (lf 8707800026287440527368) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 8707755016679445807160) (lf 876645) (lf 876645)) (lf 3309941)) (node (node (lf 5838921751) (lf 105015306240012) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 936859778536783884) (lf 1614019) (lf 1614019)) (lf 68727329169461) (lf 123158389325876)) (node (node (lf 319523) (lf 114362027737136) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 747687701318516772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1056891) (lf 6715398548333900709904)) (node (node (lf 1071961176664260774) (lf 1099008066416705644) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7986667591) (lf 936846584397054000) (lf 7986667591) (lf 7986667591)) (lf 3162411) (lf 113257214492712)))) (node (node (node (node (lf 1335431) (lf 1135002771930906670) (lf 1335431) (lf 1335431)) (node (lf 92487031319405306755432466) (lf 8707529810309797806088) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733373595) (lf 1062958370958917680) (lf 121510733373595) (lf 121510733373595)) (lf 3547567)) (node (node (lf 11745239183) (lf 9298113881832055013440) (lf 11745239183) (lf 11745239183)) (node (lf 138001394393259) (lf 945846087204503564) (lf 138001394393259) (lf 138001394393259)) (node (lf 7181262891) (lf 9002947960054632546364) (lf 7181262891) (lf 7181262891)) (lf 878307490117713936)) (node (node (lf 12684845205) (lf 1004393986301149204) (lf 12684845205) (lf 12684845205)) (node (lf 1630345) (lf 8707610881700160389140) (lf 1630345) (lf 1630345)) (lf 16577896633) (lf 963875884313002048)) (node (node (lf 100617059360903) (lf 1004418177973239864) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222141603906) (lf 7231952429390097743908) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8658067569) (lf 9298023783451228373008))) (node (node (node (lf 4630683653) (lf 954858786031042606) (lf 4630683653) (lf 4630683653)) (node (lf 64324987412517) (lf 8707628889501600137224) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709890978005) (lf 7231952437086679138354) (lf 123709890978005) (lf 123709890978005)) (lf 3277139)) (node (node (lf 82209907429036952849055752) (lf 8265105231896812109908) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091067) (lf 129749620228108) (lf 16980091067) (lf 16980091067)) (node (lf 7584211023) (lf 9003002007648207601732) (lf 7584211023) (lf 7584211023)) (lf 107215269134376)) (node (node (lf 1319063) (lf 1004393987374891044) (lf 1319063) (lf 1319063)) (node (lf 5436432397) (lf 7231952420594004721684) (lf 5436432397) (lf 5436432397)) (lf 16846250203) (lf 963886881576763476)) (node (node (lf 32438747488267) (lf 1004413780731969604) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852433491) (lf 7748542328248197529636) (lf 7852433491) (lf 7852433491)) (lf 3293443) (lf 95661001654312))) (node (node (node (lf 11208351879) (lf 1135012667535654964) (lf 11208351879) (lf 11208351879)) (node (lf 65424633258023) (lf 9002839845076273135624) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 8117504239017405317170) (lf 1827035) (lf 1827035)) (lf 3539297)) (node (node (lf 12013723795) (lf 882810539452432392) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268288241696) (lf 909830483788398604) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7718199347) (lf 1008901984982138926)) (node (node (lf 794657) (lf 1004406082137194534) (lf 794657) (lf 794657)) (node (lf 7315628045) (lf 7674728321559367811092) (lf 7315628045) (lf 7315628045)) (lf 141304224653533) (lf 783705503087001616)) (node (node (lf 15839232170) (lf 990902981514461258) (lf 15839232170) (lf 15839232170)) (node (lf 121510330785941) (lf 7453367402570055188518) (lf 121510330785941) (lf 121510330785941)) (lf 3326229) (lf 100063074762792))) (node (node (node (lf 5033517067) (lf 123152819290164) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558569) (lf 9003074032256896827400) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 8117504242315940200504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3187075)) (node (node (lf 14429642887) (lf 105015977410572) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 1098989367538040844) (lf 1613893) (lf 1613893)) (lf 13724904574675183108148) (lf 864791194952532022)) (node (node (lf 1368227) (lf 134153237332016) (lf 1368227) (lf 1368227)) (node (lf 6510223439) (lf 8707610890496253411364) (lf 6510223439) (lf 6510223439)) (lf 115457138689183988937637950) (lf 783705507516235792)) (node (node (lf 35737416622121) (lf 801715503818178568) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553853078) (lf 882806686598234160) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3506479) (lf 116555749425192)))) (node (node (node (node (lf 1335443) (lf 7822284274044454305838) (lf 1335443) (lf 1335443)) (node (lf 1089973376620322978) (lf 6567779555349635563528) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029609626) (lf 1062960569982206000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293509)) (node (node (lf 11745222791) (lf 9298122889031309770816) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150620029082) (lf 828753594659684364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906726059) (lf 7674755369545411149892) (lf 15906726059) (lf 15906726059)) (lf 963877532305375248)) (node (node (lf 14832607381) (lf 1004403881905946644) (lf 14832607381) (lf 14832607381)) (node (lf 114362498449544) (lf 846758097833033748) (lf 114362498449544) (lf 114362498449544)) (lf 2007225) (lf 1008911880586788928)) (node (node (lf 100066766635142) (lf 1099000916973879352) (lf 100066766635142) (lf 100066766635142)) (node (lf 133605092925651) (lf 8117396144929766834212) (lf 133605092925651) (lf 133605092925651)) (lf 8657969217) (lf 7896161305839299887120))) (node (node (node (lf 13221568645) (lf 864791188308672564) (lf 13221568645) (lf 13221568645)) (node (lf 64325524332597) (lf 936823494652854280) (lf 64325524332597) (lf 64325524332597)) (node (lf 14832853205) (lf 8117414167024857743410) (lf 14832853205) (lf 14832853205)) (lf 3293529)) (node (node (lf 114359947894926) (lf 1135023662652325972) (lf 114359947894926) (lf 114359947894926)) (node (lf 2072765) (lf 945853783786012684) (lf 2072765) (lf 2072765)) (node (lf 16040943791) (lf 8707800062571324244042) (lf 16040943791) (lf 16040943791)) (lf 123158389325864)) (node (node (lf 1269911) (lf 1004406082002976804) (lf 1269911) (lf 1269911)) (node (lf 7315628107) (lf 8117396136133673811988) (lf 7315628107) (lf 7315628107)) (lf 68727732019293) (lf 1135023667417153620)) (node (node (lf 12550791339) (lf 1004418178778546244) (lf 12550791339) (lf 12550791339)) (node (lf 46734814781461) (lf 9002947946860493013028) (lf 46734814781461) (lf 46734814781461)) (lf 3211529) (lf 1008901980485435432))) (node (node (node (lf 1140924423) (lf 963886874261880884) (lf 1140924423) (lf 1140924423)) (node (lf 101717107859607) (lf 7674728314962298044424) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321745) (lf 9002857885863061717048) (lf 6510321745) (lf 6510321745)) (lf 3375473)) (node (node (lf 1220629) (lf 1062954524547579912) (lf 1220629) (lf 1220629)) (node (lf 869299194305118368) (lf 909834881834975244) (lf 869299194305118368) (lf 869299194305118368)) (lf 16443662515) (lf 1135002774548742190)) (node (node (lf 1319057) (lf 1004406082405629994) (lf 1319057) (lf 1319057)) (node (lf 100949364644900102929465358) (lf 9002893894868871446548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664395965) (lf 864770297587630096)) (node (node (lf 61026049810471) (lf 1004418179583852624) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330671253) (lf 936842186350526506) (lf 121510330671253) (lf 121510330671253)) (lf 3178789) (lf 927847081589604392))) (node (node (node (lf 13624369291) (lf 8043645207327418089526) (lf 13624369291) (lf 13624369291)) (node (lf 4362543157) (lf 828743699054886924) (lf 4362543157) (lf 4362543157)) (node (lf 1990851) (lf 8707854095871248138296) (lf 1990851) (lf 1990851)) (lf 3416479)) (node (node (lf 172041) (lf 111063492804620) (lf 172041) (lf 172041)) (node (lf 1630279) (lf 1062970465587003404) (lf 1630279) (lf 1630279)) (lf 16443662549) (lf 1008906383028650038)) (node (node (lf 10773132748219717271556) (lf 882810542271004722) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 53331750412305) (lf 846766893926055972) (lf 53331750412305) (lf 53331750412305)) (lf 2105567) (lf 927820693310439440)) (node (node (lf 62126769446959) (lf 990866690986311688) (lf 62126769446959) (lf 62126769446959)) (node (lf 794711) (lf 1098979471933243440) (lf 794711) (lf 794711)) (lf 3424565) (lf 1135024762163740712))))) (node (node (node (node (node (lf 1106053) (lf 1135030259721961512) (lf 1106053) (lf 1106053)) (node (lf 62126769446929) (lf 666607514862911496) (lf 62126769446929) (lf 62126769446929)) (node (lf 67626206978123) (lf 1098981670956531760) (lf 67626206978123) (lf 67626206978123)) (lf 3350935)) (node (node (lf 1171471) (lf 8043708263219759530048) (lf 1171471) (lf 1171471)) (node (lf 33539064487979) (lf 1098959680723648524) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 7748515319844572790844) (lf 7315693605) (lf 7315693605)) (lf 89619861667856)) (node (node (lf 6107389979) (lf 122610311200780) (lf 6107389979) (lf 6107389979)) (node (lf 14430101703) (lf 6789140490831622602772) (lf 14430101703) (lf 14430101703)) (lf 2023667) (lf 927843788759089210)) (node (node (lf 1368103) (lf 1062954527366152242) (lf 1368103) (lf 1368103)) (node (lf 62128917192721) (lf 1098968476816900132) (lf 62128917192721) (lf 62128917192721)) (lf 2056383) (lf 7084369458605781860368))) (node (node (node (lf 1409359877) (lf 9298023799943902789678) (lf 1409359877) (lf 1409359877)) (node (lf 31339638579237) (lf 747672308155727880) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057755) (lf 1098992666072973360) (lf 68725987057755) (lf 68725987057755)) (lf 3342663)) (node (node (lf 26939175837705) (lf 1135012667536048192) (lf 26939175837705) (lf 26939175837705)) (node (lf 68723839311931) (lf 101158828245004) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772246187) (lf 8117504248913009967172) (lf 15772246187) (lf 15772246187)) (lf 107212048302096)) (node (node (lf 120958896783508) (lf 1004413777510744084) (lf 120958896783508) (lf 120958896783508)) (node (lf 981897982089117834) (lf 1098959680723877908) (lf 981897982089117834) (lf 981897982089117834)) (lf 8255135803) (lf 1135014321366990912)) (node (node (lf 26940786663433) (lf 1004417078730031164) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 8117414159328276348964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2105569) (lf 963849492611383312))) (node (node (node (lf 2617319431) (lf 954865381221548084) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299813) (lf 7231925392399170682888) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980353237) (lf 7748515314347014651954) (lf 16980353237) (lf 16980353237)) (lf 3318163)) (node (node (lf 5570207763) (lf 1004384089891045384) (lf 5570207763) (lf 5570207763)) (node (lf 1581247) (lf 936849882931986444) (lf 1581247) (lf 1581247)) (node (lf 13577312605488510795824) (lf 9003074071839315427408) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 819750800632234030)) (node (node (lf 1826967) (lf 1004418176631062564) (lf 1826967) (lf 1826967)) (node (lf 5436383245) (lf 7453331363877431509012) (lf 5436383245) (lf 5436383245)) (lf 114852675792889672658419772) (lf 1135024766928781398)) (node (node (lf 12684976293) (lf 1099000917779185732) (lf 12684976293) (lf 12684976293)) (node (lf 7852433477) (lf 936839987327270950) (lf 7852433477) (lf 7852433477)) (lf 3244301) (lf 116553870114856))) (node (node (node (lf 9731907719) (lf 981902372551442484) (lf 9731907719) (lf 9731907719)) (node (lf 9076653869361651925142) (lf 8707773004689676255240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9445746397716005126304) (lf 8117450199120411656248) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3539313)) (node (node (lf 116558232961156) (lf 122606552645644) (lf 116558232961156) (lf 116558232961156)) (node (lf 581699) (lf 1098986069003108364) (lf 581699) (lf 581699)) (lf 16309182643) (lf 117658683621428)) (node (node (lf 15101075617) (lf 107764957872176) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 8707854076080038838292) (lf 131405532717255) (lf 131405532717255)) (lf 9445872513899808129212) (lf 79172353720336)) (node (node (lf 131403384971407) (lf 1062970471157170268) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098995421161226388) (lf 846774590507466800) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162407) (lf 1135012667535654952)))) (node (node (node (node (lf 1597573) (lf 864786790262145070) (lf 1597573) (lf 1597573)) (node (lf 32439284424723) (lf 7231790284410349322248) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 1062957271447273520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473729)) (node (node (lf 5301985295) (lf 7896161332227578953792) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665754) (lf 882795691481792524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 7748542341442337062972) (lf 6912794663) (lf 6912794663)) (lf 819744752043212816)) (node (node (lf 1794203) (lf 134155384815628) (lf 1794203) (lf 1794203)) (node (lf 1630405) (lf 7674584206371291693076) (lf 1630405) (lf 1630405)) (lf 16577880247) (lf 927848738507571264)) (node (node (lf 88858040197222780681601030) (lf 1004410481391730744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101206673) (lf 7674647265562168016932) (lf 15101206673) (lf 15101206673)) (lf 1958111) (lf 7896071233846752313360))) (node (node (node (lf 2483134469) (lf 7896161322331974303790) (lf 2483134469) (lf 2483134469)) (node (lf 33538661834773) (lf 8707610875103090622472) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057749) (lf 1098999263142838320) (lf 68725987057749) (lf 68725987057749)) (lf 3457359)) (node (node (lf 82208726765350394861289480) (lf 8265105228598277226574) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12953559227) (lf 114354578391052) (lf 12953559227) (lf 12953559227)) (node (lf 16980484331) (lf 8707809066472044118084) (lf 16980484331) (lf 16980484331)) (lf 10939170856)) (node (node (lf 188431) (lf 1062972117538930708) (lf 188431) (lf 188431)) (node (lf 5436432453) (lf 7674647256766074994708) (lf 5436432453) (lf 5436432453)) (lf 16980598971) (lf 1008919577168183374)) (node (node (lf 31338833158153) (lf 891820491177246788) (lf 31338833158153) (lf 31338833158153)) (node (lf 1744981) (lf 8707745998485074772004) (lf 1744981) (lf 1744981)) (lf 3187075) (lf 1008885488885170192))) (node (node (node (lf 10134560903) (lf 981890277923356724) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 7231952413996934955016) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 9002902918560800620594) (lf 778327) (lf 778327)) (lf 3473761)) (node (node (lf 10403094675) (lf 1004400582565707784) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 1098979471933243404) (lf 1581121) (lf 1581121)) (lf 1990771) (lf 954858789453594670)) (node (node (lf 1318945) (lf 860285396503117862) (lf 1318945) (lf 1318945)) (node (lf 7315628101) (lf 9002857866071852417044) (lf 7315628101) (lf 7315628101)) (lf 139105067180253) (lf 123158389456992)) (node (node (lf 12617859236) (lf 936859785985917002) (lf 12617859236) (lf 12617859236)) (node (lf 64327135043605) (lf 7453286337776762372134) (lf 64327135043605) (lf 64327135043605)) (lf 3490065) (lf 138546787024936))) (node (node (node (lf 1812045835) (lf 1008926169741606964) (lf 1812045835) (lf 1812045835)) (node (lf 35737953558581) (lf 9002947931467330224136) (lf 35737953558581) (lf 35737953558581)) (node (lf 942181) (lf 7674755362948341383224) (lf 942181) (lf 942181)) (lf 3342709)) (node (node (lf 12282159251) (lf 122607492284428) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 945866977925742604) (lf 1630403) (lf 1630403)) (lf 13724936101522781798484) (lf 10939662388)) (node (node (lf 352291) (lf 122609640030256) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 6789149506826970382372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1056879) (lf 7084333429808762830864)) (node (node (lf 1071961176664260750) (lf 666607512983797768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951430) (lf 1062947375842476080) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195179) (lf 1135020364117164072)))) (node (node (node (node (lf 1597575) (lf 7084369475098456277038) (lf 1597575) (lf 1597575)) (node (lf 133603213631667) (lf 9002677715489687502856) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 1098987168514752560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178821)) (node (node (lf 13892722831) (lf 8043744292016778559552) (lf 13892722831) (lf 13892722831)) (node (lf 102816351084699) (lf 1062939679260966924) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040960235) (lf 9003002003250161090620) (lf 16040960235) (lf 16040960235)) (lf 927831143100301328)) (node (node (lf 14832607387) (lf 1004396185324437524) (lf 14832607387) (lf 14832607387)) (node (lf 1712325) (lf 8707628896098669903892) (lf 1712325) (lf 1712325)) (lf 2023609) (lf 963877535526600768)) (node (node (lf 819750800901554310) (lf 1062954527768805432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438002440724053245970) (lf 7305739405685070168100) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8658067553) (lf 7896134284241535614992))) (node (node (node (lf 4630814725) (lf 9298113871936450363438) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412501) (lf 801715503818473480) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103322218715) (lf 8117396152626348228658) (lf 139103322218715) (lf 139103322218715)) (lf 3293523)) (node (node (lf 87970662170760) (lf 963886876006727764) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581245) (lf 134148203610124) (lf 1581245) (lf 1581245)) (node (lf 7584210991) (lf 9003074065242245660740) (lf 7584210991) (lf 7584210991)) (lf 117658683621416)) (node (node (lf 1319055) (lf 105014366699556) (lf 1319055) (lf 1319055)) (node (lf 6241738821) (lf 7453313349478921994260) (lf 6241738821) (lf 6241738821)) (lf 16846250171) (lf 981901280086278228)) (node (node (lf 58827831894059) (lf 936856487451033668) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704933397) (lf 8707773020082839044132) (lf 5704933397) (lf 5704933397)) (lf 3326211) (lf 819750793317302312))) (node (node (node (lf 13355835527) (lf 963883575726948404) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407757334) (lf 7674692286165279014920) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 9002947954557074407474) (lf 1827031) (lf 1827031)) (lf 3162467)) (node (node (lf 12013756563) (lf 1004410478170505224) (lf 12013756563) (lf 12013756563)) (node (lf 96718788228421268288176160) (lf 945859281344233484) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16577896691) (lf 1008913530592428078)) (node (node (lf 4362346513) (lf 1098983323579875366) (lf 4362346513) (lf 4362346513)) (node (lf 12249124504285802479684) (lf 7748515297854340235284) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 141304224653501) (lf 79168327188496)) (node (node (lf 15839232164) (lf 1004423676739420234) (lf 15839232164) (lf 15839232164)) (node (lf 117112149942421) (lf 7674728331454972461094) (lf 117112149942421) (lf 117112149942421)) (lf 3424537) (lf 1135007169977434152))) (node (node (node (lf 11476787339) (lf 1135030259721961524) (lf 11476787339) (lf 11476787339)) (node (lf 4362543159) (lf 738671705165299724) (lf 4362543159) (lf 4362543159)) (node (lf 1990891) (lf 8707800052675719594040) (lf 1990891) (lf 1990891)) (lf 3219847)) (node (node (lf 14429905047) (lf 122608163454988) (lf 14429905047) (lf 14429905047)) (node (lf 11953940565910645915652) (lf 990906273405468684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 112434676543674628493180980) (lf 927841589735833654)) (node (node (lf 1400995) (lf 134155384815664) (lf 1400995) (lf 1400995)) (node (lf 7583965263) (lf 765702099828031524) (lf 7583965263) (lf 7583965263)) (lf 2105595) (lf 9297942718657935556624)) (node (node (lf 26941189333009) (lf 828737101985054728) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798001593970114710) (lf 909828284765110320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244337) (lf 1135023662652096552)))) (node (node (node (node (lf 1597587) (lf 7896071250339426730030) (lf 1597587) (lf 1597587)) (node (lf 1089971177395601554) (lf 6789140484234552836104) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 1098989367538040880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342661)) (node (node (lf 13892706439) (lf 981890279399964736) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150619963546) (lf 882796790993436684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040943819) (lf 7748542345840383574084) (lf 16040943819) (lf 16040943819)) (lf 981874338628845584)) (node (node (lf 103364831690900) (lf 1004406080929234964) (lf 103364831690900) (lf 103364831690900)) (node (lf 1663051) (lf 882786895388868628) (lf 1663051) (lf 1663051)) (lf 2105529) (lf 1008913531800387648)) (node (node (lf 26940786663461) (lf 882810542942093372) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605361361107) (lf 8707691955289546227748) (lf 133605361361107) (lf 133605361361107)) (lf 8657838145) (lf 8265096187314162008080))) (node (node (node (lf 11074183301) (lf 954863182198259764) (lf 11074183301) (lf 11074183301)) (node (lf 31339638464533) (lf 1062924286098276360) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353243) (lf 9002857882564526833714) (lf 16980353243) (lf 16980353243)) (lf 3359067)) (node (node (lf 936836693155233928) (lf 1008923971792142422) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 532543) (lf 1098976173398310924) (lf 532543) (lf 532543)) (node (lf 16040714415) (lf 8707809069770579001418) (lf 16040714415) (lf 16040714415)) (lf 10939662376)) (node (node (lf 1269903) (lf 882810541331480612) (lf 1269903) (lf 1269903)) (node (lf 6241738765) (lf 8707691946493453205524) (lf 6241738765) (lf 6241738765)) (lf 68727329366109) (lf 981902379597906006)) (node (node (lf 11745452171) (lf 1004423676336767044) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158293) (lf 765703199339659302) (lf 64327135158293) (lf 64327135158293)) (lf 3227913) (lf 95665028186152))) (node (node (node (lf 22541129293831) (lf 981901273039798324) (lf 22541129293831) (lf 22541129293831)) (node (lf 100617327796375) (lf 7748515291257270468616) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095471648) (lf 7305793459875714990136) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3408241)) (node (node (lf 5704687637) (lf 1099000913752653832) (lf 5704687637) (lf 5704687637)) (node (lf 1153027620231151800) (lf 936856480001851404) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577880275) (lf 100066497314868)) (node (node (lf 1581217) (lf 882810541734133802) (lf 1581217) (lf 1581217)) (node (lf 100949364644900102929432590) (lf 8707773011286746021908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104127525053) (lf 927820693310341136)) (node (node (lf 91277957943850287122169870) (lf 1004423677142073424) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206549) (lf 1098971775351783466) (lf 134705007206549) (lf 134705007206549)) (lf 3195173) (lf 954868679756480552))) (node (node (node (lf 13624500363) (lf 864791191529979958) (lf 13624500363) (lf 13624500363)) (node (lf 3825639465) (lf 846758097832804364) (lf 3825639465) (lf 3825639465)) (node (lf 1990819) (lf 9003002001051137835064) (lf 1990819) (lf 1990819)) (lf 3441021)) (node (node (lf 466965) (lf 122609103093772) (lf 466965) (lf 466965)) (node (lf 12027736550504854511682) (lf 1099008059235991564) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16980549845) (lf 1008913531129298998)) (node (node (lf 10773348921001831055364) (lf 1004410480989077554) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62127843434513) (lf 882795691481890852) (lf 62127843434513) (lf 62127843434513)) (lf 2105535) (lf 954842291477315600)) (node (node (lf 62125695688721) (lf 1062924286097981448) (lf 62125695688721) (lf 62125695688721)) (node (lf 794709) (lf 882808885621522480) (lf 794709) (lf 794709)) (lf 3424567) (lf 1008926169741606952))))) (node (node (node (node (node (lf 1138821) (lf 138546787516456) (lf 1138821) (lf 1138821)) (node (lf 11216124826914795094032) (lf 6567707497755597504520) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133398212635) (lf 909834881834975280) (lf 51133398212635) (lf 51133398212635)) (lf 3375425)) (node (node (lf 1140973575) (lf 8265069192104676802624) (lf 1140973575) (lf 1140973575)) (node (lf 32439015923739) (lf 90163174998028) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 8707746011679214305340) (lf 7852564549) (lf 7852564549)) (lf 783715955024183312)) (node (node (lf 1269907) (lf 129755190755340) (lf 1269907) (lf 1269907)) (node (lf 14430036103) (lf 6936714443421567451156) (lf 14430036103) (lf 14430036103)) (lf 2023639) (lf 102265521045562)) (node (node (lf 30239724216359) (lf 1062972119552196658) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101206735) (lf 6789203550022498926628) (lf 15101206735) (lf 15101206735)) (lf 2023663) (lf 819734304535265296))) (node (node (node (lf 2483101701) (lf 7822347324439237607470) (lf 2483101701) (lf 2483101701)) (node (lf 31339638579221) (lf 6567788562548890320904) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241869909) (lf 1062964968028782640) (lf 6241869909) (lf 6241869909)) (lf 3391821)) (node (node (lf 44531361882121) (lf 7896161339924160348238) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723570860085) (lf 103358119936012) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224444023324234301610) (lf 8707800059272789360708) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1134996725959720976)) (node (node (lf 120958896832660) (lf 1004417076045676564) (lf 120958896832660) (lf 120958896832660)) (node (lf 1053955576127045770) (lf 6789203541226405904404) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980599027) (lf 954876383787122766)) (node (node (lf 31338833174537) (lf 1004418178241675324) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929188018558074372242) (lf 9002857874867945439268) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2105537) (lf 9298122862643030704144))) (node (node (node (lf 4764803079) (lf 102262098051124) (lf 4764803079) (lf 4764803079)) (node (lf 64325524299797) (lf 7674647250169005228040) (lf 64325524299797) (lf 64325524299797)) (node (lf 1135030266232520916) (lf 8117450195821876772914) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3375457)) (node (node (lf 5570256915) (lf 860277697908342792) (lf 5570256915) (lf 5570256915)) (node (lf 1564859) (lf 945857082320945164) (lf 1564859) (lf 1564859)) (node (lf 111225898279995991998988336) (lf 9003002015344788996178) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 837765199141748782)) (node (node (lf 1564815) (lf 990896932388569124) (lf 1564815) (lf 1564815)) (node (lf 7315628113) (lf 7674692292762348781588) (lf 7315628113) (lf 7315628113)) (lf 114852675792889672658288700) (lf 1008926176385433690)) (node (node (lf 15906201765) (lf 1004413780866187334) (lf 15906201765) (lf 15906201765)) (node (lf 5704818709) (lf 1062940778772693030) (lf 5704818709) (lf 5704818709)) (lf 3293453) (lf 117653515960360))) (node (node (node (lf 9731907717) (lf 1008923970718318644) (lf 9731907717) (lf 9731907717)) (node (lf 9076653869361651826838) (lf 7748569334452799012872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564843680) (lf 8707746009480191049784) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178869)) (node (node (lf 1237015) (lf 105014769303564) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 909835981346619404) (lf 614467) (lf 614467)) (lf 9224480056519836713138) (lf 117660831105076)) (node (node (lf 1335331) (lf 122608700391472) (lf 1335331) (lf 1335331)) (node (lf 8781650092566125297862) (lf 9003001981259928535060) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9335178535360133824700) (lf 1134986279256391696)) (node (node (lf 131403384938639) (lf 1062972122370768988) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653250196) (lf 882803388063301680) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3211559) (lf 954876376337989672)))) (node (node (node (node (lf 1138823) (lf 954858784151732270) (lf 1138823) (lf 1138823)) (node (lf 63225878470707) (lf 7674512142180183867400) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 1098986069003108400) (lf 121510733439179) (lf 121510733439179)) (lf 3506497)) (node (node (lf 9731956875) (lf 8265096213702441074752) (lf 9731956875) (lf 9731956875)) (node (lf 103916399648939) (lf 909817289648668684) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925227) (lf 8707773033276978577468) (lf 1925227) (lf 1925227)) (lf 837759150552727568)) (node (node (lf 12550627475) (lf 1004392886789505044) (lf 12550627475) (lf 12550627475)) (node (lf 1712327) (lf 9002749779680795328532) (lf 1712327) (lf 1712327)) (lf 16577650871) (lf 954870336271843392)) (node (node (lf 88859811120685952419553314) (lf 1004411580903374904) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 123159329751184) (lf 9002812838871671652388) (lf 123159329751184) (lf 123159329751184)) (lf 1958079) (lf 8265006115321614434320))) (node (node (node (lf 4630618117) (lf 8043735274921919152174) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299827) (lf 9002758780282980319240) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389402717) (lf 1099008059235991600) (lf 8389402717) (lf 8389402717)) (lf 3490127)) (node (node (lf 82209907429036952849072140) (lf 963883577471844430) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548475) (lf 115454224236556) (lf 1548475) (lf 1548475)) (node (lf 16913375466) (lf 9002956971651933814852) (lf 16913375466) (lf 16913375466)) (lf 100066497314856)) (node (node (lf 86441664369572614215221262) (lf 1099000914557960212) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241787979) (lf 9002812830075578630164) (lf 6241787979) (lf 6241787979)) (lf 16846315739) (lf 113260637323342)) (node (node (lf 31339370061833) (lf 1004411581708681284) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241820755) (lf 9002893903664964468772) (lf 6241820755) (lf 6241820755)) (lf 3260675) (lf 9298167898639304491024))) (node (node (node (lf 11208302727) (lf 1008911876090232884) (lf 11208302727) (lf 11208302727)) (node (lf 31339772796967) (lf 7674674271766769500168) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 7748542335944778924082) (lf 778319) (lf 778319)) (lf 3490145)) (node (node (lf 12013707411) (lf 1004403881100640264) (lf 12013707411) (lf 12013707411)) (node (lf 35738222010417) (lf 882808885621522444) (lf 35738222010417) (lf 35738222010417)) (lf 7852679251) (lf 963877534318641198)) (node (node (lf 270353) (lf 860288695038050342) (lf 270353) (lf 270353)) (node (lf 6241689613) (lf 7305793440084505690132) (lf 6241689613) (lf 6241689613)) (lf 139105067180221) (lf 1135030264486920288)) (node (node (lf 129754989936804) (lf 1004417079669555274) (lf 129754989936804) (lf 129754989936804)) (node (lf 121510330785989) (lf 7674674288259443916838) (lf 121510330785989) (lf 121510330785989)) (lf 3178773) (lf 864791188308672552))) (node (node (node (lf 2885787659) (lf 119854284357684) (lf 2885787659) (lf 2885787659)) (node (lf 31339772813353) (lf 9002956938666584981512) (lf 31339772813353) (lf 31339772813353)) (node (lf 876647) (lf 8117477220718175928376) (lf 876647) (lf 876647)) (lf 3252619)) (node (node (lf 14429642899) (lf 105015708942348) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 990902974870536204) (lf 1663171) (lf 1663171)) (lf 13724936101522781798452) (lf 138549404860468)) (node (node (lf 417827) (lf 120959097602096) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 7231871364596804927524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1007727) (lf 7822203192758487072784)) (node (node (lf 1071961176664227982) (lf 738665108095467528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917328870719638) (lf 1098976173398310960) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309867) (lf 963886874261880872)))) (node (node (node (node (lf 1204363) (lf 819750797209681966) (lf 1204363) (lf 1204363)) (node (lf 133603213598867) (lf 6125057697579801018376) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191345281055680184474) (lf 936859778536783920) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195205)) (node (node (lf 11745222795) (lf 8265105220901695832128) (lf 11745222795) (lf 11745222795)) (node (lf 7010609527555859234970) (lf 1098968476816801804) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16846266603) (lf 7453376426261984362564) (lf 16846266603) (lf 16846266603)) (lf 954852740864573456)) (node (node (lf 12684894357) (lf 122605479002132) (lf 12684894357) (lf 12684894357)) (node (lf 1613961) (lf 801722100888240148) (lf 1613961) (lf 1613961)) (lf 2105589) (lf 981890282822516800)) (node (node (lf 100067236438178) (lf 1062972119954849848) (lf 100067236438178) (lf 100067236438178)) (node (lf 102158438020455122562727954) (lf 7674674287159932289060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8658067521) (lf 8265069165716397735952))) (node (node (node (lf 10000343173) (lf 1008901981559586862) (lf 10000343173) (lf 10000343173)) (node (lf 33538930286629) (lf 828737101985349640) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101305051) (lf 9002839868166017318962) (lf 15101305051) (lf 15101305051)) (lf 3342675)) (node (node (lf 936836693155233928) (lf 981901274516242516) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16980123837) (lf 828760191729549324) (lf 16980123837) (lf 16980123837)) (node (lf 7449731119) (lf 8707773038774536716358) (lf 7449731119) (lf 7449731119)) (lf 117660831105064)) (node (node (lf 1564833) (lf 1004400584444756004) (lf 1564833) (lf 1564833)) (node (lf 7315480645) (lf 7674674278363839266836) (lf 7315480645) (lf 7315480645)) (lf 16846119099) (lf 1008922877850550356)) (node (node (lf 10994736874783047434250) (lf 1004417079266902084) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995625029) (lf 8117504231320823922724) (lf 51132995625029) (lf 51132995625029)) (lf 3482023) (lf 864786790262095912))) (node (node (node (lf 11208417415) (lf 1008919572671742004) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957927) (lf 8707709954294892953608) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 9003074055346641010738) (lf 1827023) (lf 1827023)) (lf 3342691)) (node (node (lf 14161436819) (lf 1004413776705437704) (lf 14161436819) (lf 14161436819)) (node (lf 96718788228421268019740704) (lf 1062952873400696844) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16846332147) (lf 95668451278894)) (node (node (lf 6509830161) (lf 1099000915765919782) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 8117450179329202356244) (lf 1695823) (lf 1695823)) (lf 139104664527069) (lf 819734300642836496)) (node (node (lf 1433647) (lf 1062960575552520266) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 7674755353052736733222) (lf 134704470319253) (lf 134704470319253)) (lf 3359007) (lf 864793387331960872))) (node (node (node (lf 13624270987) (lf 138546787516468) (lf 13624270987) (lf 13624270987)) (node (lf 3825655849) (lf 81367081844748) (lf 3825655849) (lf 3825655849)) (node (lf 1925315) (lf 9002947957855609290808) (lf 1925315) (lf 1925315)) (lf 3375485)) (node (node (lf 963870385950048390) (lf 107764957872140) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14295801989) (lf 1062963868517138444) (lf 14295801989) (lf 14295801989)) (lf 13724936101521842143284) (lf 963870386754863158)) (node (node (lf 1466531) (lf 1004403883919212594) (lf 1466531) (lf 1466531)) (node (lf 5436465169) (lf 801730896981262372) (lf 5436465169) (lf 5436465169)) (lf 2105591) (lf 837748699420852240)) (node (node (lf 62125695688745) (lf 882780298318807048) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510272597) (lf 936849882931986480) (lf 6510272597) (lf 6510272597)) (lf 3162419) (lf 1008923970718318632)))) (node (node (node (node (lf 7158066364012550996100) (lf 8043645202929371578414) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089973376418857106) (lf 7674584199774221926408) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810525) (lf 945870276460675120) (lf 1810525) (lf 1810525)) (lf 3162439)) (node (node (lf 13892968591) (lf 9298140903429819285568) (lf 13892968591) (lf 13892968591)) (node (lf 9224227823600260169882) (lf 936839987327189004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943787) (lf 8117477227315245695044) (lf 16040943787) (lf 16040943787)) (lf 1008895936393117712)) (node (node (lf 120957017735316) (lf 882810540257738772) (lf 120957017735316) (lf 120957017735316)) (node (lf 6107553867) (lf 909808493555744788) (lf 6107553867) (lf 6107553867)) (lf 140753999134904) (lf 105564055928896)) (node (node (lf 31338833174565) (lf 1004410481660166204) (lf 31338833174565) (lf 31338833174565)) (node (lf 133604958691475) (lf 9002839860469435924516) (lf 133604958691475) (lf 133604958691475)) (lf 2105597) (lf 954842293356625936))) (node (node (node (lf 13221666949) (lf 100063074762804) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864357) (lf 1098953083654111240) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103322218709) (lf 7305793456577180106802) (lf 139103322218709) (lf 139103322218709)) (lf 3391835)) (node (node (lf 114359947894920) (lf 1135030259722092640) (lf 114359947894920) (lf 114359947894920)) (node (lf 516155) (lf 882806686598234124) (lf 516155) (lf 516155)) (node (lf 131407344681134) (lf 8707854105766852788298) (lf 131407344681134) (lf 131407344681134)) (lf 13087146024)) (node (node (lf 1564827) (lf 1004410480049553444) (lf 1564827) (lf 1564827)) (node (lf 7315480589) (lf 9002839851673342902292) (lf 7315480589) (lf 7315480589)) (lf 68727329366077) (lf 1008923977362178134)) (node (node (lf 15772016811) (lf 1062957277017636932) (lf 15772016811) (lf 15772016811)) (node (lf 6241820741) (lf 801731996492890150) (lf 6241820741) (lf 6241820741)) (lf 3293449) (lf 100059182432296))) (node (node (node (lf 1140924421) (lf 1008922871206674484) (lf 1140924421) (lf 1140924421)) (node (lf 135801968320663) (lf 8117450172732132589576) (lf 135801968320663) (lf 135801968320663)) (node (lf 1153045214564942032) (lf 7453367412465659838520) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457393)) (node (node (lf 10182981059645083369476) (lf 105013292728332) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1153027620231151776) (lf 945863679390810124) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16577880243) (lf 102265520603188)) (node (node (lf 1843361) (lf 122607492284464) (lf 1843361) (lf 1843361)) (node (lf 114912858300615) (lf 8707800032884510294036) (lf 114912858300615) (lf 114912858300615)) (lf 9445872513900345131228) (lf 954842291477217296)) (node (node (lf 91277957943850287122137102) (lf 1062972121565462608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470204565) (lf 7231925411090868355114) (lf 134704470204565) (lf 134704470204565)) (lf 3260709) (lf 963875879145439272))) (node (node (node (lf 909820593553129611) (lf 9298023804341949300790) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4362543145) (lf 882786895388639244) (lf 4362543145) (lf 4362543145)) (node (lf 133056612024482) (lf 7305793462074738245692) (lf 133056612024482) (lf 133056612024482)) (lf 3359103)) (node (node (lf 466953) (lf 122609505796108) (lf 466953) (lf 466953)) (node (lf 12027664488512300269574) (lf 6125057704176870785044) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 138554908754132) (lf 100066497790006)) (node (node (lf 88255274414891845003001860) (lf 1004413779524010034) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7584096337) (lf 936838887815643172) (lf 7584096337) (lf 7584096337)) (lf 2056439) (lf 1008885487811067920)) (node (node (lf 35737416572945) (lf 1098953083653816328) (lf 35737416572945) (lf 35737416572945)) (node (lf 189122443133012) (lf 909830483788398640) (lf 189122443133012) (lf 189122443133012)) (lf 3359035) (lf 119854284357672))))))
set_option maxRecDepth 524288 in
private def p19171 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19bc2e244738ce611ca2d5c6730b5518c633986308ae71a0c2b945d98cfe15ca239c65508e5175e32b8472825f176409745b58bae04ba001c5b5000516ce2d980028b5f16bc00145ab8b56000a674c169090233a26aec03f07b60be2146c2bf0519102e225840a86bb113c1ae439785d20e5a14cc2c705310b860b282e09a7705cc69d404185d6010267ec2c719f934fe1788d3e9a37055c68d4073892601ca690c1611a41185e272861699eb0afc67a4cef85ca33ba67dc45319f5333e21e8cce83d70b2c0f541f1859607c21b7c45706dd1056229841485f30bac17c432b85de0caa192c2ef06490c8e177832286d3115c1b4436788ae0d9a1b6c45706d9098e164826284cf0b241334269859209a21d1c2f107450a7e163829e852f0b1c14b419b82e6066a10cc177043108760bb821c87570bc41d543a585e20e920cac17303290fd622a83f487e711541f943f188aa0fc2130c2c904c109961648264844305dc110421b82ee086a10fc177043d070e0ba81c286130bb4184432785de0c9a194c2ef06510ea617883a887db11541f643ef88aa0fba16ec2c505b9118e2288462883b114c20e441988a6106220bc453082d106e229841a88c31144230445f88a2117a232c45108c9352e1768d4a9a730bc469c418382e2060a15cc15d0571338622a8ce0824f05dc0934ce58592339266dc17319b5356e01f85f89a2b030c1088d1501bd175633885d49ab307a404d809300d1355e01982f48bfb19c42fe4d55821604726a9c4f305ea354630d866a9a9f057416f4d4d80a635240cc41e78b22079c0a54d4b80b20c226a4c09b012e007a17ac2e305e9351e1d983c9078a2d52296c52b087a158a1d3c2f1074d0a6629682989a8b013c01b806895e70cdc1a88af29a872d6c1da8cae874f13941d34d4185e20bac1f243a781ae0e9a14dc2c70535010602082f89a7f03441d44d3d802201a269dc04f033534e62298455074508460b782109a6f0bc406883a699fb14b414d461f85e20e9a2dfc6450b7d065e0b981968be3022416084b50b320e1467e84c90c3e17c20efc08903bd0a76163829c9a6b0b1c296829c9a67056c05d41ef859607ba16dc2c502ba0b6a698c1eb15df12ec23f42e18b520b8219dcaef06762b8419b8afa86772bbc19d833515c50cee19d8aef95e22bbc1a68ada815702ac51b80a7154902ae05480ab13e934be58c80fb146d34b62c9854683730cf419c8cb080e705b403981b88c37191430d41838082060a2e9c6050ba534ae1a6834f13f934a63268d278cc2197c2644d258b52059416f4d23896a0b0c0fe808903b919762c98521095610a42a484c70cf219ec32e4d21812602ea15cc2b91a3f168c16f4d1d8b2e0b4a68dc4490b320e1422e4d1982c20b7a68bc5eb0bb5345605f85ce9a2714a42cf859088cf16a42334d1181fe03ec5994d0f8a2a14742c845f780e606da05fc6730bed02e605f8135017133160b8803d03051db60fb82010ed9119e228816508cd2dbe0d581a516dd2f0e5be81a11785120e2418ca7090e3312241c481090632a2686c47f09f212ba30bc0d7075516ee2dd861680ab0bb402a809f0611342e12b85b89a131a042f84b1181f62c040d08b109a0f132430f86288a5314a4293847e9a0b2dfc5e281a1147506660b981988b7305cc2dc4cff98460cdc60b4af7858a169c14082e095d72bac6538cff19352bae5758339066e2bda575ccbb06a22baa681c4a1064e0c8c00c852f08fd340616282e099ff0cfc19b8adc99fb12d40c381de86d7115c04f836a99f714bc1ce8418994b3294653834f15ed32961a6835315b92bd657a8cc306a2329267bc44902b233dc22e8cf98c1e193e328864e99ef056416b4cf58a4a04141464cf389fa158a093c4e501ae0872092c1250262049a678c235079a030c06f4cef891a01241814675834217760be80630bba16ee33a85ba99db16b430a4ceb82d200b40c04ce9848a0602673c2450a7e13d2672c50f01ea0992671c48904920602670c50f01ea0fc22e8c0df0bbe19642e84cdf8a22145c2c84cdd88a2119a66cc2ef19b1336e12d805703353366252807d064d033606680cb02950dae25e836a83db0b2c0f6456988ae12f41b745678ace15d42b44ccd82ee333266ac45706d5188e32286228c3f1a0432d45ad8b5a187a319c171030517e61758cd48bd719cc2f545b18b6218ca2f3c5e70cea17e266bc6750bcd33561ef82f883d30b2c0f44cd38bce19d42f645e58ce61792059c15308920e04030845d016619342e5c6610b9503ce07780f3003d334607880ed003d0b7e16282de999f14ac08684188b7301640cd42d5857a0b522dbc4b506fe1664225808902ae1174323864d0b7216dc31e85cb0cbe1034057833f098d333606784db043931be6668c65067231ba666c33d069e317a638cccd18e20d4462f4ccd867e0ce46334c8186a232024f6c135027a048a0bec16902f91a9666689ed0d4a2e9c1128c3c999b333411d8223046e2e3a53aca75047608dc5c246a5845208fc5c446898d121c8434981fd0d951a2634486d903f21a925f2cb7b04662f924f6c9ed199b33341178245170d33365cf822b186d29d65bc824517f527b65c88c310466316a344c1fb040a1a22015c02b13da008c0138a7493db00ac500802d13d900ae012802b006227ba665c15905a5) (ReplayFast.packedGroup 6 0xc47188dc71c6605fc71ac19d12c938ce26783bd1c0138c612489549b8f08244aa4473858e0b246e341b5831606d423948c1918200a401188f69183234c01788c09c4b239c71288fa9c5f136430f4e2d87be0392715c06f00e2257471289b09b1b00d46c6817c8b7700a417a85bb00c538a6243823f138700d44e14e0783aa073424d81c28f7f381c3df4e27814a018a4e1cd8d02fd255616382c9138625544bd4e25858e0b2c711c4a500fa070a710c5ab0bb605fa404ce1b1011387e16382c912a938762d886208b6f041429285b68b6716cc2f04e1b85920b2c0cb4e1986be336270bcd8d0301385616382cb09360be400381c289df177c32a84ee9c270b1c1648e1181ae13941104e0f893212ba706c85103f220424aac4db0435253e00b80e4929b134c064839492230344072457d8afa162c28f480985920b144a78911129a25544044e0b8302380627989318caa177a488c91112620b241628e010592253c162880990761efc16588089c130b1c1648219129700243194911929e0b2416582c5122220ec3df8809929620224a7c2c9058a0a0c4a7403b80760be2701c4d91a7d253e70182c5129e381e13b82750f85381616482c50505380e70189111261380e4aa894d05920b14700c2251c0124464aa894d05920b146628911044e3806141894e929707cc4a54955858e0b2410d82191b8e136c00489110c66255412489309bff0aa42fb42bf857e148c2ec4d818b3605541028d8089c705d40b981ea87eb0e841fa44df89c6137a2a4c5230a9131de59b8c7704922e5a6e0c01f1a9237022dbc1fd0b6d369e0468da69bfb04ac2064dfb822214dc20c4df98b3e13f428f4df78b4a147a6fac4411be716946984d679ace0b5a6f8c595084a0bf26f7c2b505bd37b624582f49bd7169c6804de98a42338a64fc33b0372327c1a88cbe9bcf0e641f64de382a2378a6f2c15f088211826f1c2a90b2e09ec1694d938b2e14842148d929bc30b1c085814a9bbf042c14e4ddd897a027c1b64d519aa213b26edc117019937666e386a48c0318043044daf856636ba6b0c1591ac1375e0858cfc8213042c08441938136064c0f74dd587320fc26e1c4bd1b85374e0f48dd1828609a22d4c5a908c5373e15a8d24898319642604dcd8a4215226e5c233147d37262558ce299eb082c67a4dc7819e08626e2c0f507e5338e2ca8ce2882f0bc417784169b87027c0f74dc1837a07b26dfc39919c109be0c3826f1781358e1558d6299ef027c67b4dbd8b6617ba032c12513da048c05b803700ca041a6ddc5351b73070414e4da5858e36925b7c03716de01a26afc1591abd36de06780e499ff33fc6044d998c7e19226c6cd8d05e935de2d08d769b2f04d466e4d639b3206ec16f8131026a365a69ac5a11ac504260dd8d34820f041c084801e9b6b12d42cc8d2905f9347e0b08d1e9b6704340914db18c7e18aa6d7c10b1a6936b65588aa9066a2aaa6d5c339181936a618f8da7896e0d6a6d2c5310536137e26f859083bb12dc0ee4da39a361934262c659098936862bc81ee9b3f367c1a7833d180d367e60583391831367625181c29b3714d414e4d99837615d42bc829d027a35fa6cbcd7f0b020a726cac5971b270b542a48d918cae18221c5c38b1b1f02546994d8d8bc618722e4cd090b91362e292831f081936262d08d429b0f02341ae4d858a6e10726c1c385040a357a6a9c4b31aa5360616a8d67015d35fe0dd81ec9afb04142064d7b812634ca6bcc04f0331338e67182fc9aef057c22184649aeb057c66e4d7386e2119a6b8c10d083535be259835a9adb04f405b4d6b8a4210322b6c6630991132e2c383f2898b132c2b684c49ad3166c16a4d678b9a183a6b2c09303d9358e2218d309ac3167416a4d5f8b3a0b5467cccf905f9354e045835a9a9b0d0c55446658c2219926a1c38d02c63372698c15f08c5347625984c89a070bf4327866299ef12f40f64cf38b621862678c5210815339e19c8baa99c7152432b864885c30b141704ccb97f22fcc1a88aa4978705746804b6f809601340a54573825e15ca57ac00f00d11db62438d528d070c141f94681811602c233fc09703d100e601c86328cf7035c272821e83cf0b2c0f345b7884616da33cc2cb1a6119d601386748ce705cc6a646719a8e350a2f8c2030be119be5b78bc28cd312246734661857a33da32fcca515e906e619f81b883bf0b0c0ef465184061db22fbc2bd1a39124e24985f68c8b00c4671464385de340a309c03319e111762cf8cf282f705a40bd42d7857a0b5a0eec2c303b906de0b681b685fb112422e42e585ca0bf2181c2e5060509561608254831f05ac0c7419182d606420c6c16b03190a2e15f828a82ff05a40bf418182d20602109c16f0425113e15e8cca85a70af416942d1857a0b421cac2e907290bfe17282fe86030b94180439385d20e4a206c44b08190d6e227835a8813112c20446118c261842097c651025d18be328862e8c0b194432145cd8ca21732001c6050005178e30285e28b8318142e045b38c8a16ca31dc6450c75171e32285c68c6b191431a46598cc2197a316c6610c5917ee33885fa8caf19ec33c463f8cf618fa313c67b0c4d180633d86008bb31a042ec45b58d0216d231ec6810c7918a634086288bff1a042ff46558cb219a231cc6590c7117d633785f48b8b)) (q (ReplayFast.packedGroup 6 0x30c274bc1331d2d222626d8ea0910f05d40b881d089cf22241bf8375110d0e7e2c0858708f6139c1cf801e9d4712741934ea19d1e0f9274fc71d06e61c3274ec13d053d1bce64786f29d2b04cc74a481986f220621cec43b0739374e0ba817302ee374a74dc55909fd28ae51581ab16e13a6623a84be81e3099413180f103313a5e0a180bc9d2b050c05d439b87360fc272bc30507d9323e0b9817704c5321e33d8ce095af323c56b8c86873b0e7472b4e9385e20bb41f64e9181ea09a46708e8f82ee0bc4272847e899704cc2654e8d82ea05cc5694db1851e0862046cd8b1b62023267cc59d02a210bc67c8de29d1710f46b8482987020ddc41440a1802e00440504e8981ea09a2726ce4d17762c3411a8b8c9d0f056c7244e85827609a2741c59d19f2113a740c3fb116931c66388acb157e0cdc5614e7f870e119a73ec0f504cd371e6e385da8bcf12342f345cf82f2173c50a8231149501566a5805503d139ee42c878106f621ca3aec7650eba39e61bc87629cef09ec3e54e758fd60dcc4014bb580ae066a5d6c7e304ea1f4a50bc1af0346285a54acbad152a0ce45da4e738fe60ff4401488991420dcc4444cd380b206623ccc79906e61eb2026c04f009a09a20c8ccd303210c0e30a85ad060519fe1b08cd90cfd39c60a180b49cdf05846804e6d88820e3a735c095016939a61b08cd895a7024c0f444c189821932567cad3066e2b3a733ce6717520cfc5464e6786a20cdc5474e6586860d2c5464e6397560d445484ad786722b5a660c389097d04c6098813d01692bf665a8cc106722bf233fc4bf0cfe0c9a6e0c15b0239101e0ad80b482df05bc20344ed89c63702079c50b01e501ce4dc807289031204276418f805a063a6f4c4251bd139861e28e5a9b5300b40be408d811a36a26c5c1051b15360e0ab8d8292030eb448043f58a160fd2084c2b10211113e2ce844e9c070f5c7014ccf88a6333a72fc131027a02ea248c06f092206da72ec3c705e9396e24382f4860f103c19440f388fa11ec079801f060e0fca032c15b00c937162878dc49bdf05746f74e5988760e6472bc10d083139560af84609ca708f41208a229ca3125423f4e4f82b602440a54e4d9c9a08c41248c549c9b2d841198b2c80e701cc47b48cb901206840ce88ca9c97137c10f4e4988ae02540a5424b8416092a723c4a500fa10f41944d1f856e347a25cc4b908fd19862ce86608b5305942d44e4580f6104c1944e438846346a480c3b507920f1c4e28901137539061248235126d345e1f4894c8fcf080c058464588a2115c3f387f106f21fca249c1690c8a345c2494e3f851e07b271ec3750fd138ee1de84f2926324c40bf485b90be0fec42d4e399c72089411b89789c73262c11589769c6f095c10d4e3587a22402276c53d09d9030e0ec80c28ceb011433a4e1f806e34f407248f387a623ca709c4db07ba175a6d6c45108a60f646d68e1e8b5f156c27f440785ce384c06485ae880b101c20285729c6700fc17c4e138806384a718c4db1c4b033c10f4e2184ae33320dac48b0369387e09c81411ab60472704c3fd114d36b62ad84469b3f15ec09c861385be0a0a180c049091a0c022d7c5b10b5d174e2e986129b23114c22b807d094a0caa6b6c4db043d34e62298457064a001c17c4d27840a349a694c45508a6185a0eec08d03b9349e2cd84b302aa0df4503ca0705ad2c7e2cc83851a52346a503cd270c19247e6c8854691e7115422988f29203136469c48f381a20e9230bc2f10c2d239e229845711bf1264191485d8a6e044414e48459b3e36b22faca77163e0ce458e45e9826235b22f3c0490321173e2e78233046a28022e7ca070492286a06fc0df072e18c42e744158a5610520c7c243031d174624c8326876f05a432242e3894a0ca2063c2bb03a901b617480c700da16aa109c10d088d083e12b819a840f095c10e41b5806a0602061c191040e17d42f4407391d601cc1128e0511dd02fe245803502f901ce107807311e6046c48180bf1c4a0efc0da40bf9206161409f831d0836380c48083b710b901ce24580350302176c2f580bf018606240398e25077e0ec4481890109b2175c70b4073850a01cc47d83bf0762240c48084d9081e34fa108c24f11dd06ce01a8dec81870f5c1ee89011206134c064833504260a14712406b91c6030c03583ad137223ac0d988de841f0eb40c440c380d6238c4dc80c2831f17440c040c392f6247c4048e35046200c40bd80c3075a1742035c06b11ed05ae0b585db02fe11b423482110bce063a0b5c5e5017e3822035c8e311be0f1c4dc88eb02d6239c0618231091600d41718809058e0b24165883d108a203c107818702fe176c2f1806a9c2f0cdc483416b818608c41e38809058e0b24165883d108a05ac40741b38462062624580351c2d05ae0d9848b006a0b8c0b58187031238820dac48b006a0b8c0da4e138192384a0dac181036a176a709c4d3072d175e2ab84fe836b20240b582c705920b2c41e8845101e083c0da418b826e04fc08e406b901205ac16382cb031606242eb85ab091e01ac0e1485d88062172704c18f08e208424dcc9b91c12238a6e3c5e5032126e610489b9091612244aa49b99c3e26e423988df1c26240401a8dc7101206744744e1f9c3e242a6e3c2491c6605fa4dcc4731c26082440489b9123e) (ReplayFast.packedGroup 6 0xd0c49842e78322221a106c17909c231241188b5a832311e4257418d88ee12ba0bdc1751dad05ae67085b882d33714669844a81531424132400191ee02a40008965101207440b481a50072234a0b4c0a912ba00044df8965137a12442f785bf101205a446988c1008a389a0b4c0a912ba00044df8965137a12442f68cd71012179c4ea40a985960b1c71189b1000226fc19f88f68003064400082a1026e04fc038ccc5023900060c88965127a000447b8071048a08ac4aa4071927a00b4404819d02f617842e3893d005a0b2c16389bd1c4626c40388083066602944da831911a5000649e8191058e0b2c234895d1c46126c4d881c311ee0b9c03888f7005a005c4b28809033a05a44bd822b015205ec0b585db000217940c64169858e0b2410c40a991ee259416382cb0456202c404819d005a08ac0bd85db0bca179c4d6820d02d2234c05485e10b8e020a234c2a1036207320c8c965101226740e4895d137a06444698045034a072c47b88c108d224f20c8c965133a072440481cb11ee24f4715802d032102a60548311136906460c8804913ab0c4c4d6419192ba20244de819d032126f640481d912b924c6179865f068a0d0457d4905806e03923c2c273030e2f022d5c16d00de16aa27ac90509ea275419c89bd06660c544ee44f591ce279c1a5835113ba0c544de446f891224c427a446b899e0e5a234c06f032311bc2358469032206da237c17d0f0a176c23785eb036d1e166e3817c8c071e143014eff826634024ffc4fb08fd27ce0ad812293df27cc4ff823313dd3bf62d0843508bd3bee23a84fe9df3058c2304ef785020b72190c53308fe0c8420d491f822214dc14d42d3923e0b4a341c5070d053bd63b1838310053b7e2bc85771dbd3b862d08ee09de714ac20e4d8582223612299c52f0a6611fa778c09506d93bbe21b8e549ddb0ecc1c945a38b460b72775c02300c53ba62cc82fc9dcf0e141be88569d0705647414e0b89f212e2584c2c90a121642171c07d05c51386270824904662caa270cb09046a2e2a26ec4891c15026e04d819a89af138426e8590812f025c0f644d589ae13542c8460181c2038c6a4428b8c020a2a772c50508fd3b8e256847e898f12cc1be84c69db7055476d4ee1887e117a76fc3050d06050c1b64edd82aa01840ff8edb9ace02c2763c2051d8d39be2d38e6e9d67141c1f947bd8b4a0e1c22f47b78f6e1ef43b281f90fc538367068eb28f6f1edc10281fb0ea51ede3db81fd0eb53b66271801f1a92013c0f74ed782e607c2745c1551ad10b560aa82d49cfb0ad468c4e618552165c48f8de2990f128419145f3990e33920eec1dd1b4e18bc2f94e5d8b4a33722d9c4971a1d05a60b481a1008a16cc0bd4dd783c635e240cc5990b2a229235fc1f710311ace35f86b29b530f340c44d87804a39721cdc50b073512de25b8d869a8700a47304aeb890a36a256dc5a51a850e76297839c952314ac745444b8a1e39f21fac0ef07e90ace1598dd6880b112c202433195d62a441a1834b06622b6a76aced51dae0d0c1a58abe9daf2b141a88c609dab31d4633834515953b4e0b184649a8f0d3c1a08ac496c70d041978c068db31b641e283c716492bc624e832295232a44199834519412a46571832d15e119c63388d47078e0ec45b14837906e22e2547ca91065a2a3a73ac349069e302271ece7506fe38f2768c1f3040220ca415c1f310553b3e1c680b89d03024c05a44c389863b1a41bc3fd1d011afe35f81f3040220da681c5991a06131a3edc7b71b4e1f6a766c49f03a51ace35987e099933324763466587f21fda260c59909820bf2261c665098535a66b48cc98cca3b12537c7b90fba07ec3f94a5d87f622ba512c74107f61d2a35ac6b507f61ae2508cb33167e0ee459c4a0d835a2892410c0290ed90eee41083cd077631e2410cc69077a318a3ddc7bb141a28441dc8a148f771eec1e683bb14dd1eee53183bd14b91b6660783c9163913d626784f48d7f22840fb88208d67200c0fd87ba8d571aac359872103ee1b2a359c20103e61b62355c6bf0d5607ec3594cb5999232d41d98cac99930ec41e28cc889cb00cc1e6876c81af139406b4ecb86620d0c6034ec9893e12fa763c59b05ad3b162cd84c68987166c2614c9f8376042c157829c8c4f189c3244839867231b23c2c5fb0495163e21782fc80f312741b0832280eb163c2c6849f038601e403a814a8abf20e41028784867710e42af41b98676327c0dc8353069e3282761c4371a613b0656280a5149d220e0ba817103991e1e15488828a9312ac2a4476b8f0e1daa75fc4371ae122c61bb88b09d7b090c5b048398f0a07e441c4ebb892a12ba75cc10b055e0a6a3bac7750f25220e1538882902f195c2a147878f0e081440b4eb786fe1e4240ac3051b89035e06b83a88f0f205443e4785914a07f4412476b8f0a1dac3c3481583fa205275ac6a303f61a4240bc1f9102d1dae0fd876a9d673acc3b44e0d9c1a08140fe880c9d671e040fd87788eeb1dd40fd87b09d4b076424947718ee23acc1028ea48ee31dc43d64eb3914207e441b4ea583fa20823b8c77103f61e3a03cc0791d493ac662a822b17753abe5d18c390466324a756c33916b13aae26d821c9d5302541b44ea7808e177601385dc9d4b127c0e14e71826639c2750c22d186d30c662d8b31046a))) (q (q (ReplayFast.packedGroup 6 0x361437485210dc609ac140808d0b2e054416946e39d261b9c17686e307d21c0c0c48b9501fa2c2a381c2eb05da317407e8b4e8dc70bc417586e318c603f45aa46e385de0bc40c48a9306722eca365c2eb05de0bc474986e70d960fa46228abb0672313a365c2eb05da0bbc6258c3f06722ae2355c2eb05e232fc1d6847b0b5d1a4e0a085908d13350437145b78a12098a14bc10b052d119611b81b488431d3c2148746882b169c68c43f788f637d427f41dd99da0bd2084c57f0aea147a046c109011a0bb41778ca0811b023438c84650e4a333c09d841508721c3c210871d05da0bc41fb8714811b108474f870d0e3a119439281050d96108c18f808d0e0636bc0d886ab03b9108608484651b121c92084c4650e4a042438e8443020a1a2417582ef1089042621084650e4a0bc408481050d961c84349841f1a36191c6848d230362119439285b71b5e1c0a210c72108ca1c9417582f1082a3c2438c84a91972108438784fd07c1333e17782f11de532fe08d86709977046c1f2446588ca1c741fd8f0c9973041436584b50d261a240ab83851a05119623284410a721c840c684ab0e1e14e423d82eb05e213fc65a44658a721194390818d09563c4438c842905de32fc18f83870e19119678887190852057c29c82ed05de11942bc8721031a0d9c2558cb90e1a330c1ac8cbe99430e247544105820a25560ad8e81063235ea320c9550c811f9e0a780610fcd150e15b8d24820b24c4082441585de0bc420a4109999e1c62082c7210d263c2c38684b306fa150c38e81570b32041439284ab085e1302082cf0b0e1a0bc466781090e321c0c21181048a8734d42a1471587de1c522a1c6930e1a1c841be82eb05de1c940c684ab19763c442a18719063e32822a1c7210956164c349870d06fa022c1778f110e32148418f84291ade32fc3158e6d0cae1c3c1e2854299770bac1778cbb194e0c7c19a8f0f0e313c4621b84169e1f10dc6614f0d9d261c52785c4bd05da0bbc04f836e9d27141c7494417821a105a784c2eb05de06e2783c1fb1abd3c161fd8f050a0e1cca782c3fb1d261cca2b4c09f0ad13c0e140850904ca04cc57b4e6786fe12ac6814e658b72370a54ace671529398e7328e628517148c1454baf975e31a411e8b5a9e0308143f04ef79dee09143204ef79dee2c3c1178b029def08b41238b8e9aab154c2a685908753135c1d449d7855e35524e9c3510672275a149c4a30526070a3fac34f0672274a270c42f08561fd2106c4e104193b5e76b87c282c7058c72e4eed8d7a1aa40fd86b08f9f09ec13887ce9daf1f2c0fd87b29d23125424b85909b1b122c6c6450f8a1e3a42629ced710a2314c3c04ed79dae1de410187c29daf080410287549da31ec40ff88a48f1708043c54e8983fe2282734caef08fe126c0f6489b91460fec44d4df98a1237e2715c49509363592713c1e303a1380e1bf838306ea1e5a6d1cdc31d46368a6e3c7eb06f6200a6d1ccd903d536662d28d74907f20fc13a827110a1362e1fe88bc99cf13e423f4cd7856a0b6a644c87307021e0262fc1630175314e0ff87ca97bf1e7c5ef87f2988f311c5a083c51699311e1e383c9191131066e18cd897bf07fc4484bc1840608143ee4bb180a201a25d4c58103d521f663183b318d120fe41f827b10f92d5e5ad83c116ad2bee1e383c516d12b8e284826894233b4440d81f71121283650681f503e61e2a506c81b03fe1dba411c40f07c9171623a85c48ee7050c0f746518ca21dcc0fa81f30f211dce3b981ff1045279e04a808f064d0e8617680ef07e20e8423f49dd8352270e24589c293ab334c2dc8cf719ca352a4e6c557095d26fe61283c51811024e04981ee937b143c74449b597de08c4592420d841a2eba31bc40f01ad17160df867882d705ac6a545bd86a20d2c31b8c4306a6311c19f8c4106320c3c5228c3f008e16f4252807d19b20b8c1838357080231141f482ff0c4216c42e2863706a20d2c621833f18820d4c62385bd00fa26c473489b48b7b18dc1a88bdf0b7a2f9a2e2c4cf1dd916f631b83510696310c1878c3f063229140238023014a16f403181ab01f62e2c6628b2a8b7b18dc1a8834b18860c6452280a500de008c2de85c5010526d6000897d19be31224d8c4a108220ca24d6c2e319ee0c924cec00f064925ee03b8363064925962088c8692bb066c0cb805303d918de4ae834b06a60c546298d5d16590c8e1ab84010645000e174804707d2000c31b839492bb03ec1a58317062a291a4aac233048a092459446418c8208c41218c3c8c832d341158b2e8c5b08143be45258a4a1d9c10287e48a4b0804101879289230764248440d881e380a110c2b705bd04a626f8220820b0c7c29281051b16103432081290c5a0d6a0c7c3e7060e0f9206fc0c5031e090c23680de918f202446381a51269103617e8d990819168e15b85a2927b08d45c245498b261522498c5a71bdd23de1c28da291a710bc58f45c98b4e3bda0efc203030e022425a81df0b9202c2460c19f034228da41cca0d17810eee1dd8a1081e311d410f80f09017303c55a834518491e161a4834715c517be2f78ce7176117be1998345175117b62c38d7904cd179e24c83288bcb07cc3c2407380e6238a2e3c3450672273223bc477157e2b141968ac288ef11dc630833318bd11de1a2883888d3) (ReplayFast.packedGroup 6 0x5dc0ba8beb050a2f6a075c5730512022c0ab817302ea138c0f485870962160409e81431ba61bfc13a859d057a113c741860f083e18bc1ae835b05f60c741f9841b0e821d2428180eb080904460468253022205dc0b9817509c607a42c08e9d0e0d15ce0bd872e822316740bd8177040a0a246af8d6105821c14088872b084a0acc39842c18c1a19641028d1c85130a844414253851a0a7c35c4251858205dc0b98175040a166c0aa8beb17b62f14143828904a2094c2b9429f811a05ec7468687053e17ec351837b0e5d0a7e0bb808d09c616040ba817303d204f414f85871ba63a340b8800b1ab2341433b82030d1e1a34345820b0dd22e3233bc1770d461c1c37f86770dd91a1e0468e8d051a05c40b9817500161d2c34f82030bf63564682467d8e360fec38946778416018452345fb851a02340bd86770bf61a7a33bc28d011a05ec1c2837d0e5917fe6c18d5f0bf70de434a45459d7e10dc2ba8d308887148c214831f1af9109e15282d485330dd41c18694852f09fc76e417b813e12f40bd428d811a138c2bc8d3108860b9a081c4a9110d023636b828d05ce0a6436382bb02061b0c14b808d0d920a8c21384430da60dfc741442782ee05c464a8ba5046630ea081c2e702060a3417382bb084e1b3420f84230da214ac22e44278856109c36986d10b4214b214cc17702ea0ac414c42978d86023413d86c8851b1b5c090847d09fe0a346fa86d2851b023436486db0d860aa4274824b0d8e148c14686090cae10bc696428d811a378c364424b82ee05d4157829682430aec44141039a6a1b4a046c6d50dd61b9c36286e30d0e0234363847d02ee14e4291815d056a1b5c2c984ab0a8a19f433b85fb0bfe1b0c105824b19ea30f414680db0da213fc081843b02411bae37386c504e21b0a373c28102ee05cc2bbc26304c215dc77f46878d0e1b8e04686c70d860a9c36ac2b90db51aa60a7806102011a1e04686c702ee004c00586c308821a1c36a82810d8a01a4354820b00c20ad452146d58d8613a40bb8171056a1a92220c5a71cf902360bb81750119044608884408d9f1b3c1d883b516651b3e59c83c718c514a600685288d9705641bc84b305e1030e023848d034a030a35dc85f070a1df235bc6bd09561b02355c135027a047a350c6a116c630641968c0a8d43305c610833518111a6e5f28c048ca308cc26e4537878a0ecc655447b87820efc1d78cae888305dc0ba8537053d108632887b6882f2aac603835118350fde5ef8bc10f161d7a178c59b140d0bb6460883885d7142413341df98de2b220cacafd15e6328c19f8ae4831b0544763410582b63a02046c2ad052d007640b8648801b3a4c006801d011a37cc39f408d801a37cc38a808d001a105c17582f107c237d427484fd0e8e1bac3a785210842398200ec3fb001a0bc4175801d07c213a427e84170e8a1b9c39e84250dc60236498808c802b21f41e283b118f1003600a800d0c65007622c87150039005600a81950e2a111417882eb020a0f941768015032a046c0ef86aa820b0054082855703190bbe2cb8eda85db0fec00a42ab83aa074415581c285a7166c0fd84c8832b1c0c00a410585d60bb41788195020a0b4c19f82ef15bd065617682f1032a1b2c19c8af907d22ba2177c3e915b10b4e17582ed05de0bc4386410586a20cdc082419585d60bb41788cad07d23262082c2ed05de0bc457383e915d9005674980150e66041439f8d350e8a0bac1788743031a0fda082c015003b0ff43994015802a007415a808d083e0bac17886e708761b8c2748cba803b0bac178855b1975005600a841f0d76110421d87450e7e1cf437386fd05de0aa434d872906e60c7c7418225174100561698e930d421b54220873f0d761d1420f86e7002a0aa434d8cf906e61ca200ac47b003a005417582ef020a023436785c90df208740ca86b7030e2f2c5e6833915311bf604685a71a9d1b5635d847b0e6613fc3a282eb05e21d0c0c684ab19691aee2228d350e1d1a8638c82d30e061aac1fd81df8e9e1bac1548105011a1b542e484150dfa1a8435d874d029e0e0c03081de8e331c0c22287148e07110438143f789560fdc65a46cb85da0bbc17886ca8e070bb417782f107f23c446cc8d350e6a0e1c39d8739031a1c9c255831f0d9732f41f48cb68d571aac38186ca8e2b0fe478287368e1f1ccc1fe873e8e1b32741f48c968e070ce417582ed05e232141f48c7e8d373c2c36782ed05de1c0c34d8ea90e860dc478347039b061d0a365c2ed05e22b441f48ad48d570bb417782f119160fa464642d39d261c0c35586cb05a63c1439b847b09fe1cec08d82eb05de366478883870e6a1ce40c6872709562a5418f8afd04922d72381c6ab0d963c1469a87368de306840ce8a348d97046c36546e98356067451346cb8d96146c6a045478a42165c2a346e38e7a1d142908e608d970b4c20f811b1a8213a42ad86cb07f637d421d87470e9e148473082b501191b2e169841f08f6007417782f10d96087410f8df91b0a1d1439e85211cc20ab404646cb85a60bac3658b8b186608f408d8b2a8d970b4c1508df5023610ec39f873d02a611143a286cb156e29e411e8a888d970d141a88de885a7046c1694689835a270a169c2d30d561a22169c6ab0542107c23d801d05de0bc4274855b02361bc4365821d043e)) (q (ReplayFast.packedGroup 6 0x61c0b7845108aa115c1868317138e235c18a89cf08b603ec49280d113a20fa445683751179092e18c89b6830f0cd419e832f030e23e20b7c8e702dd076e26784d102f726ec694897c82df05bc0bd834706a6061e18a88fe82f705bc4848349062a277a0b7c16f13820d4c47c416f869a0d3c4844167885e1982097c4351da504861fd83791c1104460038af4820710bc74140e787da03bc1f74013885e10a4436400391060ad400181210dde040c046811103ea220c15081730dc205542cb82d50c1e181c12586df0026093414185e48027000c09086ef0206023408881f501120b0c0bb801302e6002c36e89bd0dca11340b3816f03b60afc280826901ce04bc034828700c228d20b7c103011a04440fa801302e205d4005828916e9059e0b981770dba26f4372844d011a02241618175177a2efc14385b501ce1012088c0030d15040e00186ac81930d4c60640af87020f0202fc249164d0066283851e8007000c3518263011a05dc00d801302e205cc005868500d207dc0888019030e1a3458889bd01ca1a646fa83fb0d3d016e5f58c2504662dfa00cc17702e205cc057400382060a1413180190026002c034811100c2220c0bb801b02e2059c0b981750016000c5c28b77046a2c0408d8a8717020d4c5c1888308f20aec257400380be016c1ab817b17de2f744da80e502360eb455a8c2d014e01bc6128d8d181e0f5461480c902de134c0018c1d06be30520bdc05f046609242448bbf162e03941d68aa3014e2fac0be8d8d0bb62f9c2d6830106162fa2088c17702e20442081c883056e004c00580690dce098c00c8883011a05dc0b8817302f607d4227827905b20a646828387020610b214cc3711cba0a620bdc6e704c6220c04686bd0d5e07f4138827905b211241b88e5d02f509e60bb817104df2fec5bc823317c5098e046826304de07f40fa86bc84df023435181f70d09098e13184e304de1af434286f70d6109be27184b71106156c1318019011a05dc0b9851b0a221ef42db826f0df61bfc34686f302ae12d413c82f089c71bb425bc263011a05dc0b984490a3616dc13786ff0d1a1c0425a80890b26132433185cd0fcd1126342808d0d7a12d444182a10d6e3a2c15a86b0885b023437f868d0df61c0425a88d287d712ac664426386e23664131429985321a8c1c0874a85330e0c1bf869e84c705dc0b9817b0a361444131826f0dfe1a341c286fa84df02340b9826e82f71af434283850d71044650c8dcb1469040e0c380af977e2dac1198bc88033040c057801906ee1cba081c6a3015f0a6400cc8830542023408880190d4e07f40bd8103015d05ee0fe8599096a341a057c6a7022205ec00c808d03fa166425a856d011a220c0578731056e1c2a057c157011207f42e680af0b32193c17e833d1aa505ee08880190b32112404684b511060a84161817b0d2a138c0fd85ff1ac205646b4842d084a14ec30786070d2e1a742ec862f0a0212dc17d83eb1bce1a62271c4e30d2105ee0888019011a12d40fe88d282073584306865905a500660468111096a220c15086a703fa138c00c81030e350066271812102221a9c00c808d011207f425a888305421cc4391859b1d16360416a833f02f5006623c811100320c9c44184e3011a1a9c0fe84b505421bdc32e85450e2d1a9e08888830df20aec35346f989c60a14348808d096a1a2c6f1860d0cb212ac76246f7811a07f425a88830542040a37acb25162e08cc580410382063a2a1e0c42f1abd04461e0888302220ad414241119106044415a871e82231d2c44182a10222357a376c2b711050f0623c801911060aec15a8327055e1a8c39787070ea20a1438f83c10c1e18142a284430e911bae3758d350fed1bae27e83fd0fdd180e3018cf48dd32e9c11a8b888dc7027400f445d8a52117236dc37d1cf10fb61f68dc50a16087236bc5930956373236ac42f1ccd1b4e15d812481a300fc06883d501c91b460b9851719be1354366c4a308fd1b264a58d6c801b003473446c7801a339a362c00d1dc5171600685c48d8700344ff4321801a0c82299c00d0a651a4e0068ed88c0300343004107801a041a347c00d1dc91a1e0068e0a8973003425c4065801a019233cc00d1ca113b600684ec8cef00345774673801a19ca328c00d0cf117ee0068d128ae700346864537801a334200fc00d003d11fe006847e812f33644d68af1012d14ae72f807e8a0724f45bb44e3856a220a234c031084f1344328427384e6109a227c27704fa1b72213c6f707f61bea09fc13f0d2510160bb817315c50f062cb8426873f0f0429b42d3896a0b4a129c2531dd90dee1508ef686bb0dc4234435b833a230219dc52b06750b0646588c6857b167440c429f801a075c0468d48851b11f41cf405599ee01520d3c2ed16d62de40d38a18851306840348a30850b023414281f903fa1c7a142ceb50119094e04681f303ee1c7a128c15102a61c6a0bdc60f0c5e369a075c15d1b650236046817302ea2b4c0754111803211e41938423085e1d24548875081d703ac046817b051a0e3a075c08d04a603ac74685fb0ae60dec35140eb853e02340758e8d0d0903ae075829f011a138c2bc8def0d6103ae1298449011a05ec0b981750b3a04440758205050a358416084e303d2161c25880851ba6094437a4285811a094c08880eb040a) (q (ReplayFast.packedGroup 6 0x3041de891304ae086471f8196877b009c31285e3060706840be428985ca0b64016816f09ea252415f894507d20ecc18186210b620e54062828886070b944a28209126e00b40b6858d02920d7c4998257041e065c0088db103d90a2608d890e84c706ac4b340498512098c16c816d05d2061c161892f121e0ecc18980b71246244c024848d062e248401a83031bd90ba6269802c851300b40b784f50236098c16c82c307d20c4c491426385ca0b6406d826306260c5c1f2828907d2272c124894085130b641728263076a114422a8457114e22cc18c80a706f222d2053c2d913c209244a1402d85b20a24104816f09ea0ba40168949131226ac121892f019e0ef448288dd014e0f646ae89c487b30ec46c643bd805a0a244a489ab048624bc104898905d205b40b784f5075a0f6c4e2803508de029c46e8313139637b430a85ad06be02dc4ab40a7805a0a244a481ab12e900b61de820912f20a2449d8249123a033c174816d02de13d41d980a7006e0c4c4d080e507b623d44cf802d1bda18542d6835f12a602de027820e814f0ba41d983bd051224ec124891d02de13d40a48455027223441ec899f07b60c3418a89a111ea269405b83e9014e1e6a1ecc3bd051224ec17483b3041225e40b683d904ae0fb46c643d99b3e05b21dec2e9051209141de893f0772082449b816d089a18542d6842d1266095c69d83d8889b121c472802f05e910b6144824505d20f64189835f12810f66122828911920ba41de893f041224dc0b6857b0272350c30a85ad07b224cc12b861287b323941af8941061e15121dec245048e138c48742e985120b944a289e3048a269a172c16f09ea0e4471a88f305850a261448209030625f4476845308ae0d444c388df067225fa144c2890b060504229845705ca0a740c18633000e002410f8d6d08ea24344e2832b06722762172cd910512060c0e3819505b3146c0b64289998a115422982d90c2e0a2216cc20912f2091c48c42898c6600142248039198a060c2278289048e269c468899f11ea268417480c5077a121c02382f50c2a0b644d485ab12b6364419f89a285b3114c22b88df0672268a144ccc50306114c22b892111c20d4449688df067224920b6c1dd0512266c0b6898b048a091c16c416d83ba05bc27a8289133605b449c82490236246a0b6c1c503ba00e4467820912ee134c48d802508a6115430b8993018a23c4174858d029225640e5899712c607b40b689510447088c319416d80de05b40228490851307742298455041225dc30b89930512246c1da80c502de13d422683d9131a00cc2168939050e0c4c4c783e91bda185430c85ad0c6218e41ca83ff08e20b9418c8373132110b60ee8289085a246a226c1dd041225dc144891b09b605bc27a84ff0ab61134216c039050d0a260ee820912ee136c0bb816f09ea160c0a0811b1c620f7414e84ff03821b1a104c1dd041208bc116822b0512146c16cc91b198a24e2144c2d9125d08260ee8289046a08244c5851b135508261448231046a08240ee816f09ea05142c4853b04ca266c49c8e3513260ed42168951033615b60028632885b07740b784f51c6a264c2b6842d131d15b60ee88f1061a26341878345132114ee1448235041214ec0c181cb0a36243413c8351138914ee06d82090a7515161a28942851308240ee828909a6246c25b853b8a36061a280c1ab1b1912de2c68149027200e40e288c5096e07b448a88e1122e02d40ec81a5014a1d4a248cdbd0921138e0b78d5d09e90b6666289488513247414482d9198a24ea144c1dd0a36262a0eec1dd0072138c280828903ba00e411380f91199140623c81dd0b1a05242808633000a00240cc8d7f1ad9140623c84db03ba0514135858904ce252c10e44e3998a0772269c16f023613d223cc26b0b1211e225bc58d0292244c48e81c50c6607b4111c0050331077613e81dd09a605bc27a8223129208ec08d893a84470774269816f09ea08fc11b811b1355077607e826b0b1205140ee8c8f04ca136c23f816f09ea160c0a08223121e046c6dc8e308447115422b826b0b1205140ee82671a96099426d816f09ea08dc11184ff075a0f741ec8d8d1241088e0b784f51c6a11542ad89a1134e0fa437541dd83ba088c25b8d3b0512077411184b71a7609ac14344b7922608f449941dd84d605bc27a81450b12061413384b7089a134c71a855b09c608f411289291232136c27f821d075a0f6400889210892122c01a892303ba0d7a271c4b701fa243a269c4d31292090448744d3847a08fc49744b784d616240a2818504ce088c23cc57b0a3d11be0b784f5075a0f6c6c689c4844709ac0b784f5199a046c71c8937044624ea22dc027035a11ba227c44f006600a4462444f9242009446a444d889a113c48d82371239113e11e82431315113649c890f047224ea224c45508ae0c22216c3e906be38744a642d985b226ac115898887db254c0d088d08783244c0d088c486bf0fa467742f1805a137216cc233048a25e2161c45308aa061c30b826312510afe26784d1128a34a449b4285850a257a14cc51b050e246c144c0ff11890a1e07d80fd119d0a1630b896c84f3261c11a89ea84c7278c1248944830f061c497890f046624620c3ce41131208c44a4416f830e05bc228845704c626cc1a089cf06320e3c0a4840684c7) (ReplayFast.packedGroup 6 0x1ce039806a8bdf17bc30b8a8c8c431f9413b887e8c3f1f7413a87d08bcb17943f046198ff60fec40246178bde2a3a309cd4718e60d14564419f96fe2f140cf8bf68c0f0b1c0a245ff8cde28e22e9c327066111e623c8ace852b0b1c14a85d288f30cfc64040f78a0e03da196c3a9068a0cb455540fd81fa03fc502442d88f210b411f8b608bf7139413243f58626371469d40f381e60e841fa45e587f61f7a298c5350a6211fa2edc3c316cd17662c385790a3d174e0a280d3043916d6142861e8b6704dc0a380b48b63056c08f42d985b206e22d5c38d1df116660f581ed0b23014c0cd458d973e2e1c11a8b048b13167c12545838f920fec3e3457b83c209a22adc2750fa9153e29d85408a8b1e741fc87a28a8322341fd888e8a770ff41fc88968a1b10ac74145039d5a2d7227aca7f15060cdc54043c3878e0f241e18cb289cb143423f44df86fe137a271c4a10291137e1c0879889bb126c23f44d786fe1dfa06cc0d9053d13562a785550291134e0988dc0896f336419844918b3e1582083c19b020e14dc0a2448d8d76218223cc42d161911c662d82491661085e10b847e87830f04649446f8d1e05b222bc59f0a3d0dbe1b7838e88ab058405d445384822e9a0f3c1e708fd1146067801e8837106c281444f847a09045c2432b8a660caa226c137028e02ea224c1c1094d10b611e82411775106e12489b4883337ec71143ff8d8601221f8cb9717ee06745e743ed834606a45b843c184922d1a10ec1e704390cae250832a877b2ee45db854117450ece299841a87532aa46048333180d0e5667f8ecb18360cb4606437990ba035a1acc6410dd22c1a17dc28f0cf50bd602b805302890ba62438d5681df0fc407780e485cb09246d442d9864e0c94250841885870b14781824b03ce1b32016c02d0da10afe0168e90853300b41d44289805a3552094c02d02510a1e0168e4a850b00b426b4279805a1352131c02d0b65092e0168b08841300b472741e7805a137a0eec02d1bb5076e0168de0832f00b45b74187805a36920bdc02d03cd05be0168d0e82db00b42fd414b805a337a066c02d019905260168590828b00b40a5414180a21fc41fd87ee80a30ff433240498d1e147a016c04900a200b41a2832d11f904862438033079a0bd42e9861c8093014401683450686239c484402d80920c640a0812107d2276c028802d02de13d471a88f31a5227844c0892709a213920a0c0490626272418c80488243012418c8051028204844e788e713be0d4447f4141805a115422b885482730ff44334121805a1154229831f10c9014602883170091029e1c287e880a3029c016845108ae215c024824b009204844d78051089104861ac89b311ce27041a588f8814f012418c89b706e600b422a845707f62152024c0a70092048446a4049809209ac2bd85890a3e029c024816f09ea38d446c83b101fa23141ee8186824305bc27a8dad08f20122053c0ff009304e40908141009223240a288c5079200c40a484d1099e029a0a4c049119200b426e414589d205bc27a88f311b2133c1d984e30092232446a803502f5050628d88dc824304e4016851b0292009c090816d028212240a281db09e619b42f1826302fd051628d802702890506013802d028227120b6c16f09ea24040b689c5125e0ec447989e282db24040b784f5078a0ecc49088f3137504860a48315061a048427180fb125d04860b784f502da048426784e3030e0f3c07d8928830f00b4228845510b505b60b784f5075a0f2469c8d5d08a2115422b8923124e24941ac83fd07f222b2090c489005a05bc27a845108aa115c27986670cd616b431d84e302da03ec4938929079e217c090886082db03ec01684551246249c02383e905fe0ffc1bc886882930124016816f09ea252415f80fb121e23cc4a283b31042138c49f4145805a05064e181ab08aa114c4ba816d09a2133c1424139850e246c0b784f511e6264c024893909c626341d8802d031101262c480490af6147c6628298818311d419540498c6600240c18cc50182050409c8149016a05142c4851b056a275c141804904d2133410f417b805a23543b688dc82db00b44b3876d12e90506662813902820472060c139029218cc05a8005030633140b8858d0af606640f681c5037e0b7c23f84cd0a3601260168c5312ea245c2728966805b03040248cc5005a0a8407d84b6818301240c18049018200e446140c1805a0a840248cc5096e0b6410480c107ca0e44694817b06a2072c13c40c182de13d422884530576111a053c45508a6233430b88d88093012417480a7119203ec48740a785d2030402482e505b2115422b819702da352c187830d014e19c41f2864501f60f020b6c2d9124609244e540c185b200b40b784f50182046c16140c180920a2406082e503ba0fa416c802d02de13d41af811b030e0bec0b68197008e0bfc1ac8315014d065e16c88dd049223120b6c16d08a6115c0cb8249122624944ce820e832f0b642298457032e26744ec42fb85b227141248920814f029c49341dd87d20bec16c802d054207740b7845108aa0bcc1d882e907ca22cc18d83711d060ad4446419785b205b41048989041e255a060c02d02de13d408d828900920b640c380c1125e03ec46e40c18c4216c41f4802d02da16340a482490912133c1d988c5072a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c2b9845689872de458c823117c512862e8804c82c30e0445c413983a2129415540df862e037c162804d0272397c74a816108aa392404789e71d461136250816e8273037c14085a708ce0b140268003022200e41d484e70096146c28a819708fe0ca40c7852f02720aac25782b705be158c09983070d060256338809482730ae422640df862e04e46c7813902c6013406f808f1a65117e41183e681bf336475185d11aca037c309413985061424164804d022204e42d2845f032e1b6c194844f1dfa0c5c226c4af0c2504e601c8111050601341d4844d1c3e113c18b8138889f0c4c6ee84208273205428482c904d6184c25484990a9e054428d84af0db204e441b84b10985113618b83f58072013416e83e18c260c4c37042dd8d46044400184990bce0f8434582dd08fd0f8627e84ae809700dc5d8804a832f1274271409582821abc41b4069812a1152025c2c5006e01a40ae804b032e0db42bc8d4e875333642e881d0866735e437b42dd873a2412146cea30c8509ce77a838106fe1d92110c44f160208fc59241fb9cf63b9c26b41f582b6275a0f9c22f048a2e320f3c85103e62042049cefb095d013e6048b7f184a0b94590404d809e058c02640678496066a027c317066201342268221009a0c4c75481f5009a0cb474a83131d66013c1298039089a024c03382eb0c7611dc0fd85e480cf14540f38282809f013403386ef065a094c23f804f1d2a0c4c75985410d8609cc6eb85d90a56083c14642738dde094c226846f095d0946046825104e619f451284b50985079e17582690a3a098c0f342219cde098c05b41f5892a35ec25f413982da135444140b79a3e12ba026c3170de60c4c351804d07c2119c21080030662397409981351d66003423a84af0ae63b8477e83f7074a19c2053c0a70f961d540fe87b2814f029c0fa82031021029e3c081f70ed101ae1fc8138809b0134198405186d20d9c6ee8135028601d2026c0b70de6000c02685110a2e15cc2e282bf058a1082026c0390de60c4c05b806b0d46014401b8e1f00d201342ec8cd70d2501ae1b38ddd0af2088421040518bde000c1fa82c50b4e1be4035851f08ee18ec2ec82dd0a0e029c10e81c90752393402889dc80d7000c1fa86f90b4e0b142f784a904c6145403584af0a4e11bc15b84b11d32158c16f8d63083e0534099821907e619043768333033a1f2c26087c887eb000c2108c530b8a11fc34784af0b3e147c1418dc50df6185c32883f684430da41b3813504423aea05bc33100721bcc69d83f500061be462980b70a2e14642b940b79af20dac6a286fb016e11dc366842c8df71bb472646f98a12169c1408f030a32147c26d847e8def070c13446f5851e087a379c31706590bee17d83e487c3379470f404d8a2a146c28e8def0506013428c84af1d1e11141f045198592142415f45138a32144a1f6c3ed0de91bb670187990dda22c2377ce2b1af11bb61b98a5c8dd723bc1a889948dd331bc55f46e78ade3652372c59f0ac51b8621081d10dbf377425b41fb83f62eb236ec59f0091187e6d1861e866f0cdc6d58ab28daf279c22a406b88fe098c24c806a8c87190c0a44337866e1b5a273ce651bb9037e3598e3d09ce037c1b9882a86670ccc54f833917ad1b6e75189b102911b5e19f8aa8887b10f4092455b8ab61882368c14503c20baa2a0c53b0a811b36273827f1c791afe2a7827f02811af66ee8cd88a770eb429d814104021aee1fc8d8a8d63080c3584541906e150410081408d6b2844537446996422dfc6128beb079211a230fc2e3123e388a0fdc1fb04ea1ed2202c61f04fe09dc43c42538d1a094a139c67d080a09cc35a46b78ad20e3a349c1110d461a4c21046b184021e3a357c1f704061dba053c75d1b8e1d7436d80a68327064c27646ad98122fac612812116411a9e23a84ae8d47002469e469f80aa334a30bc3ad0c2d1a766078c1d06722ad2289c513057e1b0a0cbc113032d1a665fa8aa506722fca34bc1330239116e11f845a8a57023c295400d8d1a003234ac4290dad194623a88888b431a34328412f8b4204ba348c37d1aa51a3674680028d1712640c740df84021afa018c03101bd098e24a826280cb220c032468596322fcc5bc82e517f519be1b58cd286672f545e9833315390ea65f08c9b16a632a47528bd4865b0cb41d48c1706722ab2121c243048a2cfa10bc01f021f043c10b45db877e176a1e1c3c316ad176e1e285da83f328340fc4667981e2df41248b1c83f307e43ee442d885a31da0fcc75f03f21ee231dc4770c76067a313c34d184117ee2fd817304c10d561aa862705f9070e0e8828f0385184e3098ab31a9a2ab2309c61318120d44611461386960d146064349949e06ac5cb428f83a20a3c0ea429d99b2074214dc61305360d2455f42179106085c14e466581aa051232ec65d069a0d3c483465d93ca0d44481464f92e219161a888e88c7717bc0d4832c8c7329341a88a5088372fdc5f9834515490a6e3098c64842f070410b829a87e30e844fc833713f90e861a8833914c9006e00d83a0803b165400e82fc87db036c20d435b85da2de450e81a516d90bb6176835b035606a4514407b80f60c920cfc3f107da067a317c2f50331171e29f8a6c85230a44143406b80d6171c0004625842a0a0a03fc13b00fe14da30bc3a70ce1) (ReplayFast.packedGroup 6 0x155c6628e1b0512006c25e8222803714541c7825106361a7c685805900360154356406799b605ec317404f8576000c294851b0dca14742968515039a391c272831b00ce013c210832c809f0c6c15d8445095a370c12880030506143c1848005002213041d2804f04a6156a033ccd300b2078c03344e58576000c294851b0dca07347238445095a11fc2668539071e0c3c2b484211c0e001c00780170332144c07285ff00561b6426a869c845b3004612824516fd085627282151d0a33f202ac42118a633dc02a8251045a083c2878218858300041608d8d1269168e6208e228ab719c42814541853e07a2116c22d168e324c11a8c3889eb13d42a0454f9bea024a2a0caa717fa0ce45ff44cb89963372297ccf705c615a2295c84f040a21ca289c2830a1e0502281c8610c5a212a27cc513012511ae2358b4089ef0da404e819889bf029454b422d845a2cb41238c54845b08b41178b6084a3137c12844f58bea091c34e44f1888a1b4a277ce7515520d0455640d982860362250c13d026a0472246c48d094101de03b85d0898313040728537019e09a2128c2510f2e0dd43cc44e38f5e0e0c45f409981321b8a094c0d302511156722845489af314419c8abc89ab396c2438d5083e707cc75744c1800e253a1bdce0f06f512e624484ef030112863be884b101e21840aa84a0896f1a9c1c786831a6d12c644185290ac511ee29b8268873f11ec1cf8cb30762331a250c4b5199111b6009887481af11b406b449f902a0e3a238c83d10be203c3e288610be21df2236c85d0cf511ae53e833916890de613184ae83e707cc758428786f23842129c28704a50ac61588c88850f0a1c5dd82471619119e6958a6106a627da1bdc533083907060e0824104522ca20e0cb4d044e30f20c3c1870382061c1bd44579c46074a22ac3630289113e3f082a9100911361a88a5e83b328b40ec8a3287c318e44fa401d885e007203fc14300fd0d361f0834d069e0d4463d434d95960d3456444179bbe217464343f5845e091c59343ef8eb63a0c3b143e198ce31941a98abe878716dc19a43c185d60cd21d1ca5304922822142c28507450ea61d4823f0452286a1d4ca4b044a288a1adcc33172608cc63441c1838211fa0d4c1a9035e287a19ac33506b50e5e310827f0ab50d6e09787be81fb03f46974301861e0dba16eca7505ba0c0460242ed96fe28ec0d68bf6834f069c1ad82ed142d02ae0558ec117ed0e2e1b38b33079231a20f8c4e504cd027e25e809f03e10dee6cd847e806700a40198a0886cf0f141e38b3e86bb11fc24f84a302950d6627b846d09e10cde3378d4a866b09f413f8277107503c60cc801101e105b628b851102da09e427f433399c216e45da83ee865311c45c84301847e2dea16eca7517e10afe2c38dd085630e0c26b429d89720d9a14dc5db07850a1e1228ebc84a70f045d1419f8cf6067a110c65f06ba0882128c383116108863c28cb106962b820fbc2bf095d079e1ba88a883bf32a41198c42833f0dec1ac419782761a5a0b1c119022a05120a6c21f1d320a1a069c0d30cc900be18c802e819b0334072403180623b5a09ccc6f03be1ba419a8ac2825f09f43e7411189ea039e281833f06a22d4206fc6bb106d035643983fb10d1032675584db01aa034c303821a818b08845bc8b1904922fea05dc197065101a658c8bfb046a2f8a026c04d15520324605404d809a0d341a78ab2809b30ac1a88ab080970cdc20b402f862e00e4025802f00d23484026812f08a901a6026802f0096044401c831300d1025624e844c80d3058c09c404b809a126401786d7005e335c088804d093200e40348313005e119c05d85d1095e368c02582b709c60a0416e81cd0c3e049c073809481770a0469d4069817600bc22a808f1a4201340348039027101a605d802f08aa023c03484a08177184c06f803916fe013424c8111181200bc193835700962c841e381b30c2a16b41898c111bba0c046bc8bc48063079c10081f7101900be01c802f0626037c026803104d6031465286e11d2a13540e881d513ce12dc36f8c5f01763bc46bc86b31c4617b40a684b1033e0ac441f855b09561302062c031009a00bc24c826b04a6115c257403180623b540188313009a0a0c28e85150592065c0628e9503a201f436f833282c7377414e40c587c200c6026802f006212644f38d328063044422785d0805f00e430980df16fe03140188e95155a3024017804d0952126418981631d66094423f84cd05361b0c35f429b981230944df823f0ed9031601c80df17ee3024556804d16fe184c73a84991842146c2578c25137e15740c48245180100c6351811101be3024556804d0c2639d42f38039093230842008b7f060e307c1fa83b1120a06cc5908615018a00c43188397180211ac2668e9b1015037e18b80de825f023c09c40df81be013401c8313053604bc30983a91d2a39bc0e884b70dbe0e2c29543a9825e184c02680df00720a6c18981110dc2119c13983a9034606a46ee8e631af22dca097c04d01be00e414d8313093212bc2d1812f09f23bc427185d889f3167c001868f08fe13e428f412f8d9a174446f812f02210a6e189829b1daa106c70785570aba168c0e68cd9089e1764778452b9de21acc2f6837f107d149e26d84fe89c7156427c888308fd135625281d088af)) (q (ReplayFast.packedGroup 6 0x1564256855500910036017807d0056003417081c90126397409a85a51caa01fc0f484211c1e0cb46ae80fc80ff12bc75d851912b9003601582a100fa024c06f8e0f04e63aec15a80ab0392000c19a800d03d6112c03f842102820bdc196400d9d7612bc24b802b00fa024c06f8273056a0a8470780ab066a0b240a585090d4e07240e584e5055e03c40eb800d028602a4712842d18a61232055c0ab18da2b1419e83ee81bf024c03e802b0396069c06b8e0f09ca094206bc2ed013706a41a4409380fa000c18a809305c216942578e0f0a32026c21080de81270c5403e802b03961a9c7078329071e08bc09e81350286051c317868305d6069c2c18deb084204bc34c407d8a3600ac049807d058a0de2049c2b70ab201f2015c02b012612b400186c68127087c01580930056035c16580030d8612540b4c4970295035e31980050306331406b81991c1e0b6c21082db032e0bac06fc3350d31035e01580030036024c1ef818b09f102b6211889e8027004c211887080e3113c3e4404f82aa359c056403b80761ea421487ae8083055c1aa403b885e108c3d5402b800600ac01d859f0a5211142b1403b843e060c10f804100761a9c14384af0056331403e84970006013c04d83350842106a027c3e5032e377c33d80a880830b141bc82da807700ac18a801b1bea15f418c86a7050e383c257822f071e0ca409e813502861a0c3178d9b05d601c414e81a70b0500ae00180d7009e14e4256803b0b3e150c00d85c905be38cc02082f9062a00bc099802b000a0c3423f819b1d6613340a080df02d20e0c1bf854482d3094c0e384c0809f035c027801a81c7038c42f843110e9038e215842f10c5035e00180d7095a1b7206bc0d7024a035c16d810901c61a9c7198e0f1ae234fc1cf83f70d41038e18a8109198a035c16d86a71c1e0a1c6f98ddf065208bc1d28e25042e050c1cf80a908e1035e16d800301ae37dc2d285091c1e026c21083a71aea0c5436c84050d31035e35382db0006111c10983a71c1e19e4143837b0602035c02084a1001a33540b4842101c5035e10a80d70562314c234430180061a9c33c84a106010e9e3538287198a07321d2c6a7045e050c25b4369895a11ba194c30f0d6d0b763e087cd054a1f0a161c557012501fe03f82ea853b376410a429199b2105a0fdc57503f50a2634685c482ef05dc228428782ea1372083c173020d090e2d382c283f716041484169874e05a414340e381b207ea00fc0e301c2007a0fdc1fb0d5908be0018679060108b61c08eb6844708bc5bb421f887a12ba10ac21f042a088c2298b06844708ec11c8b0e843f0ca41218b9f048e2c1210bc42105b907de1c78251085903660fb80d8842b08f411b823f169907060e08c3083ef07dc5928239180907de11d8241163503665f88bfb048e2c62069c0d3043102761248a1880fb01f42d2801b062a35d203ec01b042a0c5470780d900fa0e9400d809d039608540fb831501b201f410b83e3055e19ec7268c52842f1a9c0e582f900120abc355821f001a088a06cc30d053901f600d8215095e125c75d831500fa25ac0b7407d883e0854353801b1d7607dc04e82a103920c54254826b042e0bdc1e782af0876045403e85a103da38dc06c42178d4e072c15082f900120abc10f8e4d0a06085c1fe852a842f1dfc2868778842b0aec04ec01b009e00ee01d80518b3e12c201dc01b0076013e257849b0306073201dc4b91aee006c0c181cd0a9a12b410b84b90036000c01d83ad05ee10e4171847f061a1334116825106d6013c04e83688077073400d8003095a1a3c10b84b903ee0be401d8e15000a0a2423f830d07e6391c260825100060a0c10a805087e7078c0cc421787e612bc27a85a5042d0fce25c801b03ee000c256868f09ea10fc21a8041039a0b8c72e830d026604d462983f707e60da412983f909c513d600d84b903ee0c340c1842118a63774128825289730c5400d41c7830e071c25c8b70813712bc35385c501360032272c36b19a613da271c4e307060ddc45744e38f4a0dd43ca44c1964203ec51d449381f627c2246c38f04a22f6c5908c2516fe124c60b445d8a4a3b4440342f1861637120fbc0030036357417882830592142428e81f705761172178ce33003508b65568c2516fe08b4178443d89360732077c50b01dd0dbe185836e874b308460b833d1559006e017801a853b000c3538e0f053a0942160c8251b4e222a03ec07d0ee23a0c0a98de919c6148c44042239c9a38320efc4e306fe0e043d8413f83be2eaa087c2c7043102660de8540809f0734027836900a2043c04c407d8abe1dd200dc01b1d9e006c11184af1d76125c24d813f0396153c2d2816f0a32166403e413f844612bc24d84971d76006c0af85a50a3614540b78519027e1664038807d858a0004210807c8567298c1198a44844734d400d41a1970a2f240d08a3e842f14641414055856a27ca00dc055058a006c1bc41c794da06945ec4187834a067450f407d85820f144b9405580360a0c164837880370ae400d404f9106388c03e8216803712b400d82bb020a134c2038883017204c4662808f13da381c2a98cc1030d006e256800300360acc312847e80370aec256804f198a071c21e84a1024a13c400d81e9198a155c21086d9095209ac319848d000e179c27a401b8a2a) (q (ReplayFast.packedGroup 6 0x20b413c86cb104d09e6017838904c73a5c341425992aa1ee2127c441049d094606680370169093e4aa881a80bf163402f818b046202da02fc23300bd00060008298849b000474340cd8002033208ec0010239085e000821681a7000406940678002019a094c001025108d60008454843b00041424215800218ba0b6c00102d9084600085b48177000405d4095800202520a6c00102990826000828c83bb000423741078002041a016c001005907660008278836f0004131416f800208220b4c00103b9058e000816e829700040a54149800205220a2c0010289057600081e30059051e000817506b904de11f818a81f3300c553835117f9039e52881a517a102660038098817b00340e84099802e026205cc5071ba9020e054819a80e70f141e3818a80df00042ab89cd1d7605a2031c22b19d5008e53e80231696018c1a58b4680c7018c0118b4b06a229f2031c3151681008e0178a0b06da008c58d81af056e2cc2011c00d005e282c0378b43008e29f401180b90146018c2e0861d062a29f40178a0b168211ac1a78d431c1e08740c5406f801a00bc18780b8808b0574141400180020c540228147026e0b2c16280bd084101160228e0512c1011616482c5066900060228001058e0b2c037845704a101be037800c808b0114037800d00020b1c1658072808b020c022800100de058c07381cb036e26e41a88039125603e446d41b791d616f44c241639c0a00040e586ea81cf202416482cb058a093c3b5408391d20004073864e808b0114474808312e2039e000834f067225bc4b4855d1c1d020e0008645008b3314022841f00de11cc00082c905960b143b5834f0cba006c404821111d501ce0e88e2304a10116022806f08e6000440482c905960b14706876b00e60d44041824f069208cc08d8946810711cc08d898280e723ac4718233121501be01785b2808b000408d80730cba1fd42ac8e0e8043060c010803900de2982010c51b007201bc4fe808311b60114319800714e60f3469583a1068a29c45358021046a29240738363012a0c9a073c119055e058c12c80d28043071401c8a3d0c66001c01081d91b46203c21d82b5023225ec05a8e0c810700e40378a3d008a331452b851b14e608541e6802109a6128462980a71b4237ba010c0450c66008400280390336083c12683e3149101be07d80458c66001c0c18cc515060fac3198005198a0114589819903ae2a0c0c18039142600840038b1500de2c8c67b80a50106170c07385eb064e123c0db4045998a011428d818a87d72d641a783eb16c90116662818316b2121c2748039142601145418b2315f602940d285ba87d72d6449580e7068a33644d88b5f06c205ba1f1c4d11a29071e27e81c687bf14fc22e43a789b616ba0c0c5e303010e9626c83d109fd0ba62ef865504920ba2079c47501e50e7e01f8e2c85bf054416f410f82a6043a0fdc58503f50e56179839486f7127433f437985961b42079c47d01e5090e0ba824286eb1484212840886e70e34006436d83aa07361b681cc843b15642ab8b4883cf08741bf81e686db126c03284ae86ab185472d418b83162d6c1aa8b6906a22a121aac18b00362cfc01780ff1429062e542831506aa0db40c58b6886db0c541a58b6086d30fec401417f808e05fa1aaca85062e2d6c18c834516c10c1e11280b685331264207830700f2005c14c85531c1d09960a182650b210d264cc801b13d10d065f38b1d046a303a19ec42308522012196c41f0a8e1ffa194ca8b13ea06ac552430194a608cc52042f58d621eb2174c4cf1c750b3e1e682e882ff06ac2ee40bf8912009c11f81ad02fd02de5f780b7171e2af40178a4b035602fc62482f50bc22bac1678c5685eb2fbc55e802f1496029405b8b8f035616fc18080bf061a312205fcbef157a00bc52580a5016e2e3c0d580bf0bc216fc1a28c5505ea0c3c62642f5808e3baa167c315031702e400640b7816e072c0c540b7957a02dc01c8a4a816f30f417a8c370b7a315c5f780a5035e0b3c17a8c37030633146248b2f09ae08e424c87c3016e1d52180ceeb008e313217ac18b056f060c00d418b98ae16f455e4125881e0b8a08ec2f50335031e1fa8ea1167d014627e805080cb0aec44180c7095a1a3c032801b0b3e147c4418572818f031c662811d0576062c28882bb024a152c2a885571106052476686c6823b0aec441859f023a15fc2c3858b06d2158208ec2bb00ca167c441851f0036071a032c183056e111415d84f107be0c5c2b3800d062a01946ae811c856f0c5418b82bb018e0034719811c850f0a1c15b42f796ee1bc45df4187830e341207bc24b01ed0bb618f869085bf080413f82d6856f0e1c1828edf1b2e0db214ec4b306ea0faa143c387060a15e42654253805e02e205ec02f017909464e98e1711f508be0ad81310245087e15a81d4823b056c2f4811c830f061c515421d91560dcc45c42179d9205ba055c3f1015508565398247142501ee209807a8427006c0e841c78a5212420d4c47915ad05065248a21046629ca097c8510cc221ca087c151029e1e3a078c8030956201206fc76509561d9a056c341181902ae5308a59067e27da04eca05013a28fa049ca77156a08d4551407f885e02b203ec10f0439012643583fb10e900ae63482331865004e009846c801b00ac001807d001a) (ReplayFast.packedGroup 6 0x9c0c0866c80ef13bc01a8c1f16fe02b46ad8c25062e133c51d80cb00ee2fda065c489047e380405f40ad807e02b42fc8c24815b308c01a8c1f099e02b4335848081830ae45e240ad806a307c5bf8c230a7a0c5c51d845b17ee133c3118635061a30440238d1707d20d7c5f5839305fe2f14067820f0802100c1ab8207001e030460b4035819600d406880ac8197032c03bc06500ed032e0688bf7006a30845bf8c09077e03b471489c3184a08dc15b8c00806b0a340658d5d16fe302401a89bf184630940d9861d0bc633a4090c11b180103b601780d6819703b46ad80cb181103b626c83d30bad032e2068394817b345c67981b280ef06dc257406b847608e40c5402b80ee0a32012c0bd00ae336c0cd825f1bee015c0cd80f5004a00ac035885a8193314c01780b4804b336c02b800d017a066c12e8133028600bc05a83ad000200ac78180c918a60092064c057033609747818cdb001a02f40998143005e02d4000802b0306314c5f18bfb02422fca012ca3717c62de45fd8025084d02f60a18133017a097406440bd819602f418b8cdb001a03f2065c0bd062e00ac02b819b062a3c0c74b8c52817b015c05e80f5033502f602b819b001a015c66d8133027605cc07680bd0196066404684fb0d9e15e40178d01020203f2065c4d91c5e0f441d5847f093a0eca05ec51704be05240b981d90946015c0a182ca801b336c02b80cb017a00bc0a18133032600f405a800d005e065e0e8817f999631c476a8e1902fe0ca431c81ab032d064e065805719b6050c099819909da12ec2bc817307fe033205ec199007e13b41cf85d88057015c0cd825d0332336c0a1802b032608c40a180bd00ae0b440cc419399b600ac05e8057033609740cc814305a2017a015c02f017a00ac02b819b04ba03b40cc8cdb028604cc66282eb0d4a02d4545825903da064c0e4803f032d09660068e26817b00ac02b819b04ba336c0a1813304b2331406680bd007e2a2c1ad86a502360d3c16242598056015c0cd825d01da03d466d81330002096402f8b791c5e05b45cc85791a020ed40804259805e015c0cd825d01da03d40cc8cdb028604cc0c18e81046238bc0b685791a02003436782518202332a118c0c7038207142ec81ec82db05cc0b6402b805605e402b819b04ba336c0a18133005e096405e8001098608c452081ab005e290405a8ab7014a03743af40bd80ae06640a1825102ba02f212cc02b02f2015c0cd825d19b6050c09986a500be046c06682c5007e0d6c12c83cb069e2b32015c17900ae066c12e80ed0332336c1d682eb00be09bc015803f0bb2064a137c259005e331402b819b04ba336c175826f0a020c02175c0570332050c168c15d09f60b0e04681ec84b3015c0cd825d0332336c66b8955198a003408081d102ba09ba122c113022e0512117c249145d086e2cf833a839b0d1c1978c1a83230cf4168880082e3138440284310fe104e611f830680ef0034017806f00ee072c117407782e212e4006806503221a9c017825900de07340988e7102de0abc2d884071c4a023c03b80a9003e0cd4719813882e312e4737800c80df01bc006802f1ce204c425c8cd700ca1a9c082815b062a085417581710236068e662836c82e30cd408281f509a6086c0e5805f00621a12019c00d06e6094a000c001048a2cca000cb1900022c1401781a3141100061ae8b3d14f600bc019834902e20ce459a84991c1e273429c818b00021b1426684d480030d1459b834906ba2cf417983ad00020eea0d1c1a306ba2cf41a48d8d075a0b0c1b3435d86a229ea1a4ca7b16760d1459b834f062a2cca122c245068b29ec1b8828d06962cf21a1ce8f0bf5091618a8b36844713ac0c541af848a088a0d1c1ab035e2c12073c0e7034606bc51642938526085a190c321026e0e8a190ca1d1ca628020d2c1a514020674501430399f60c82128c15b04a10ba6025837b0c250b4621787fc859707b40cc42c983aa0744157811b1c4606e205dc1490a6602ea163ca6d0a7a29aa11ec4df170904de11e8136834b06ac0d28afe839f10840dd81ce83af06ec706408d83ae023433b40ad858e308c0568c2a858f0b1c604834718150b1e1a1862682f705ec10a42c598fa2e6c1198c3483b3076423f42b9804e0c0a15bc3d709b23a6a14cc437021a057c08f428d84a60032142c48905d109e62d2801884b30e24006424f94a2293c1a589f483f30c54187817f999631c41a6817f157e2a2c6c683d9078a0f1c5638acd081a29ea0bfc639032e02940bf848b06a23a9c635419797260d445ce417f98ce3174242817e82031ad44aa83f6815f02bc127893103f102be0578101103609ec40741018b4e02bc1358bc2815f093c3b7825910620e04057881b02020ae441a410184b220c4057881b049e1dbc0a78595085e0bf4325864d0baa172c3dc806107f61a04058882d104e04b43418101056a036c0cb425984b234d441a4259815e206c12c8d73049e1dbc04588330b2612ac26386630b9a1f9c3dc4259904e02bc73f881a815f02bc127876f029e096416886090cae169469a8ec3106a20bc34a8832815f093c3b78831011a00341fd882d0a0e02bc41a859f057614a424881490aca1a1c20f88290cc102be127876f015e096640782a900ca20d2127c95515b620c412782cd04b209fc35a883307f6)))) (q (q (ReplayFast.packedGroup 6 0x3ec5a940c381520c4c07f8a5a815300bc18d40a3827e314a034c069048208a458b4097870e3662037c03d122100561738015032e01bc5268cc51a21005676a8ccb061e31c4053809706c233dc297812502fe10440e2814b05b600540808cc508bd025e6388ccb1daa029c66c8097018e07442078cc50d9e040421980911aca0e3a037c06f19963b541878c71063a0dc4053841f0ada06640548cd903a60a84063842101460e3435982bd02a60bf474186470c521f6c16080e706a212ac4fa8ac11536030c55040c785c239bc1c740a98712335c210406f814e02a403784768153019470740a780560d3200cc02b0bb219c400c80c7024d00661c580a7003233942d38334814f0a6c338838b005604242ec80a9066a169c737851f04220874001868f0012103c31984a701b606fc05340a98212176478185090b1202a42db826502661b6405a845d18a603a606e8222818f0a6c338861701ea17cc1a18637018d036e039820c814f029c36c40af8d7a064a029c02b049e0c541f0405180a60912027c051015e22440278022815f02bc6e788b8815f24c44488861015e01443cf816106e23662028c441005e3b3c0ad80511122218445c81e7015f33e408e404f8f3e07fc13f804f11720e040b3811c809f1e7c13f81ff02aa34d445d859705ae183c2e6860501d222ac027812b011202bc1c38d351176057c777846106d622dc20f831d1ad5013e13f879f03fe055469a88bb0b2e0b5c30785cd00c2036c027411d80ca22ea06dc79f01d2036c45540e983fe055403083770d01036e13f81ff02aa34d445d859705ae182c2ea806101b622dc08e82a910c1036e14c80db0d5203a414388b4823b05542cb82d70c1e181421485211b260d2c19f8dfd05dd02ee2b5856f0991020e498810080a300bc7354033858e29a2011c0510fe602ec3e583fd1006169401182a10552353c3f14023817601443f9811d0fa61f2c13883fd1006037427580830fc6053c21b87ff0c061f6473f8033055a1fac1488023063e32446ad81a8829f020c3f180510fe60ff42d48802810701443f9811d0fa61f2c13883fd100603741668283000237cc20f811b0105047608e85a501761f2c0b287e31bc6182432b814f00a21fcc2758df31d860cb20b2c11d02ca2bda0a7c0bb0f960a8415485c90fc504760288e72810702ec02887f301061d940a785f707fa200c304865718b210dc3ff854709d209e41fc87f881770194403409189761b0c2ec405192621f8c0418df504e6200c028811d100d014615d844500a1020e04187e3056a020c20a87e2803f056c09e808f0122007c08f408395b6200c7398e770b3a054404187f9005602ec02a8e8305fa0a84329816b0c22201c6f187ca823b33e43e540bb88b20dc405d8e3c81072b6c1b44025804a020a086c00b1b6d03b60f482bf03d5032e3198005041d02b62838e5680bf017c065823f01d901ae03581c080ab019402a8171083e37ca02ac41f00aa16a402a841f023a064202ac055021a10bc6fa87e10b2e1d8c13980f11006081403880ad05a904366fa8191083e0154086811d856a03aa086c8070ece1f9430c83991b7e141c1cb8e571a4e1fb202ac1a102e2064402a86c10c3214cc72c4055834206440b8841f085e043402a802f100603c435c810d0fc204740a883031c7a1fa42598d69020a1aca0d0c41f0b55047615089f2805b00b408e419388320b8a0c5c467031505ce3c38172831727ec2268a7081a7076c0694181998a069a0b9c851054a211a0b6c1af17c9031e29a844880d701ac063416b9106071a079c50b01e5051e27e821a8273166c16f40f781ee0522020c381008104a614a8128824309ac1e140ed8452090458140cb831602dc113805e81931b9c6b440c1885e372205ec5950b1d02ee0178262815b1314306403d805600f41b6811b007e002c026407785ee08cc0d0403789f6051a00dc7590fae08143ec400b807e002c00d800b00ee00f401f81d503a20b2415781130236045c0dc85a3005b096c0f08144801b050c2bd400b805600f401f800b03aa046c110400b99ae00140038037007a01dc00480bb017a002c06081d103c20fcc06581331ce20034064827b04fa00b4056875a819700140038037007a01dc00480bb017a002c05480c1807a07440ea807704ba044c08b8378801700f40e881bb00ee00dc0058009034e07e40608d6d03e217643b940c18aee0f0a05ec1990556070c1308e71084102ee0e88475037e1bd40cc85b6815b04e41d480a5047a08a4544407780ee335c01f801b00ee00f410f407785060cd401e803f0056074401b817e80b70d8405d403599b2129411a4027804e0a343094027862e28ec01380fb1641009e6628035183e009c1d883af015a3022013c035183e2dfc03b8c21004e2fdc02d80bd184a133c24480cb09e628ec33583170c3606cc60440bd96fe01dc610802717ee016c01a8c1f01822fac0768c09017a304434483131475030603b8c211ab6384c309405b847e089411b8c2517d630041ee83a6804f03b4013802f00ee308401a831b0182048468583dd00b503066048b7f036618742f1848b018228ea090c33302d6342c19b836502da016a076c077015b3574610402780ee30840908b7f00ee308428d8c25006a307c267802f1476009c3348c231aba006a013cb7f0912) (ReplayFast.packedGroup 6 0x7e0698851109a00ac42482ed0c5618a431f86570cb6007c42985930956110c34a84c710860a840b581d2803f034c426885110920bb431486471c8634d4427401b84f6198200cc1310105005e01580208023016c104400d86fe0302005c185013d000e001893101e5000e001802b126200d400c81d1037a1454008800b03aa0a0c00680e101ee0912008c011126200d400b8003005600640e8803700ca058400d801f023204540168003005600444988035003201940b080370036007c28a802f005607440de80430506003417d814e803f311c012801e803300d4498806502c2004400181090072071467b851d0a2a33143198017000e046408a80530b420a0c074801901d9014e00b806502c200ac0338127066203a40738100807324c40328161006e006c01a8011005633143198c4703a6001c08081bf031e06a201bc11f193d00d628d8002803704240b982a70552006c10180b4804b04240b7819e802f0f9c03c400d85060424032816100560404074800b021a0744072800d02d20752008c011002e000c01282811bea00d408083f900f5004600b85a50006009414080231bea004408040358b4a37141858d7480230fe46ba82f10021005e00b830d0046000c0128281010637141fd8010802f0c340018025050202446e28016804b000c4988282802f0fec03d40118fbe08140674005843200440cd40039262000c0328161000a00d408482890bb207ac0f781b1027a04d40a18379066a044c07a8df700a6005a00cc6510201005e08780230036005c3f085e507fa0e6c0804017802e081406140038006145c0328109000a0a2401b811302ca040429384d90242014c0f280dd00020fe41fe800b019a03bc0af87f68007042400281eb03d2000c0a1802b02020f0406e8001198a0742002c01900ae18cc0e280050336335c08482af00721b242f9808d004a13ec13e827b02e2040201cccd700ae01940b08019055e04240e28cf7198a060c01c80e90202056c1f389d501ce0c6a02bccd70056015c0ae81d080af00ac0e881bf022600640f081e3037e06f40848505023a37dc0b0805700be03a4080839d0ca20b8c0a5831506d5015e0058245022e015c0834019805607544988109005600e40c18cc503a606ec0ae806b02b60064080408d811a0b0c4ae850904c9020e780808280f705d403d8201014505d60ff8203113105c61fc87de82b719ec0c186c907c9014e0178181000203ec029409182b604c474440038006024200ac015093d006e00a801a80b7000c02d40a1802a02820b7c015039d05ae00a81d682cb000c0ec4161802a11720adc01505e9053e001847a821f005408740df802a037a01dc0150075053600a822c829700540fb4149802a0dba0a2c01503bd04fe00a82b082630054358412780060caa08fc0030a61047600181dc8227000c23f4109802a314a082c01504e503de001860081eb000c34740f3802a1082073c0151cd90386001853681b700543bb40d7802a1e0a069c0150ef1034600a877e819f00543b040c7802a1d52061c0150ead02d600a8788815300543b440a5802a1e82051c0150f49026e00a8790813300543bd408f802a1e02041c0150ec501ee00a878c80eb00541c74073802a1eba037c0150f4d016600a87928007000c00ac01504a501160398d8c806b06ec5d48c9e802f082c13682a3051637fa00ac0170a2a14244988014803f0f940804015866a01940158315005e005200bc065003e00d41d2802b005e0414203808f006a005c0988e71049a056c00f888712620c54022843b064a31c410a83c0808b01941c684471df614cc037841c806b00bc098810502b608544988017005e101c0ad801f1ce200ac18a8267066a31c401a897b03a610ec207811b0776094200bc02f080e023c0988e7102de0934082815b126200ac03a82830a3a052400b8199008a074c13480590c6501d62c08579005e101c04781311ce205bc126810502b624c4015828302f609a407381f50af201d40e886330012053203cc29b020101be1c48326803f00ac443802f026239c418a815b080e093408f808f003e01bc16c404987fa224a00bc175002e085a022c389062a00bc05a821306da023c14940178a623672007c96500f60c9403c897b028a003c00b80f6807b12ac0644033807a00cc0c18317008a061c04d80d1066600fc0138117022624c466d8e5d028a085429d829f01c2020a022c033007a028c01f82f90136060c28d803f19b601140f980d1066600ac052831707b6395402483bd013206ac0134045819e095c339804501a5028e051803c814b35742b340a3862e060c0c3409b804e0c5c0c1809a813329ac2e38a54806700f40c1803280b300240fd4033807a009c01780d70056146c49880590356283c5368249076e0f242ef82850caa299c5368101079e00cc1ac4059961a03ec50f403d8056329c05282530006009c01e84e71b8633dc25e80a3037e05740e281dd048632a41ef8c82807b02a405282530006016418480c7007a026466280a28133026414480f308fd028e01380a90186318428d82530b72342c14080a2818f02a418980c714b50166054805901b5039e01e817681b700ac05282890132174a052c0c318c200ac28d848301b62eac05480270626334c52d8bd50cea029456e40db81520c4c52d8cc5018f)) (q (ReplayFast.packedGroup 6 0x45d7400580560012007c51b0076331400d400b9262002c0a88003001e004400a800b0026004602b8010802b008c02a83830079003e01580650006003a008c00d020a002c0a880650046015400880f1100a01c400c80c88023002c13d866119f20582003c02f002a001c001802b03aa002608d805e800f3314015801d000600ec00686330012001c28b80290022012a00ec0030076144400dc0090019005600180fc801f037c01a400b8016008401380210016019400d804880170194007800b113600c4010802502ae0af40018015029a01fc01980bd0c9a172c016806107f602cc058889511321c44040801d010a02242558041103a0c7400f400b8062008401280650006003c00a8033004200940ab806500fe0af40a682fd0c9a19642e586470c7a192c2fe8003001e005403080b1010a04ac0968089015a0e4401b889f113a207c40a86d5003e21ec2b882e304ee002c12a403799e2102c05d88a4806705340ab807f057a0bf432685cb005a01d4019806101661a04040888511161c2400e4031800600ac21d805e804b0194012401d9be2191c31e852106720d441ba8d6b003a01b41dc8354804b016400d809a8043003c03288a30036228200fc4bd00560dac2b48149062202aa007cd99070e00940af85a51be6003c001802b0095006e0018042802b005403287e4802b00ac00180470045004e154800d801a004c6e7801e8027003404b800d00ae165c00a800d002636646f98371083e0084045801b052e008a00dc01302aa006a010c01302aa216400dc20500790056006805700560a9400982a1002a211c1028046802b00340af85a5021636ec08f8c9f1d72377c25f824b00fa02840944013801a24c400f808f018e09fc001801302a2014c69a80d7005612ac14e8c75070e0262009c931021209ac0068931003e054469a80d7011e36641c3829d013100360328013002a00ac02689310062004c01b80db002600fc498801f02b2019406b8015054a148c006401380ca006c00980151262018a009c013126200c400f8053007e059c409401b802624c4018803f002a006c25a8813004212ac47b4021885e00fa00dc013126200c401f8157002a006c36a88128037004c4988031007e055c00a80531b6a10bc00d401380ce008420f82b500ca03ac009402180ca007c01f8015040a019c217802b006a013c43183530041013e032806901ae017401f801500a624c400f81591dd2192432b804f05420abc2a480da809f013c03480a900ca035c02e803f002a014c498801f02b23ba432486570056074c0dd80db054a1522034c05d007e00540298931003e056477486530c22013c03481390f6501a602e8067807e00540298931003e056477486530c2206346c18065006e09fc16e404f809e01761d6806501c5013e00a84b5007e019402780d70006054c36a404f802a12d401f81fd163d00b602e802c802b04fc00a8931003d005606a803f002a009e1fe804e802b0b3401f802b002a051c05c8dbf10ee04ec099883f0876048c1508102802b00fc166886f0846000c097883f002a009a031c01f031a183432c805305a500fe43980d10f92080c015803500ca00fa029c3711b3204fa026c04701ad010e25580528077000c02140298086184a010c3ad0036008401d8aa51562013453b851b07b60f4c55a8aa9155e133c26a8029005e27c2026c319092500ee02b8065028a009a010c41f0099006e135805700ca335c00d88a304f621d200dc26b19ae006c02b8065004222941c280270076005444d403b804201941358cd710fe09c4010826b19ae007a010c06504f609d4420827f0042009c02b8065002a186200dc05700ca01cc00d83fd0149008602b80650289006e0328057028a0194498805900ae009c06b807300360fec037850700ea008401d404d808600ac02640578b4a3b0c6cc815f08c60e1c007802b00ae012e021804a80bf010c02640579b9e01940b04047895600d2021c053008600bc6ae8315004e0d2c4f880fb14ed010e18a802706960d1c55840178492010a004c00901b2072c02380431996090402f400980ae005c31980090056074c0fd80cb00560ba40b140178086005c123802b038a03e200bc01700bf2c7402dc35114ed015e021834100d2005c1a8809280a700ac01a40438086303c015803506a22ad2023c035002e072c06c40438056010c18a802706962ad2002c28f04ae001201fc875095621ca01cc17902da1a6c11580b6806b00d40178a3c806b00e401a8043007e0c5417c8d5d061a009c1ea8c2b039a02bc0e84043964600bc07d8a3c806b303401c8b83091600d45918d870c3a178c5c1848b005205f417281ad185e146c5fc4035808630bc60680391706122c559804b009a00d40d9861d0bc6046c6018063057211945f68bc71c422fe2021cc0d00722e0c6a183c50c2a18742d686310bc602fc5fc8613009601340218c27099e0c3c609804707d20bfc1c980950645010e09281d08073005c07f8bf8806b0f141d88c2f081a309a016c08701610006124800080430c146f3401f80420d5c01580d310a20df4016884b00ca214c00f8df5109e01d4255842f1985007e016884b00420d5c21d801e805b00b41fe884e805b00841ab801f004b10dc6f940219092025c084884f10a2034c01084ab085e23da010c06510a5) (q (ReplayFast.packedGroup 3 0x60158007001600340048001005e05e40d5851b028227bc01d8351056500260058001001a002428d80390022336c0bc801300a20662009c1d103c20912008c001005e05e403b40098a360004017817907da06ac2e74001807600040bc836c80030004002c02b00060022000c0010a36001a000c179000200340088045002a06ac0028012802b00340158035002e016a009c02f02f202740ce822f0349004600681790006199a000c001005600bc0bc804500220c840d580c4800300040064011805e06d40c485e100220eb430d81ad014e004c31b83ba80270444167819480230eb40c580ab0c6e1eea000c179026e) (ReplayFast.packedGroup 1 0x3802f0002068c00280018002000c00740018006000407d80088003000458040099432))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19171 : (runProg 6 (evenMask 217) (s19171,get4 s19171 0) p19171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h70 h76 h78 h86 h88 h90 h100 h102 h108 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2693 100) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19171 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5306 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1200,Z6731,Z1200,Z1200⟩,⟨Z2295,(R Z7515 u88 88),Z2295,Z2295⟩,Z3591⟩,⟨⟨(R u38 Z260 38),Z5658,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u124 Z1427 124),(R Z6893 u70 70),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2546 49),Z7689,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3881⟩,⟨⟨(R u12 Z586 12),(R Z6078 u70 70),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R Z1788 u36 36),(R Z7039 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3018,Z4466⟩,⟨⟨(R Z889 u22 22),Z6424,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u38 Z2045 38),(R Z7211 u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u127 Z3254 127),(R (R Z4823 u90 90) u120 120)⟩⟩,⟨⟨⟨Z35,Z5460,Z35,Z35⟩,⟨Z1287,Z6762,Z1287,Z1287⟩,⟨Z2349,(R Z7548 u88 88),Z2349,Z2349⟩,Z3647⟩,⟨⟨Z349,(R Z5747 u120 120),Z349,Z349⟩,⟨Z1500,(R Z6934 u70 70),Z1500,Z1500⟩,⟨(R u113 Z2743 113),Z7746,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z4036⟩,⟨⟨(R u78 Z720 78),Z6132,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1911,(R Z7088 u88 88),Z1911,Z1911⟩,(R u63 Z3127 63),(R Z4544 u120 120)⟩,⟨⟨Z973,Z6500,Z973,Z973⟩,⟨Z2125,Z7240,Z2125,Z2125⟩,(R u127 Z3293 127),Z4888⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5520 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,Z6806,Z1304,Z1304⟩,⟨(R u78 Z2387 78),Z7589,(R u78 Z2387 78),(R u78 Z2387 78)⟩,Z3738⟩,⟨⟨Z406,(R Z5954 u70 70),Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6973 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2880 u52 52),Z7817,(R Z2880 u52 52),(R Z2880 u52 52)⟩,(R Z4250 u84 84)⟩,⟨⟨(R u79 Z750 79),Z6200,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1935 38),Z7118,(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z3197,(R Z4682 u120 120)⟩,⟨⟨(R u86 Z1058 86),Z6564,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2148 44),(R Z7308 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3359,(R (R Z5223 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5569 u90 90) u120 120),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1388,Z6846,Z1388,Z1388⟩,⟨(R Z2502 u108 108),Z7645,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3830⟩,⟨⟨(R u78 Z492 78),(R Z6032 u70 70),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1657 u88 88),(R Z6997 u70 70),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2955 113),(R Z4378 u90 90)⟩,⟨⟨(R u79 Z792 79),(R Z6354 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2006,Z7157,Z2006,Z2006⟩,Z3225,(R Z4778 u84 84)⟩,⟨⟨Z1167,Z6652,Z1167,Z1167⟩,⟨(R Z2183 u108 108),Z7446,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3495,(R Z5264 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5418 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,Z6736,Z1235,Z1235⟩,⟨Z2316,(R Z7524 u88 88),Z2316,Z2316⟩,Z3615⟩,⟨⟨(R u15 Z308 15),(R Z5729 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1465,(R Z6904 u70 70),Z1465,Z1465⟩,⟨(R u49 Z2550 49),Z7696,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3992⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z6096 u70 70),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1817 u115 115),Z7043,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u127 (R u124 Z3051 124) 127),Z4521⟩,⟨⟨Z934,Z6448,Z934,Z934⟩,⟨(R u100 Z2063 100),Z7216,(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u127 Z3258 127),Z4838⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5484,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1292,Z6767,Z1292,Z1292⟩,⟨(R u38 Z2356 38),(R Z7556 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3680⟩,⟨⟨Z369,Z5819,Z369,Z369⟩,⟨Z1513,(R (R Z6949 u70 70) u88 88),Z1513,Z1513⟩,⟨Z2753,Z7753,Z2753,Z2753⟩,(R Z4194 u84 84)⟩,⟨⟨(R u15 Z728 15),Z6148,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1922 u102 102),Z7096,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3152 127),Z4628⟩,⟨⟨Z981,Z6528,Z981,Z981⟩,⟨Z2134,Z7249,Z2134,Z2134⟩,(R u127 Z3300 127),Z4894⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5534 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1308,Z6816,Z1308,Z1308⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7596,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3759⟩,⟨⟨(R u1 Z426 1),Z5964,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6978 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2884 u52 52),Z7842,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z4326⟩,⟨⟨(R u79 Z755 79),Z6232,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1939 38),Z7124,(R u38 Z1939 38),(R u38 Z1939 38)⟩,Z3201,(R Z4698 u120 120)⟩,⟨⟨(R u86 Z1111 86),Z6576,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 Z2152 44),(R Z7319 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3392,(R (R Z5231 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5574 u90 90) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1393,Z6865,Z1393,Z1393⟩,⟨(R u49 Z2509 49),Z7651,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3847⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z6046 u70 70) u88 88),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7007 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2965,(R Z4404 u90 90)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6370 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2025,Z7172,Z2025,Z2025⟩,Z3229,(R Z4799 u90 90)⟩,⟨⟨(R Z1176 u88 88),Z6710,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2191 44),(R Z7492 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3501,(R Z5288 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5428 u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1259,Z6742,Z1259,Z1259⟩,⟨Z2329,(R Z7532 u88 88),Z2329,Z2329⟩,Z3619⟩,⟨⟨(R u79 Z331 79),(R Z5735 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1480,(R Z6910 u70 70),Z1480,Z1480⟩,⟨(R u49 Z2707 49),Z7711,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z4006⟩,⟨⟨(R u79 Z660 79),Z6106,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1851 100),(R Z7054 u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u124 (R u116 Z3099 116) 124),Z4529⟩,⟨⟨Z940,Z6468,Z940,Z940⟩,⟨Z2083,Z7227,Z2083,Z2083⟩,(R u127 Z3263 127),(R Z4856 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5490,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1296,(R Z6779 u88 88),Z1296,Z1296⟩,⟨(R u38 Z2365 38),Z7567,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3697⟩,⟨⟨Z378,(R Z5832 u120 120),Z378,Z378⟩,⟨(R u86 Z1535 86),(R (R Z6955 u70 70) u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2806,Z7764,Z2806,Z2806⟩,(R Z4210 u84 84)⟩,⟨⟨(R u79 Z742 79),Z6170,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1927 38),Z7107,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u127 Z3163 127),Z4646⟩,⟨⟨Z1023,Z6538,Z1023,Z1023⟩,⟨(R u44 Z2138 44),Z7265,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3324,(R Z4902 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5539 u90 90) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1355,Z6827,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7611,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3763⟩,⟨⟨(R u65 Z441 65),Z5988,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1627,(R Z6983 u70 70),Z1627,Z1627⟩,(R u49 Z2921 49),Z4350⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z6248,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u38 Z1943 38),Z7129,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3215,(R Z4726 u120 120)⟩,⟨⟨(R (R u86 (R Z1125 u70 70) 86) u88 88),Z6608,(R (R u86 (R Z1125 u70 70) 86) u88 88),(R (R u86 (R Z1125 u70 70) 86) u88 88)⟩,⟨Z2168,Z7341,Z2168,Z2168⟩,Z3417,(R Z5240 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5580 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u12 Z1397 12),Z6879,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u49 Z2515 49),Z7665,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3861⟩,⟨⟨(R u79 Z555 79),(R Z6056 u70 70),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7014 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2988 u60 60),(R Z4420 u90 90)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6394 u88 88),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2030,Z7181,Z2030,Z2030⟩,(R u63 Z3241 63),Z4809⟩,⟨⟨Z1181,(R (R Z6717 u70 70) u88 88),Z1181,Z1181⟩,⟨(R Z2238 u108 108),(R Z7501 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3536,(R Z5294 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5456,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1282 u90 90),(R Z6750 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2344,(R Z7542 u88 88),Z2344,Z2344⟩,Z3637⟩,⟨⟨(R u79 Z341 79),(R Z5740 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1495,(R Z6919 u70 70),Z1495,Z1495⟩,⟨(R u113 Z2732 113),Z7739,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z4026⟩,⟨⟨(R u78 Z713 78),Z6120,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z7083 u88 88),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u124 Z3110 124),Z4536⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z6490,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2110,Z7232,Z2110,Z2110⟩,(R u63 Z3272 63),(R Z4880 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5507 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1300,(R Z6796 u88 88),Z1300,Z1300⟩,⟨Z2380,Z7581,Z2380,Z2380⟩,Z3729⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z5847 u120 120),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u78 Z1542 78),(R Z6962 u70 70),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u127 Z2846 127),Z7792,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4238 u84 84)⟩,⟨⟨(R u79 Z746 79),Z6188,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1931 38),Z7112,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3177,(R Z4664 u120 120)⟩,⟨⟨(R Z1048 u22 22),Z6546,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2144,Z7276,Z2144,Z2144⟩,Z3341,(R Z5215 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5563 u90 90) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1370,Z6840,Z1370,Z1370⟩,⟨Z2454,Z7639,Z2454,Z2454⟩,Z3823⟩,⟨⟨Z455,Z6008,Z455,Z455⟩,⟨Z1644,(R Z6992 u70 70),Z1644,Z1644⟩,(R u113 Z2946 113),(R Z4360 u120 120)⟩,⟨⟨(R u15 Z768 15),Z6304,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1978,Z7135,Z1978,Z1978⟩,Z3221,(R Z4772 u84 84)⟩,⟨⟨Z1130,Z6628,Z1130,Z1130⟩,⟨Z2179,Z7382,Z2179,Z2179⟩,Z3465,(R (R Z5255 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5601,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1405,(R Z6888 u70 70),Z1405,Z1405⟩,⟨(R u113 Z2536 113),Z7677,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3874⟩,⟨⟨(R u12 Z579 12),(R Z6064 u70 70),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z7025 u70 70),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u124 Z2992 124),Z4448⟩,⟨⟨Z864,Z6408,Z864,Z864⟩,⟨Z2038,(R Z7203 u88 88),Z2038,Z2038⟩,(R u127 Z3250 127),(R Z4815 u90 90)⟩,⟨⟨Z1190,(R Z6723 u70 70),Z1190,Z1190⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z7510 u88 88),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3555,(R (R Z5300 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5307 u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1201,Z6732,Z1201,Z1201⟩,⟨Z2300,(R Z7520 u88 88),Z2300,Z2300⟩,Z3593⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z5660 u120 120),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6899 u70 70),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2547 49),Z7690,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3885⟩,⟨⟨Z618,(R Z6086 u70 70),Z618,Z618⟩,⟨(R Z1789 u36 36),Z7040,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3037 63),Z4472⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6434,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z2046 38),(R Z7213 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u127 Z3255 127),(R Z4825 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5461 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1289,Z6763,Z1289,Z1289⟩,⟨(R u38 Z2350 38),(R Z7550 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3649⟩,⟨⟨Z353,Z5749,Z353,Z353⟩,⟨Z1501,(R (R Z6946 u70 70) u88 88),Z1501,Z1501⟩,⟨(R u113 Z2744 113),Z7747,(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4038 u120 120)⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z6136,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R Z1918 u102 102),(R Z7093 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u63 Z3128 63),Z4550⟩,⟨⟨Z975,Z6504,Z975,Z975⟩,⟨Z2130,Z7241,Z2130,Z2130⟩,(R u127 Z3294 127),Z4890⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z5521 u90 90),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1305,Z6807,Z1305,Z1305⟩,⟨(R u78 Z2390 78),Z7590,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3739⟩,⟨⟨(R u1 Z414 1),(R Z5956 u70 70),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6974 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2881 u52 52),Z7828,(R Z2881 u52 52),(R Z2881 u52 52)⟩,(R Z4314 u90 90)⟩,⟨⟨(R u79 Z751 79),Z6208,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1936 38),Z7119,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3198,(R Z4684 u120 120)⟩,⟨⟨Z1075,Z6566,Z1075,Z1075⟩,⟨(R u44 Z2149 44),(R Z7310 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3372,(R (R Z5224 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5571 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1389,Z6847,Z1389,Z1389⟩,⟨(R Z2503 u108 108),Z7646,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3831⟩,⟨⟨(R u78 Z503 78),(R Z6034 u70 70),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6999 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2956 113),(R Z4396 u90 90)⟩,⟨⟨(R u79 Z793 79),(R Z6356 u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2007,Z7162,Z2007,Z2007⟩,Z3226,(R Z4780 u84 84)⟩,⟨⟨Z1168,Z6672,Z1168,Z1168⟩,⟨(R Z2185 u108 108),(R Z7489 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3496,(R (R Z5265 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5419 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1236,Z6737,Z1236,Z1236⟩,⟨Z2318,(R Z7527 u88 88),Z2318,Z2318⟩,Z3616⟩,⟨⟨(R u15 Z309 15),Z5731,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1469,(R Z6905 u70 70),Z1469,Z1469⟩,⟨(R u49 Z2551 49),Z7697,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R Z3994 u90 90)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z6098 u70 70),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u100 Z1845 100),Z7044,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u127 Z3056 127),Z4522⟩,⟨⟨Z935,Z6452,Z935,Z935⟩,⟨Z2065,Z7217,Z2065,Z2065⟩,(R u127 Z3259 127),Z4852⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5485 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1293,Z6772,Z1293,Z1293⟩,⟨(R u38 Z2359 38),(R Z7562 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3682⟩,⟨⟨Z372,(R Z5820 u120 120),Z372,Z372⟩,⟨(R u86 Z1528 86),(R (R Z6951 u70 70) u88 88),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u38 Z2767 38),Z7755,(R u38 Z2767 38),(R u38 Z2767 38)⟩,(R Z4196 u84 84)⟩,⟨⟨(R u15 Z732 15),Z6162,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,Z7097,Z1923,Z1923⟩,(R u127 Z3153 127),Z4630⟩,⟨⟨Z982,Z6532,Z982,Z982⟩,⟨Z2135,Z7250,Z2135,Z2135⟩,Z3317,Z4897⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5535 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1311,Z6817,Z1311,Z1311⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7597,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3760⟩,⟨⟨(R u65 Z434 65),(R Z5974 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6980 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2885 u52 52),Z4328⟩,⟨⟨(R u79 Z757 79),(R Z6238 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1940 38),Z7126,(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z3209,(R Z4710 u120 120)⟩,⟨⟨(R u86 Z1120 86),Z6600,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2153,Z7322,Z2153,Z2153⟩,Z3395,(R (R (R Z5232 u84 84) u90 90) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z5576 u90 90),Z194,Z194⟩,⟨Z1394,Z6867,Z1394,Z1394⟩,⟨(R u49 Z2510 49),Z7658,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3848⟩,⟨⟨(R u15 Z531 15),(R Z6050 u70 70),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7009 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2984,(R Z4408 u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6374 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2027,(R Z7174 u88 88),Z2027,Z2027⟩,(R u63 Z3232 63),Z4800⟩,⟨⟨(R Z1177 u88 88),Z6712,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2197 44),(R Z7494 u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3517,(R (R Z5289 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5430 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1260,Z6746,Z1260,Z1260⟩,⟨Z2330,(R Z7537 u88 88),Z2330,Z2330⟩,Z3620⟩,⟨⟨(R u79 Z334 79),Z5737,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1482,(R Z6911 u70 70),Z1482,Z1482⟩,⟨(R u49 Z2719 49),Z7717,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z4008⟩,⟨⟨(R u78 Z703 78),Z6108,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7066,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u124 Z3101 124),Z4530⟩,⟨⟨Z960,Z6472,Z960,Z960⟩,⟨Z2104,Z7228,Z2104,Z2104⟩,(R u63 Z3266 63),Z4858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5491 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1297,Z6791,Z1297,Z1297⟩,⟨Z2375,Z7568,Z2375,Z2375⟩,Z3703⟩,⟨⟨Z379,Z5839,Z379,Z379⟩,⟨(R u78 Z1536 78),(R (R Z6957 u70 70) u88 88),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u63 Z2814 63),Z7765,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4212 u84 84)⟩,⟨⟨(R u79 Z743 79),Z6172,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1928 38),Z7108,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u127 Z3164 127),Z4652⟩,⟨⟨Z1037,Z6540,Z1037,Z1037⟩,⟨(R u44 Z2139 44),Z7266,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3325,(R (R Z5208 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5541 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,Z6828,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7614,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3764⟩,⟨⟨(R u65 Z446 65),Z5990,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1629,(R Z6984 u70 70),Z1629,Z1629⟩,(R u49 Z2932 49),Z4354⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6252,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u38 Z1944 38),Z7130,(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z3217,(R Z4769 u84 84)⟩,⟨⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),Z6614,(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,⟨Z2169,Z7354,Z2169,Z2169⟩,Z3420,(R (R Z5244 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5581 u90 90) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1399,Z6883,Z1399,Z1399⟩,⟨(R u49 Z2524 49),Z7669,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3866⟩,⟨⟨(R u79 Z556 79),(R Z6058 u70 70),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,(R Z7015 u70 70),Z1712,Z1712⟩,(R Z2989 u60 60),Z4426⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6398 u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2032 38),Z7186,(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u63 Z3247 63),(R Z4810 u120 120)⟩,⟨⟨Z1187,(R Z6718 u70 70),Z1187,Z1187⟩,⟨(R Z2240 u108 108),(R Z7502 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3542,(R (R Z5295 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5457,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1283 u90 90),Z6751,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2345,(R Z7544 u88 88),Z2345,Z2345⟩,Z3639⟩,⟨⟨(R u79 Z343 79),Z5742,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1496,(R Z6920 u70 70),Z1496,Z1496⟩,⟨(R u113 Z2733 113),Z7741,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z4028⟩,⟨⟨(R u78 Z716 78),Z6124,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z7084 u88 88),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R u124 (R u116 Z3112 116) 124),Z4538⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6492,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2112,Z7234,Z2112,Z2112⟩,(R u63 Z3273 63),Z4883⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5510 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1301,(R Z6799 u88 88),Z1301,Z1301⟩,⟨(R u78 Z2381 78),Z7584,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3730⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z5851 u120 120),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6965 u70 70),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u127 Z2847 127),Z7801,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4240 u84 84)⟩,⟨⟨(R u79 Z747 79),Z6192,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1932 38),Z7114,(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z3185,Z4672⟩,⟨⟨(R u86 Z1051 86),Z6548,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2145,Z7277,Z2145,Z2145⟩,Z3352,(R Z5218 u84 84)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z5566 u90 90),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1375,Z6841,Z1375,Z1375⟩,⟨(R u44 Z2465 44),Z7642,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3826⟩,⟨⟨Z459,Z6022,Z459,Z459⟩,⟨(R Z1653 u88 88),(R Z6993 u70 70),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2947 113),Z4366⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z6308,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z2001,Z7136,Z2001,Z2001⟩,Z3222,(R Z4773 u84 84)⟩,⟨⟨Z1142,Z6632,Z1142,Z1142⟩,⟨Z2180,(R Z7404 u88 88),Z2180,Z2180⟩,Z3488,(R Z5260 u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5603,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u12 Z1406 12),(R Z6889 u70 70),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u113 Z2537 113),Z7683,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3875⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z6070 u70 70),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1765,(R Z7032 u70 70),Z1765,Z1765⟩,(R u124 Z2994 124),Z4454⟩,⟨⟨(R Z885 u22 22),Z6410,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2039,(R Z7204 u88 88),Z2039,Z2039⟩,(R u127 Z3251 127),(R Z4818 u90 90)⟩,⟨⟨Z1191,(R Z6727 u70 70),Z1191,Z1191⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z7511 u88 88),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3566,(R Z5302 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5309 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1202,(R Z6734 u88 88),Z1202,Z1202⟩,⟨Z2303,(R Z7521 u88 88),Z2303,Z2303⟩,Z3613⟩,⟨⟨Z300,Z5727,Z300,Z300⟩,⟨Z1452,(R Z6900 u70 70),Z1452,Z1452⟩,⟨(R u49 Z2548 49),Z7691,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R Z3982 u84 84)⟩,⟨⟨(R u15 Z634 15),(R Z6088 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1796 100),Z7041,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 (R u124 Z3045 124) 127),Z4482⟩,⟨⟨Z917,Z6442,Z917,Z917⟩,⟨Z2050,(R Z7214 u88 88),Z2050,Z2050⟩,(R u127 Z3256 127),Z4827⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5463,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1290,(R Z6765 u88 88),Z1290,Z1290⟩,⟨Z2351,(R Z7551 u88 88),Z2351,Z2351⟩,Z3651⟩,⟨⟨Z365,(R Z5751 u120 120),Z365,Z365⟩,⟨Z1504,(R (R Z6947 u70 70) u88 88),Z1504,Z1504⟩,⟨(R u113 Z2745 113),Z7750,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4040 u120 120)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z6140,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R Z1919 u102 102),(R Z7094 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u63 Z3140 63),Z4552⟩,⟨⟨Z976,Z6508,Z976,Z976⟩,⟨Z2131,Z7244,Z2131,Z2131⟩,(R u127 (R u124 Z3296 124) 127),(R Z4891 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5525 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1306,Z6808,Z1306,Z1306⟩,⟨(R u78 Z2393 78),Z7591,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3756⟩,⟨⟨(R u1 Z415 1),Z5960,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6975 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2882 u52 52),Z7832,(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z4318⟩,⟨⟨(R u79 Z753 79),Z6212,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1937 38),Z7120,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3199,Z4692⟩,⟨⟨(R u86 Z1107 86),Z6568,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u44 Z2150 44),(R Z7313 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3375,(R (R Z5228 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5572 u90 90),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1390,Z6861,Z1390,Z1390⟩,⟨Z2504,Z7648,Z2504,Z2504⟩,Z3832⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6036 u70 70),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7000 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2958 113),(R Z4398 u90 90)⟩,⟨⟨(R u79 Z794 79),(R Z6362 u88 88),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,Z7168,Z2015,Z2015⟩,Z3227,(R (R Z4781 u84 84) u120 120)⟩,⟨⟨Z1171,Z6694,Z1171,Z1171⟩,⟨(R Z2186 u108 108),(R Z7490 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3498,(R Z5267 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5420 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1247,Z6738,Z1247,Z1247⟩,⟨Z2319,(R Z7529 u88 88),Z2319,Z2319⟩,Z3617⟩,⟨⟨(R u15 Z320 15),Z5732,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1470,(R Z6907 u70 70),Z1470,Z1470⟩,⟨(R u49 Z2610 49),Z7706,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3998⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z6100 u70 70),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7046,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u127 Z3057 127),Z4524⟩,⟨⟨Z938,Z6456,Z938,Z938⟩,⟨(R u100 Z2074 100),Z7220,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u127 Z3260 127),Z4853⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5488,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1294,Z6777,Z1294,Z1294⟩,⟨Z2360,(R Z7563 u88 88),Z2360,Z2360⟩,Z3684⟩,⟨⟨Z374,Z5824,Z374,Z374⟩,⟨(R u78 Z1529 78),(R (R Z6952 u70 70) u88 88),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u86 Z2788 86),Z7757,(R u86 Z2788 86),(R u86 Z2788 86)⟩,(R (R Z4198 u84 84) u90 90)⟩,⟨⟨(R u15 Z735 15),Z6164,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1925 38),Z7100,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u127 Z3154 127),Z4634⟩,⟨⟨Z984,Z6534,Z984,Z984⟩,⟨Z2136,Z7255,Z2136,Z2136⟩,Z3318,(R Z4898 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5537 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,Z6819,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7604,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3761⟩,⟨⟨(R u65 Z437 65),Z5980,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1606,(R Z6981 u70 70),Z1606,Z1606⟩,Z2912,Z4342⟩,⟨⟨Z758,Z6242,Z758,Z758⟩,⟨(R u38 Z1941 38),Z7127,(R u38 Z1941 38),(R u38 Z1941 38)⟩,Z3211,(R Z4712 u120 120)⟩,⟨⟨(R (R u86 (R Z1123 u70 70) 86) u88 88),Z6602,(R (R u86 (R Z1123 u70 70) 86) u88 88),(R (R u86 (R Z1123 u70 70) 86) u88 88)⟩,⟨Z2156,Z7324,Z2156,Z2156⟩,Z3397,(R (R Z5234 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5577 u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1395,Z6868,Z1395,Z1395⟩,⟨(R u49 Z2511 49),Z7660,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3849⟩,⟨⟨(R u79 Z550 79),(R Z6052 u70 70),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7010 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2986 u60 60),(R (R Z4410 u90 90) u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6380 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2028,Z7176,Z2028,Z2028⟩,(R u63 Z3234 63),Z4802⟩,⟨⟨(R Z1179 u88 88),(R Z6713 u70 70),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2236 u108 108),(R Z7499 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3519,(R Z5291 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1274,Z6747,Z1274,Z1274⟩,⟨Z2342,(R Z7538 u88 88),Z2342,Z2342⟩,Z3632⟩,⟨⟨(R u79 Z335 79),Z5738,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1490,(R Z6915 u70 70),Z1490,Z1490⟩,⟨(R u113 Z2727 113),Z7729,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z4018⟩,⟨⟨(R u78 Z707 78),Z6112,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7080,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u124 (R u116 Z3106 116) 124),Z4532⟩,⟨⟨(R Z964 u84 84),Z6486,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2107,Z7229,Z2107,Z2107⟩,(R u63 Z3267 63),Z4877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5493,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1298,(R Z6793 u88 88),Z1298,Z1298⟩,⟨Z2377,Z7574,Z2377,Z2377⟩,Z3704⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z5840 u120 120),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R (R Z6958 u70 70) u88 88),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨(R u63 Z2815 63),Z7768,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4230 u84 84)⟩,⟨⟨(R u79 Z744 79),(R Z6178 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1929 38),Z7110,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u127 Z3165 127),Z4656⟩,⟨⟨Z1038,Z6542,Z1038,Z1038⟩,⟨(R u44 Z2140 44),Z7270,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3327,(R Z5209 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5560 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1366,Z6832,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7617,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3765⟩,⟨⟨(R u65 Z449 65),Z5992,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1630,(R Z6986 u70 70),Z1630,Z1630⟩,(R u113 Z2940 113),Z4356⟩,⟨⟨(R u15 Z766 15),Z6290,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1945 38),Z7131,(R u38 Z1945 38),(R u38 Z1945 38)⟩,Z3218,(R (R Z4770 u84 84) u90 90)⟩,⟨⟨(R (R u86 (R Z1128 u70 70) 86) u88 88),Z6616,(R (R u86 (R Z1128 u70 70) 86) u88 88),(R (R u86 (R Z1128 u70 70) 86) u88 88)⟩,⟨Z2171,Z7355,Z2171,Z2171⟩,Z3434,(R Z5246 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5583 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u12 Z1400 12),(R Z6884 u70 70),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u113 Z2534 113),Z7671,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3868⟩,⟨⟨(R u79 Z557 79),(R Z6060 u70 70),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u36 36),(R Z7018 u70 70),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2990,Z4438⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6400 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2033 38),(R Z7188 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z3248 127),Z4812⟩,⟨⟨Z1188,(R Z6719 u70 70),Z1188,Z1188⟩,⟨Z2241,(R Z7504 u88 88),Z2241,Z2241⟩,Z3547,(R Z5297 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1285 u90 90),Z6752,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,(R Z7545 u88 88),Z2347,Z2347⟩,Z3641⟩,⟨⟨(R u79 Z344 79),(R Z5744 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1497,(R Z6922 u70 70),Z1497,Z1497⟩,⟨(R u113 Z2738 113),Z7742,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z4030⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z6128,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1871,(R Z7085 u88 88),Z1871,Z1871⟩,(R u124 (R u116 Z3115 116) 124),Z4540⟩,⟨⟨Z971,Z6494,Z971,Z971⟩,⟨Z2115,Z7236,Z2115,Z2115⟩,(R u63 Z3274 63),Z4885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5514 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1302,(R Z6804 u88 88),Z1302,Z1302⟩,⟨(R u78 Z2384 78),Z7587,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3733⟩,⟨⟨(R Z404 u88 88),(R Z5857 u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6970 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2852 127),Z7806,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨(R u79 Z748 79),Z6194,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1933 38),Z7116,(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3194,Z4676⟩,⟨⟨(R u86 Z1052 86),Z6556,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2146,(R Z7293 u88 88),Z2146,Z2146⟩,Z3353,(R (R Z5219 u84 84) u120 120)⟩⟩,⟨⟨⟨Z147,(R Z5567 u90 90),Z147,Z147⟩,⟨Z1381,Z6842,Z1381,Z1381⟩,⟨Z2478,Z7643,Z2478,Z2478⟩,Z3827⟩,⟨⟨(R u12 Z475 12),Z6028,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1654 u88 88),(R Z6994 u70 70),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2952 113),(R Z4370 u90 90)⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z6310,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z2002,Z7150,Z2002,Z2002⟩,Z3223,(R Z4776 u84 84)⟩,⟨⟨Z1153,Z6640,Z1153,Z1153⟩,⟨Z2181,(R Z7410 u88 88),Z2181,Z2181⟩,Z3489,(R Z5261 u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5605 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u12 Z1408 12),(R Z6890 u70 70),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u113 Z2538 113),Z7684,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3876⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z6072 u70 70),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R Z1786 u36 36),(R Z7036 u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u124 Z3003 124),Z4456⟩,⟨⟨(R Z887 u22 22),Z6412,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2040,(R Z7205 u88 88),Z2040,Z2040⟩,(R u127 Z3252 127),(R Z4819 u90 90)⟩,⟨⟨Z1192,(R Z6729 u70 70),Z1192,Z1192⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z7512 u88 88),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3575,(R Z5303 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5311 u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1205 u22 22),Z6735,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2304,(R Z7523 u88 88),Z2304,Z2304⟩,Z3614⟩,⟨⟨(R u15 Z305 15),Z5728,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1464,(R (R Z6903 u70 70) u88 88),Z1464,Z1464⟩,⟨(R u49 Z2549 49),Z7695,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3990⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z6094 u70 70),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u100 Z1800 100),Z7042,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 (R u124 Z3050 124) 127),(R Z4502 u120 120)⟩,⟨⟨Z922,Z6444,Z922,Z922⟩,⟨(R u100 Z2061 100),Z7215,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u127 Z3257 127),(R Z4835 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5481,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1291,Z6766,Z1291,Z1291⟩,⟨(R u38 Z2353 38),(R Z7555 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3672⟩,⟨⟨Z366,Z5817,Z366,Z366⟩,⟨Z1507,(R (R Z6948 u70 70) u88 88),Z1507,Z1507⟩,⟨Z2750,Z7752,Z2750,Z2750⟩,Z4046⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z6144,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R Z1920 u102 102),Z7095,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3151 127),Z4624⟩,⟨⟨Z978,Z6512,Z978,Z978⟩,⟨Z2133,Z7247,Z2133,Z2133⟩,(R u127 (R u124 Z3297 124) 127),Z4893⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5529 u90 90) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z6811,Z1307,Z1307⟩,⟨(R Z2395 u102 102),Z7593,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3758⟩,⟨⟨(R u1 Z424 1),Z5962,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6976 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2883,Z7839,Z2883,Z2883⟩,Z4322⟩,⟨⟨(R u79 Z754 79),Z6218,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1938 38),Z7121,(R u38 Z1938 38),(R u38 Z1938 38)⟩,Z3200,Z4696⟩,⟨⟨(R u86 Z1109 86),Z6572,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u44 Z2151 44),(R Z7318 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3378,(R (R Z5229 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5573 u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1392,Z6863,Z1392,Z1392⟩,⟨(R Z2505 u108 108),Z7650,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3842⟩,⟨⟨Z512,(R Z6042 u70 70),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7001 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2961,(R Z4400 u90 90)⟩,⟨⟨Z811,(R Z6364 u88 88),Z811,Z811⟩,⟨Z2024,Z7169,Z2024,Z2024⟩,Z3228,(R Z4783 u84 84)⟩,⟨⟨Z1174,Z6696,Z1174,Z1174⟩,⟨(R Z2188 u108 108),(R Z7491 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3500,(R Z5285 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5424 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1248,Z6741,Z1248,Z1248⟩,⟨Z2326,(R Z7530 u88 88),Z2326,Z2326⟩,Z3618⟩,⟨⟨(R u79 Z328 79),Z5734,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1478,(R Z6909 u70 70),Z1478,Z1478⟩,⟨Z2700,Z7710,Z2700,Z2700⟩,Z4002⟩,⟨⟨(R u79 Z656 79),Z6104,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7052,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u127 Z3063 127),Z4528⟩,⟨⟨Z939,Z6460,Z939,Z939⟩,⟨(R (R Z2080 u102 102) u120 120),Z7226,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R u127 Z3261 127),Z4855⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5489,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1295,Z6778,Z1295,Z1295⟩,⟨(R u38 Z2362 38),(R Z7566 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3686⟩,⟨⟨Z377,(R Z5825 u120 120),Z377,Z377⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z6953 u70 70) u88 88),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z7758,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩,(R Z4202 u84 84)⟩,⟨⟨(R u15 Z741 15),Z6168,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1926 38),Z7106,(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u127 Z3162 127),(R Z4638 u120 120)⟩,⟨⟨Z987,Z6536,Z987,Z987⟩,⟨(R u44 Z2137 44),Z7256,(R u44 Z2137 44),(R u44 Z2137 44)⟩,Z3323,Z4900⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5538 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1343,Z6822,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7606,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3762⟩,⟨⟨(R u65 Z440 65),Z5984,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1617,(R Z6982 u70 70),Z1617,Z1617⟩,(R u49 Z2920 49),Z4348⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6246,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u38 Z1942 38),Z7128,(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z3212,Z4720⟩,⟨⟨(R (R u86 Z1124 86) u88 88),Z6604,(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2167,Z7336,Z2167,Z2167⟩,Z3412,(R Z5236 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5578 u90 90) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1396,Z6873,Z1396,Z1396⟩,⟨(R u49 Z2514 49),Z7663,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3854⟩,⟨⟨(R u79 Z551 79),(R Z6054 u70 70),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7012 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2987 u60 60),(R Z4418 u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6386 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z7178,Z2029,Z2029⟩,(R u63 Z3238 63),Z4806⟩,⟨⟨(R Z1180 u88 88),(R Z6714 u70 70),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2237 u108 108),(R Z7500 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3524,(R Z5292 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5440 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1280,Z6748,Z1280,Z1280⟩,⟨Z2343,(R Z7539 u88 88),Z2343,Z2343⟩,Z3633⟩,⟨⟨(R u79 Z340 79),Z5739,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1494,(R Z6916 u70 70),Z1494,Z1494⟩,⟨(R u113 Z2731 113),Z7733,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z4022⟩,⟨⟨(R u78 Z709 78),(R Z6116 u88 88),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z7082 u88 88),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u124 (R u116 Z3108 116) 124),Z4534⟩,⟨⟨(R (R Z965 u84 84) u115 115),Z6488,(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨Z2108,Z7231,Z2108,Z2108⟩,(R u63 Z3268 63),Z4879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5503 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1299,(R Z6794 u88 88),Z1299,Z1299⟩,⟨(R u78 Z2378 78),Z7577,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3706⟩,⟨⟨(R Z401 u70 70),(R Z5844 u120 120),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u86 Z1541 86),(R Z6959 u70 70),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 Z2826 63),Z7774,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4232 u84 84)⟩,⟨⟨(R u79 Z745 79),Z6184,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1930 38),Z7111,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u127 Z3166 127),Z4660⟩,⟨⟨(R Z1046 u22 22),Z6544,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2141,Z7274,Z2141,Z2141⟩,Z3335,(R Z5211 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5562 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1369,Z6837,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7632,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3774⟩,⟨⟨(R u65 Z452 65),Z6000,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1631,(R Z6990 u70 70),Z1631,Z1631⟩,(R u113 Z2943 113),(R Z4358 u120 120)⟩,⟨⟨(R u15 Z767 15),Z6292,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z7133,Z1977,Z1977⟩,Z3220,(R Z4771 u84 84)⟩,⟨⟨Z1129,Z6622,Z1129,Z1129⟩,⟨Z2172,Z7370,Z2172,Z2172⟩,Z3460,(R Z5247 u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5585 u90 90) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1402 12),(R (R Z6887 u70 70) u88 88),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u113 Z2535 113),Z7672,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3873⟩,⟨⟨(R Z562 u76 76),(R Z6062 u70 70),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u100 Z1753 100),(R Z7020 u70 70),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2991 u60 60),Z4446⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6404,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2034 38),(R Z7202 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u127 Z3249 127),(R Z4814 u90 90)⟩,⟨⟨Z1189,(R Z6721 u70 70),Z1189,Z1189⟩,⟨(R u44 Z2243 44),(R Z7505 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3553,(R Z5299 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5459,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1286 u90 90),Z6757,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2348,(R Z7546 u88 88),Z2348,Z2348⟩,Z3642⟩,⟨⟨(R u79 Z346 79),Z5746,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1499,(R Z6925 u70 70),Z1499,Z1499⟩,⟨(R u113 Z2739 113),Z7744,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z4034⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z6130,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u38 Z1873 38),(R Z7087 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u124 (R Z3120 u108 108) 124),(R Z4542 u120 120)⟩,⟨⟨Z972,Z6496,Z972,Z972⟩,⟨Z2119,Z7237,Z2119,Z2119⟩,(R u127 (R u124 Z3291 124) 127),(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5518 u90 90) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1303,(R Z6805 u88 88),Z1303,Z1303⟩,⟨Z2386,Z7588,Z2386,Z2386⟩,Z3735⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5870 u120 120),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6972 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2855 u115 115) u120 120),Z7813,(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,(R (R Z4244 u84 84) u120 120)⟩,⟨⟨(R u79 Z749 79),Z6196,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1934 38),Z7117,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3195,Z4680⟩,⟨⟨(R u86 Z1053 86),Z6562,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2147 44),(R Z7307 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3357,(R (R Z5222 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z5568 u90 90),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1387,Z6844,Z1387,Z1387⟩,⟨(R Z2501 u108 108),Z7644,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3829⟩,⟨⟨(R Z484 u14 14),(R Z6030 u70 70),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1656 u88 88),(R Z6995 u70 70),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u113 Z2953 113),(R Z4374 u90 90)⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z6352 u88 88),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z2004,Z7156,Z2004,Z2004⟩,Z3224,(R Z4777 u84 84)⟩,⟨⟨Z1154,Z6648,Z1154,Z1154⟩,⟨Z2182,Z7413,Z2182,Z2182⟩,Z3493,(R Z5262 u84 84)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5607,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u12 Z1411 12),(R Z6891 u70 70),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z7688,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,Z3880⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z6076 u70 70),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R Z1787 u36 36),Z7037,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z3016 u90 90) u114 114),(R Z4458 u120 120)⟩,⟨⟨Z888,Z6420,Z888,Z888⟩,⟨(R u38 Z2044 38),(R Z7208 u88 88),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u127 Z3253 127),(R Z4822 u90 90)⟩,⟨⟨Z1199,(R Z6730 u70 70),Z1199,Z1199⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R Z7514 u88 88),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,Z3589,(R (R Z5304 u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19171 ok19171)
