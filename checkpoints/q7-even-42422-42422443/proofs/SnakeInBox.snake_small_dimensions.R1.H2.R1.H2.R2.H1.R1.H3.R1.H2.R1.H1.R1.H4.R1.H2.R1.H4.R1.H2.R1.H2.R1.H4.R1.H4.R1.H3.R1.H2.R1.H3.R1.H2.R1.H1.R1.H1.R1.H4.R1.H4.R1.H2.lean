import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s22595 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 927820693713305616) (lf 155659) (lf 155659)) (node (lf 1482805) (lf 9298276015816687157320) (lf 1482805) (lf 1482805)) (node (lf 138003407855771) (lf 118760812396556) (lf 138003407855771) (lf 138003407855771)) (lf 2105583)) (node (node (lf 5301723147) (lf 117653516222488) (lf 5301723147) (lf 5301723147)) (node (lf 136902151184567) (lf 105014501015590) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577798375) (lf 1098959680724369428) (lf 16577798375) (lf 16577798375)) (lf 3260715)) (node (node (lf 10330428900450345598996) (lf 7379562416274619760686) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1026930679425286276) (lf 1098999268176199772) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2105585) (lf 8560172056890246201400) (lf 2105585) (lf 2105585)) (lf 3195235)) (node (node (lf 1319069) (lf 7379562420672666271798) (lf 1319069) (lf 1319069)) (node (lf 16040714439) (lf 972892977360420872) (lf 16040714439) (lf 16040714439)) (node (lf 136905775554777) (lf 1044953874094161990) (lf 136905775554777) (lf 136905775554777)) (lf 1080971125838446656))) (node (node (node (lf 1409392645) (lf 1116978477548142616) (lf 1409392645) (lf 1409392645)) (node (lf 16443154611) (lf 860288693024784392) (lf 16443154611) (lf 16443154611)) (node (lf 8389369885) (lf 7231871355800711905300) (lf 8389369885) (lf 8389369885)) (lf 17249050873)) (node (node (lf 1224996691971768328) (lf 7600869292068403839004) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 137451705688218) (lf 909832140035276850) (lf 137451705688218) (lf 137451705688218)) (node (lf 136904835899593) (lf 101159096746026) (lf 136904835899593) (lf 136904835899593)) (lf 3359035)) (node (node (lf 14698373275) (lf 9150666020136072118318) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 6567707497755597504520) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846315699) (lf 909834881834975292) (lf 16846315699) (lf 16846315699)) (lf 3309941)) (node (node (lf 100067236438150) (lf 9298023806540972556346) (lf 100067236438150) (lf 100067236438150)) (node (lf 63227757748243) (lf 828743699054886924) (lf 63227757748243) (lf 63227757748243)) (node (lf 9445854497302812360888) (lf 990907373990936658) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 981863889643962384))) (node (node (node (lf 11208302727) (lf 981883680853491736) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669479) (lf 6375833612) (lf 135802102669479) (lf 135802102669479)) (node (lf 2105505) (lf 8117396136133673811988) (lf 2105505) (lf 2105505)) (lf 3211529)) (node (node (lf 14161240211) (lf 7600923335263932383260) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 107764957872188) (lf 516155) (lf 516155)) (node (lf 8389501035) (lf 828760191998033970) (lf 8389501035) (lf 8389501035)) (lf 3195205)) (node (node (lf 121506840682645) (lf 7379562419573154644020) (lf 121506840682645) (lf 121506840682645)) (node (lf 15638143177) (lf 74774038790152) (lf 15638143177) (lf 15638143177)) (node (lf 139104933028069) (lf 1044956066809086012) (lf 139104933028069) (lf 139104933028069)) (lf 3506557)) (node (node (lf 25841409253391) (lf 927847081992372288) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262509879316) (lf 97860561813516) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16846250171) (lf 8855220860888101011472))) (node (node (node (lf 109960827576454) (lf 1135009369000722456) (lf 109960827576454) (lf 109960827576454)) (node (lf 66524816023607) (lf 134148203995148) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 972888580119150612) (lf 7852630117) (lf 7852630117)) (lf 3490073)) (node (node (lf 98966046916740) (lf 1080949679992766492) (lf 98966046916740) (lf 98966046916740)) (node (lf 17248559289) (lf 1098986074036666436) (lf 17248559289) (lf 17248559289)) (node (lf 16040911055) (lf 9002956961756329164850) (lf 16040911055) (lf 16040911055)) (lf 3457359)) (node (node (lf 1564833) (lf 8855364995867386429492) (lf 1564833) (lf 1564833)) (node (lf 7315628107) (lf 990866690986704904) (lf 7315628107) (lf 7315628107)) (node (lf 16712130803) (lf 9002920942854914785348) (lf 16712130803) (lf 16712130803)) (lf 113262784528408)) (node (node (lf 1466419) (lf 9298239982621621616704) (lf 1466419) (lf 1466419)) (node (lf 136903762043081) (lf 108856349261836) (lf 136903762043081) (lf 136903762043081)) (lf 141304224719069) (lf 9297996761853464100880)))) (node (node (node (node (lf 1138821) (lf 9298275985030361579536) (lf 1138821) (lf 1138821)) (node (lf 33538661834773) (lf 1135024762163740756) (lf 33538661834773) (lf 33538661834773)) (node (lf 1126020867820175514) (lf 1098989367538040844) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2056383)) (node (node (lf 11745222795) (lf 138546787287064) (lf 11745222795) (lf 11745222795)) (node (lf 1116998273120780468) (lf 1098983323579875366) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16040911015) (lf 882796790993616934) (lf 16040911015) (lf 16040911015)) (lf 3457327)) (node (node (lf 1269787) (lf 8855337970971087274030) (lf 1269787) (lf 1269787)) (node (lf 56630151028807) (lf 666607512983797768) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852679219) (lf 8117477220718175928376) (lf 7852679219) (lf 7852679219)) (lf 3178861)) (node (node (lf 319523) (lf 9298023804341949300790) (lf 319523) (lf 319523)) (node (lf 1695945) (lf 990910674404868104) (lf 1695945) (lf 1695945)) (node (lf 136905775325369) (lf 9003056051943247773766) (lf 136905775325369) (lf 136905775325369)) (lf 1080973874818842696))) (node (node (node (lf 1122437) (lf 927837185984806936) (lf 1122437) (lf 1122437)) (node (lf 134702591025301) (lf 891817738707189768) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353181) (lf 81371108556820) (lf 16980353181) (lf 16980353181)) (lf 17249018097)) (node (node (lf 3422724115) (lf 9150395794262824747036) (lf 3422724115) (lf 3422724115)) (node (lf 33539064504349) (lf 1098983324385181746) (lf 33539064504349) (lf 33539064504349)) (node (lf 1080992019110461640) (lf 891820483057057834) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178813)) (node (node (lf 33537319477269) (lf 7084369478396991160372) (lf 33537319477269) (lf 33537319477269)) (node (lf 57729259986953) (lf 972858892499451912) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727597867109) (lf 1044942872669356092) (lf 68727597867109) (lf 68727597867109)) (lf 3375481)) (node (node (lf 1035927981531652230) (lf 9150485882748046737466) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1089988771729391762) (lf 118757188075532) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9445854496202495295672) (lf 1098999269853921372) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 6641530507245635469328))) (node (node (node (lf 11208417415) (lf 837769590141796376) (lf 11208417415) (lf 11208417415)) (node (lf 7010591510958326464662) (lf 111057050353676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 118757188403220) (lf 1892581) (lf 1892581)) (lf 3440913)) (node (node (lf 29139004497941) (lf 9150449837458353291292) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564859) (lf 120952655151164) (lf 1564859) (lf 1564859)) (node (lf 8389501029) (lf 882803388063383602) (lf 8389501029) (lf 8389501029)) (lf 3162439)) (node (node (lf 120956816408724) (lf 8043645206227906461748) (lf 120956816408724) (lf 120956816408724)) (node (lf 1663051) (lf 972875385174114312) (lf 1663051) (lf 1663051)) (node (lf 1135043461982863588) (lf 1099005860212703292) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3408255)) (node (node (lf 11142328850567594819598) (lf 9298086860234290741312) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748167) (lf 97863783038988) (lf 119311441748167) (lf 119311441748167)) (lf 68727732084845) (lf 7084360451406527102992))) (node (node (node (lf 2885804043) (lf 981890277923356696) (lf 2885804043) (lf 2885804043)) (node (lf 4362543157) (lf 860288693830090772) (lf 4362543157) (lf 4362543157)) (node (lf 15638241477) (lf 8560235087493820203028) (lf 15638241477) (lf 15638241477)) (lf 3440925)) (node (node (lf 3691192343) (lf 9298239962830412316700) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 108858899685446) (lf 581699) (lf 581699)) (node (lf 1974385) (lf 1044932977333436466) (lf 1974385) (lf 1974385)) (lf 3539285)) (node (node (lf 1237135) (lf 1080962874132299828) (lf 1237135) (lf 1237135)) (node (lf 6241689613) (lf 7453367386077380771848) (lf 6241689613) (lf 6241689613)) (node (lf 16577880279) (lf 945863681135755332) (lf 16577880279) (lf 16577880279)) (lf 878307492130979886)) (node (node (lf 92487031301390908245950482) (lf 9150512912042392404040) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357961290) (lf 127550328635404) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 139105000128732) (lf 7896071233846752313360)))) (node (node (node (node (lf 1204359) (lf 837755296490422296) (lf 1204359) (lf 1204359)) (node (lf 64325524332597) (lf 1135039055815114836) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605909) (lf 134154915053580) (lf 68725718605909) (lf 68725718605909)) (lf 1153058960071049406)) (node (node (lf 13892968591) (lf 6641611578635998052380) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 107764957872170) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 7748515307749944885286) (lf 1908841) (lf 1908841)) (lf 3227955)) (node (node (lf 10537361555) (lf 8855364992568851546158) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 882780298318807048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7718199347) (lf 945857084065988664) (lf 7718199347) (lf 7718199347)) (lf 3408241)) (node (node (lf 1876149) (lf 1116992771199762486) (lf 1876149) (lf 1876149)) (node (lf 1974473) (lf 8560280116893024223240) (lf 1974473) (lf 1974473)) (node (lf 136905641238745) (lf 8560280153176907939914) (lf 136905641238745) (lf 136905641238745)) (lf 810727101253746704))) (node (node (node (lf 1613957) (lf 1116988373152940056) (lf 1613957) (lf 1613957)) (node (lf 31339772796967) (lf 1098983321566609416) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 7748434233061047418900) (lf 778319) (lf 778319)) (lf 2105537)) (node (node (lf 5570453523) (lf 819740899725983772) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311925) (lf 891817741928415288) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925227) (lf 990899676335603754) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 51131384569869) (lf 9297978767246163886132) (lf 51131384569869) (lf 51131384569869)) (node (lf 1477237857281671176) (lf 9002677715489687502856) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 68727329300565) (lf 1044943972181000252) (lf 68727329300565) (lf 68727329300565)) (lf 3506553)) (node (node (lf 7046897673) (lf 9150666026733141884986) (lf 7046897673) (lf 7046897673)) (node (lf 51132995624981) (lf 91263491948556) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 1044956067077619804) (lf 8255135803) (lf 8255135803)) (lf 702640712344371216))) (node (node (node (lf 1122313) (lf 981884780365135896) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 14496292876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 7305793440084505690132) (lf 1925351) (lf 1925351)) (lf 3178773)) (node (node (lf 83417800140907063963435012) (lf 8043681221830785957916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738222010401) (lf 909834889686761540) (lf 35738222010401) (lf 35738222010401)) (node (lf 7584210991) (lf 97863783120946) (lf 7584210991) (lf 7584210991)) (lf 3375433)) (node (node (lf 270351) (lf 7600959377255090946100) (lf 270351) (lf 270351)) (node (lf 1053962173398212802) (lf 7231952413996934955016) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135041812513980596) (lf 8117459212916736180292) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 107215269134371)) (node (node (lf 1071961176664227982) (lf 1116998268757901376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 891813885987192844) (lf 135804116066455) (lf 135804116066455)) (lf 68727329366077) (lf 8043591143241168617488))) (node (node (node (lf 111061010333835) (lf 927851479636181016) (lf 111061010333835) (lf 111061010333835)) (node (lf 8120639541) (lf 945860935041040404) (lf 8120639541) (lf 8120639541)) (node (lf 1876165) (lf 1044953870738718740) (lf 1876165) (lf 1876165)) (lf 3440927)) (node (node (lf 14429642899) (lf 8855247898978539700270) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 1044950575089516626) (lf 1663171) (lf 1663171)) (node (lf 1657386792662171752) (lf 909828284765143096) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359067)) (node (node (lf 2214830105) (lf 9150548929844295155764) (lf 2214830105) (lf 2214830105)) (node (lf 1495254456089526284) (lf 8560172030501967134728) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 2039929) (lf 118760410021956) (lf 2039929) (lf 2039929)) (lf 878307492667850806)) (node (node (lf 133602945179827) (lf 1117002666804412488) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510733439179) (lf 909834881834975244) (lf 121510733439179) (lf 121510733439179)) (lf 1056879) (lf 9298023783451228373008)))) (node (node (node (node (lf 1089541) (lf 85767544340504) (lf 1089541) (lf 1089541)) (node (lf 12416622771) (lf 105012487356424) (lf 12416622771) (lf 12416622771)) (node (lf 68725718605853) (lf 127550597431308) (lf 68725718605853) (lf 68725718605853)) (lf 8658067521)) (node (node (lf 10035172900632860393480) (lf 6715425576528734748700) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001260109979) (lf 860288695843356722) (lf 138001260109979) (lf 138001260109979)) (node (lf 8121032777) (lf 9002956955159259398182) (lf 8121032777) (lf 8121032777)) (lf 3424565)) (node (node (lf 12550627475) (lf 981880382318870574) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093634) (lf 990866690986311688) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443662515) (lf 1098997068683182136) (lf 16443662515) (lf 16443662515)) (lf 3506545)) (node (node (lf 100617059360903) (lf 7600923351756606799930) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 9003056017858387312648) (lf 1728595) (lf 1728595)) (node (lf 141303956185273) (lf 990910679370924114) (lf 141303956185273) (lf 141303956185273)) (lf 900799095143333904))) (node (node (node (lf 4764803079) (lf 864790088797028376) (lf 4764803079) (lf 4764803079)) (node (lf 101717107957927) (lf 12818137100) (lf 101717107957927) (lf 101717107957927)) (node (lf 2105565) (lf 9002812830075578630164) (lf 2105565) (lf 2105565)) (lf 3219847)) (node (node (lf 14161191059) (lf 837755298235498524) (lf 14161191059) (lf 14161191059)) (node (lf 11658900736126696767540) (lf 118759604609080) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16040943819) (lf 1044943972181000234) (lf 16040943819) (lf 16040943819)) (lf 3506497)) (node (node (lf 85837127663781805736280076) (lf 837768492375031860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128107668906183) (lf 882780298319052808) (lf 128107668906183) (lf 128107668906183)) (node (lf 112434676543674628493180980) (lf 120960775323708) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3375485)) (node (node (lf 162734700691464) (lf 8043681241621995257920) (lf 162734700691464) (lf 162734700691464)) (node (lf 64327672045637) (lf 107756703268876) (lf 64327672045637) (lf 64327672045637)) (lf 16980598971) (lf 7379481334988652527632))) (node (node (node (lf 4899151881) (lf 864793387331960856) (lf 4899151881) (lf 4899151881)) (node (lf 31339772813337) (lf 127550328922124) (lf 31339772813337) (lf 31339772813337)) (node (lf 1089999768121016514) (lf 8117450179329202356244) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3375385)) (node (node (lf 99516339626117) (lf 927827290783072284) (lf 99516339626117) (lf 99516339626117)) (node (lf 96718788228421268288241696) (lf 1044942878508122180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194343) (lf 8117450195821876772914) (lf 16175194343) (lf 16175194343)) (lf 3490125)) (node (node (lf 86441664369572614215221262) (lf 9298059832039456702516) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 882780298319200264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 972888583340376132) (lf 8121147447) (lf 8121147447)) (lf 927848735286345744)) (node (node (lf 1581201) (lf 8855419045659984740416) (lf 1581201) (lf 1581201)) (node (lf 1108004270018969750) (lf 990893079265738764) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 114852675792889672658288700) (lf 819734302656217104))) (node (node (node (lf 9887580933094851559428) (lf 1117002666804314136) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 66524816023577) (lf 1098983322371915796) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449927719) (lf 990873289130475540) (lf 7449927719) (lf 7449927719)) (lf 3375401)) (node (node (lf 963870385950048390) (lf 819750795330633774) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115941660810297348) (lf 14496399455) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194345) (lf 7453367412465659838520) (lf 16175194345) (lf 16175194345)) (lf 3539291)) (node (node (lf 4362346521) (lf 9298276004821570879540) (lf 4362346521) (lf 4362346521)) (node (lf 12322920488879339913230) (lf 891787500258377736) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13872496543863466164280) (lf 9003002007648207601732) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 927848738507571264)) (node (node (lf 1089973376620331187) (lf 8855419050058031251528) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 121510733373595) (lf 107759387836428) (lf 121510733373595) (lf 121510733373595)) (lf 974959) (lf 8043681215233716191248))))) (node (node (node (node (node (lf 548875) (lf 1080943082922999824) (lf 548875) (lf 548875)) (node (lf 33538930286643) (lf 1080977167783460942) (lf 33538930286643) (lf 33538930286643)) (node (lf 1126020867820241098) (lf 990902974870536204) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2105535)) (node (node (lf 5301723143) (lf 119852807913496) (lf 5301723143) (lf 5301723143)) (node (lf 136902151184565) (lf 882810541465698342) (lf 136902151184565) (lf 136902151184565)) (node (lf 15638257863) (lf 801731997163995174) (lf 15638257863) (lf 15638257863)) (lf 3309867)) (node (node (lf 10330428896601853558792) (lf 864786791604420654) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 125357547602052) (lf 127556167499880) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990771) (lf 882806689282687032) (lf 1990771) (lf 1990771)) (lf 3260771)) (node (node (lf 12953329809) (lf 864791189650931766) (lf 12953329809) (lf 12953329809)) (node (lf 13893165199) (lf 8117513223126915891208) (lf 13893165199) (lf 13893165199)) (node (lf 136905775554745) (lf 118760544239686) (lf 136905775554745) (lf 136905775554745)) (lf 1116999922857476160))) (node (node (node (lf 4630618117) (lf 1134992876326060056) (lf 4630618117) (lf 4630618117)) (node (lf 134702322573461) (lf 74773166522376) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353243) (lf 7748380189865518874644) (lf 16980353243) (lf 16980353243)) (lf 17249050865)) (node (node (lf 1187983) (lf 810733700471226396) (lf 1187983) (lf 1187983)) (node (lf 35738222026805) (lf 945860937054306354) (lf 35738222026805) (lf 35738222026805)) (node (lf 136905372803273) (lf 882806686598234154) (lf 136905372803273) (lf 136905372803273)) (lf 3391803)) (node (node (lf 8043618171440365453450) (lf 9298239972726016966702) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 666607515668217864) (lf 1646665) (lf 1646665)) (node (lf 16309182643) (lf 945863679390810172) (lf 16309182643) (lf 16309182643)) (lf 3342709)) (node (node (lf 126456052433063) (lf 900822185693216826) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410953375891) (lf 81367887151116) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445854497302812229816) (lf 9003002015344788996178) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1080943082922508304))) (node (node (node (lf 13355786375) (lf 1080962874132037656) (lf 13355786375) (lf 13355786375)) (node (lf 100617327796375) (lf 107764957872140) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752254075040) (lf 828743702544842772) (lf 140752254075040) (lf 140752254075040)) (lf 3195149)) (node (node (lf 14161436819) (lf 864776895999770652) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 107758515421244) (lf 516151) (lf 516151)) (node (lf 68727060930661) (lf 7231952437086679138354) (lf 68727060930661) (lf 68727060930661)) (lf 3260741)) (node (node (lf 87971467575444) (lf 7600923348458071916596) (lf 87971467575444) (lf 87971467575444)) (node (lf 14564270217) (lf 801715504489578504) (lf 14564270217) (lf 14564270217)) (node (lf 139104933028021) (lf 120953527566396) (lf 139104933028021) (lf 139104933028021)) (lf 3539325)) (node (node (lf 61026049810471) (lf 8043708263219759530048) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 882803388063301644) (lf 1761367) (lf 1761367)) (lf 16846119099) (lf 9150368766067990708240))) (node (node (node (lf 109960827576452) (lf 900825483422728216) (lf 109960827576452) (lf 109960827576452)) (node (lf 3825655833) (lf 860278798225293332) (lf 3825655833) (lf 3825655833)) (node (lf 7315693637) (lf 909808495837659156) (lf 7315693637) (lf 7315693637)) (lf 3522841)) (node (node (lf 810733704834072708) (lf 1116978477548601372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1153027620231119008) (lf 1098986069003329604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911023) (lf 118759202062386) (lf 16040911023) (lf 16040911023)) (lf 3490127)) (node (node (lf 1269911) (lf 9150512901047276126260) (lf 1269911) (lf 1269911)) (node (lf 6241738765) (lf 1044909887320457224) (lf 6241738765) (lf 6241738765)) (node (lf 16712130791) (lf 972892981386952772) (lf 16712130791) (lf 16712130791)) (lf 131954482479128)) (node (node (lf 32439284441139) (lf 9298276011418640646208) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711885001) (lf 111055640952844) (lf 16711885001) (lf 16711885001)) (lf 140754468946164) (lf 7379562399781945344016)))) (node (node (node (node (lf 1204357) (lf 783712100156669976) (lf 1204357) (lf 1204357)) (node (lf 64325524299827) (lf 1080983764853276756) (lf 64325524299827) (lf 64325524299827)) (node (lf 1126020317460381850) (lf 120960775323660) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2023663)) (node (node (lf 13892706443) (lf 1117024657037197336) (lf 13892706443) (lf 13892706443)) (node (lf 136351858475188) (lf 105015306240042) (lf 136351858475188) (lf 136351858475188)) (node (lf 16577781959) (lf 118758396362790) (lf 16577781959) (lf 16577781959)) (lf 3506479)) (node (node (lf 3959660571) (lf 9150485876150976970798) (lf 3959660571) (lf 3959660571)) (node (lf 43435608825863) (lf 74769609359368) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986896979) (lf 909828287046959160) (lf 7986896979) (lf 7986896979)) (lf 3211631)) (node (node (lf 352291) (lf 8855337975369133785142) (lf 352291) (lf 352291)) (node (lf 13893181585) (lf 1044953869933412360) (lf 13893181585) (lf 13893181585)) (node (lf 141303956283625) (lf 1098987168515063878) (lf 141303956283625) (lf 141303956283625)) (lf 1117002671837872200))) (node (node (node (lf 13221568645) (lf 95663149137944) (lf 13221568645) (lf 13221568645)) (node (lf 16443154581) (lf 118756383383560) (lf 16443154581) (lf 16443154581)) (node (lf 138553297944732) (lf 6789203541226405904404) (lf 138553297944732) (lf 138553297944732)) (lf 2105593)) (node (node (lf 5570207763) (lf 9297969746852769595420) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860085) (lf 105015708975160) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117020816129425608) (lf 909834881834975274) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3277117)) (node (node (lf 33537050976269) (lf 819754093865517108) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259970569) (lf 8117233999950018412552) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727597867093) (lf 107759387836476) (lf 68727597867093) (lf 68727597867093)) (lf 3408249)) (node (node (lf 3825524745) (lf 9298059835337991585850) (lf 3825524745) (lf 3825524745)) (node (lf 1089990970752647314) (lf 990873288056143884) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056315) (lf 127557845221480) (lf 2056315) (lf 2056315)) (lf 6862891436130552741904))) (node (node (node (lf 13355901063) (lf 864791188308672536) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925158) (lf 115461539381260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 990873288056471572) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 46731190542357) (lf 9298023790048298139676) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564855) (lf 134153237332028) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 118759201669170) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211591)) (node (node (lf 120957017759892) (lf 8855301945472603127860) (lf 120957017759892) (lf 120957017759892)) (node (lf 6107553867) (lf 8560090965708674318344) (lf 6107553867) (lf 6107553867)) (node (lf 9298276040563618513076) (lf 134148204101692) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3441023)) (node (node (lf 11745419407) (lf 963875879145603136) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415315) (lf 1098976173398310924) (lf 135804250415315) (lf 135804250415315)) (lf 70926889558125) (lf 7379508356586416799760))) (node (node (node (lf 5033517067) (lf 1080969471201902616) (lf 5033517067) (lf 5033517067)) (node (lf 35737953542169) (lf 105013293056020) (lf 35737953542169) (lf 35737953542169)) (node (lf 1908965) (lf 945837292856688660) (lf 1908965) (lf 1908965)) (lf 3473693)) (node (node (lf 5838675991) (lf 7600869301964008489006) (lf 5838675991) (lf 5838675991)) (node (lf 680003) (lf 1098987173548294214) (lf 680003) (lf 680003)) (node (lf 62129856946281) (lf 1098976173398786098) (lf 62129856946281) (lf 62129856946281)) (lf 3359063)) (node (node (lf 1564823) (lf 1116991671688134708) (lf 1564823) (lf 1564823)) (node (lf 7315431437) (lf 7748515291257270468616) (lf 7315431437) (lf 7315431437)) (node (lf 16577880247) (lf 9002956971651933814852) (lf 16577880247) (lf 16577880247)) (lf 900827139535339566)) (node (node (lf 92487031319405306755432466) (lf 9298086864632337252424) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104575551798932480008470554) (lf 7248248844) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 140754468896988) (lf 8043645186436697161744)))) (node (node (node (node (lf 1597575) (lf 864776894657298456) (lf 1597575) (lf 1597575)) (node (lf 64325255864341) (lf 1135043453861691476) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398294557) (lf 1044956066809085964) (lf 51133398294557) (lf 51133398294557)) (lf 2105473)) (node (node (lf 7600842263877932630150) (lf 6862972507520915324956) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 107758515421226) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642313) (lf 972885282792177702) (lf 66528037642313) (lf 66528037642313)) (lf 3277107)) (node (node (lf 10537361547) (lf 9150512897748741242926) (lf 10537361547) (lf 10537361547)) (node (lf 118211393167559) (lf 891787497707765768) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577896691) (lf 9002956965054864048184) (lf 16577896691) (lf 16577896691)) (lf 3441009)) (node (node (lf 15302295684) (lf 1135007169977679926) (lf 15302295684) (lf 15302295684)) (node (lf 1646737) (lf 990866692060708872) (lf 1646737) (lf 1646737)) (node (lf 136905641238713) (lf 990902975944425546) (lf 136905641238713) (lf 136905641238713)) (lf 819734300642705424))) (node (node (node (lf 1105927) (lf 1135002771930857496) (lf 1105927) (lf 1105927)) (node (lf 65424767508519) (lf 105013292728332) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810649) (lf 972875385979420692) (lf 1810649) (lf 1810649)) (lf 3162371)) (node (node (lf 10134659219) (lf 9297978754052024352796) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311901) (lf 909832140437930040) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449976939) (lf 1044942872669356074) (lf 7449976939) (lf 7449976939)) (lf 3408193)) (node (node (lf 85835946946058649289785356) (lf 7084387492795500675124) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14564270279) (lf 972868788104249352) (lf 14564270279) (lf 14564270279)) (node (lf 68727329169461) (lf 111057922768956) (lf 68727329169461) (lf 68727329169461)) (lf 3539321)) (node (node (lf 162731479318536) (lf 9298239979323086733370) (lf 162731479318536) (lf 162731479318536)) (node (lf 64327135158341) (lf 97859890659340) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 1098999263142969436) (lf 16980599027) (lf 16980599027)) (lf 9297861653864642740240))) (node (node (node (lf 1677860873) (lf 1080963973643681816) (lf 1677860873) (lf 1677860873)) (node (lf 1515577) (lf 120959097602060) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 7453367392674450538516) (lf 1990887) (lf 1990887)) (lf 3277077)) (node (node (lf 83418980840614172431630340) (lf 8855337961075482624028) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 70922862567481) (lf 945863686705791044) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449731119) (lf 1098976173398392882) (lf 7449731119) (lf 7449731119)) (lf 3424585)) (node (node (lf 221207) (lf 900818887158333492) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 972878683709046792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135043461982748852) (lf 891820485607211076) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 107212047581200)) (node (node (lf 1581231) (lf 1135012667535818816) (lf 1581231) (lf 1581231)) (node (lf 1108004270019068102) (lf 909828284765110284) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 68727329235005) (lf 8855247882485865283600))) (node (node (node (lf 1946263563) (lf 109956800512024) (lf 1946263563) (lf 1946263563)) (node (lf 66524279119897) (lf 118760074805268) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892455) (lf 118757188796436) (lf 1892455) (lf 1892455)) (lf 3473695)) (node (node (lf 12282159239) (lf 9150395804158429397038) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 1098993770618060882) (lf 1728707) (lf 1728707)) (node (lf 1657395039200723052) (lf 118759604322360) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3391835)) (node (node (lf 2214830097) (lf 9150566944242804670516) (lf 2214830097) (lf 2214830097)) (node (lf 1495254456089477132) (lf 882780301003620360) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 66528306077753) (lf 1098997069488488516) (lf 66528306077753) (lf 66528306077753)) (lf 900827140072210486)) (node (node (lf 102816485367955) (lf 1135017065582329928) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003542139091) (lf 118760409694220) (lf 138003542139091) (lf 138003542139091)) (lf 1056831) (lf 7600959357463881646096)))) (node (node (node (node (lf 872488965) (lf 963856087935844376) (lf 872488965) (lf 872488965)) (node (lf 101716973740181) (lf 74773166129160) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369941) (lf 134148204101644) (lf 8389369941) (lf 8389369941)) (lf 8658034801)) (node (node (lf 1224988445433233416) (lf 6862999529118679597084) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 104466155454618) (lf 882810542271004722) (lf 104466155454618) (lf 104466155454618)) (node (lf 136905372803303) (lf 1044953871946678310) (lf 136905372803303) (lf 136905372803303)) (lf 3359031)) (node (node (lf 14698111123) (lf 1080959575597416494) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 1044909887320064008) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577880275) (lf 990893080339775544) (lf 16577880275) (lf 16577880275)) (lf 3539313)) (node (node (lf 127005875364007) (lf 864793388674187322) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618231379) (lf 1098953083654602760) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303956054201) (lf 118761349546066) (lf 141303956054201) (lf 141303956054201)) (lf 927820693310210064))) (node (node (node (lf 4765048839) (lf 900818886352863256) (lf 4765048839) (lf 4765048839)) (node (lf 101717107957911) (lf 105015306240012) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810593) (lf 828743699323617300) (lf 1810593) (lf 1810593)) (lf 3285391)) (node (node (lf 12013723795) (lf 8855274910680699322396) (lf 12013723795) (lf 12013723795)) (node (lf 11658900734477227950108) (lf 990896933730746424) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16846250187) (lf 14496399402) (lf 16846250187) (lf 16846250187)) (lf 3522881)) (node (node (lf 85837127663780156267462668) (lf 8043618184630142189620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14564270277) (lf 891787497708011528) (lf 14564270277) (lf 14564270277)) (node (lf 139104933028083) (lf 127557845188668) (lf 139104933028083) (lf 139104933028083)) (lf 3391869)) (node (node (lf 10994736874783047434250) (lf 8855337980866691924032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995510293) (lf 14495858700) (lf 51132995510293) (lf 51132995510293)) (lf 16846315739) (lf 7600842263873569800208))) (node (node (node (lf 79791760533807327459983364) (lf 900822184887795736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 66524279136309) (lf 12818677772) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315726437) (lf 8560172037099036901396) (lf 7315726437) (lf 7315726437)) (lf 3408153)) (node (node (lf 810733704834072708) (lf 9298086840443081441308) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11806492703664705601568) (lf 1044942872669577284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194287) (lf 8560172053591711318066) (lf 16175194287) (lf 16175194287)) (lf 3359055)) (node (node (lf 1319067) (lf 927840484922605620) (lf 1319067) (lf 1319067)) (node (lf 6241738821) (lf 891787497708158984) (lf 6241738821) (lf 6241738821)) (node (lf 7986798647) (lf 8117477227315245695044) (lf 7986798647) (lf 7986798647)) (lf 1080971122617221136)) (node (node (lf 1974465) (lf 9150566950839874437184) (lf 1974465) (lf 1974465)) (node (lf 1108003719927611542) (lf 1044936275599491084) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852675792889672121417788) (lf 7084387473004291375120))) (node (node (node (lf 1171471) (lf 1135017065582231576) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 105014500868134) (lf 8120639513) (lf 8120639513)) (node (lf 7986798631) (lf 9003001981259928535060) (lf 7986798631) (lf 7986798631)) (lf 3424553)) (node (node (lf 31337759285257) (lf 7084387489496965791790) (lf 31337759285257) (lf 31337759285257)) (node (lf 125357748953282) (lf 134154915668084) (lf 125357748953282) (lf 125357748953282)) (node (lf 1974511) (lf 7748515317645549535288) (lf 1974511) (lf 1974511)) (lf 3318163)) (node (node (lf 4362346513) (lf 7084387493895012302902) (lf 4362346513) (lf 4362346513)) (node (lf 13893198023) (lf 9002902895471056437256) (lf 13893198023) (lf 13893198023)) (node (lf 13872528070710259417144) (lf 1044942872938086468) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107215269298240)) (node (node (lf 1089971177462849682) (lf 9150566955237920948296) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 138003542139035) (lf 1098986069003108364) (lf 138003542139035) (lf 138003542139035)) (lf 115457138689183988937637950) (lf 8855337954478412857360))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116971880478834704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638579221) (lf 1135020364117213262) (lf 31339638579221) (lf 31339638579221)) (node (lf 990912328639266970) (lf 1044946171204288524) (lf 990912328639266970) (lf 990912328639266970)) (lf 2056439)) (node (node (lf 5301985295) (lf 131948912214040) (lf 5301985295) (lf 5301985295)) (node (lf 105565532897460) (lf 1044940128051331110) (lf 105565532897460) (lf 105565532897460)) (node (lf 15638257831) (lf 828753594928267302) (lf 15638257831) (lf 15638257831)) (lf 3326251)) (node (node (lf 10330428900450345598984) (lf 7600959373956556062766) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630279) (lf 127550597431391) (lf 1630279) (lf 1630279)) (node (lf 7986913395) (lf 9002893914660080746552) (lf 7986913395) (lf 7986913395)) (lf 3309923)) (node (node (lf 1319057) (lf 8855301946572114755638) (lf 1319057) (lf 1319057)) (node (lf 16040714383) (lf 945830695786921992) (lf 16040714383) (lf 16040714383)) (node (lf 136905775456473) (lf 990900776921169990) (lf 136905775456473) (lf 136905775456473)) (lf 1135014321366990912))) (node (node (node (lf 4630683653) (lf 810743593928343576) (lf 4630683653) (lf 4630683653)) (node (lf 12416622741) (lf 882810539452432392) (lf 12416622741) (lf 12416622741)) (node (lf 14832853149) (lf 9002758786880050085908) (lf 14832853149) (lf 14832853149)) (lf 2105597)) (node (node (lf 1187977) (lf 8043591149838238384156) (lf 1187977) (lf 1187977)) (node (lf 35738222026781) (lf 118760075051058) (lf 35738222026781) (lf 35738222026781)) (node (lf 9150666052579048063176) (lf 101162317971498) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440955)) (node (node (lf 1286173) (lf 9298276001523035996206) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 7231790284410349322248) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007157) (lf 118760409694268) (lf 2007157) (lf 2007157)) (lf 3252619)) (node (node (lf 126455515504774) (lf 8043681238323460374586) (lf 126455515504774) (lf 126455515504774)) (node (lf 1089990970954113218) (lf 882786895388639244) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9187586568371679461560) (lf 9003056058540317540434) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1116971880478343184))) (node (node (node (lf 11208351879) (lf 1116991671687872536) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 107758515421196) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 9002839851673342902292) (lf 942187) (lf 942187)) (lf 3375377)) (node (node (lf 7748434236364146507923) (lf 8043645193033766928412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516143) (lf 14497079356) (lf 516143) (lf 516143)) (node (lf 7584194661) (lf 828760195219259442) (lf 7584194661) (lf 7584194661)) (lf 3293509)) (node (node (lf 990879889489084564) (lf 864790090139303988) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15638012041) (lf 7231925392399170682888) (lf 15638012041) (lf 15638012041)) (node (lf 136905641205941) (lf 1098999263142838332) (lf 136905641205941) (lf 136905641205941)) (lf 3359103)) (node (node (lf 61026049777679) (lf 8855365002464456196160) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248672278) (lf 118759201587212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9298289549712696230074) (lf 9297942718657935556624))) (node (node (node (lf 1138699) (lf 927847081589604376) (lf 1138699) (lf 1138699)) (node (lf 8120639543) (lf 105013292908564) (lf 8120639543) (lf 8120639543)) (node (lf 7852564549) (lf 972892978165727252) (lf 7852564549) (lf 7852564549)) (lf 3375389)) (node (node (lf 98966516703364) (lf 1134992876326518812) (lf 98966516703364) (lf 98966516703364)) (node (lf 1597507) (lf 1044943978019749958) (lf 1597507) (lf 1597507)) (node (lf 16040714415) (lf 1098997068280528946) (lf 16040714415) (lf 16040714415)) (lf 3539279)) (node (node (lf 1269903) (lf 9298086853637220974644) (lf 1269903) (lf 1269903)) (node (lf 7315480589) (lf 74774038937608) (lf 7315480589) (lf 7315480589)) (node (lf 16712130775) (lf 8117513256112264724548) (lf 16712130775) (lf 16712130775)) (lf 810733699330375708)) (node (node (lf 92484965266054652776169490) (lf 927851480038883400) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 136354006221000) (lf 14496006156) (lf 136354006221000) (lf 136354006221000)) (lf 1153060609606975708) (lf 7600923328666862616592)))) (node (node (node (node (lf 1597573) (lf 810733698323546136) (lf 1597573) (lf 1597573)) (node (lf 64324987412501) (lf 1135026961187029076) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 127557845188620) (lf 1810525) (lf 1810525)) (lf 2023615)) (node (node (lf 11745222791) (lf 1135039055815114776) (lf 11745222791) (lf 11745222791)) (node (lf 136352328261814) (lf 105015708942378) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577781927) (lf 91266713354278) (lf 16577781927) (lf 16577781927)) (lf 3522863)) (node (node (lf 6107144219) (lf 9298059828740921819182) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768226848834) (lf 828737101985054728) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986896947) (lf 972892980581646392) (lf 7986896947) (lf 7986896947)) (lf 3285391)) (node (node (lf 417827) (lf 9298059833138968330294) (lf 417827) (lf 417827)) (node (lf 1974479) (lf 118756383490056) (lf 1974479) (lf 1974479)) (node (lf 141303956283609) (lf 1044953874362597450) (lf 141303956283609) (lf 141303956283609)) (lf 702640708586242064))) (node (node (node (lf 1220741) (lf 981880382318559256) (lf 1220741) (lf 1220741)) (node (lf 1098979476296319124) (lf 1044940126038065160) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778331) (lf 801722101559345172) (lf 778331) (lf 778331)) (lf 17249018049)) (node (node (lf 3422740499) (lf 6863008536317934354460) (lf 3422740499) (lf 3422740499)) (node (lf 68723570860061) (lf 882810542673657912) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117024664621465800) (lf 945863679390810154) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3326269)) (node (node (lf 51129237020685) (lf 8855256909476329340980) (lf 51129237020685) (lf 51129237020685)) (node (lf 1477237857281687620) (lf 8559955857719852957704) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 68727597867061) (lf 1098986069003108412) (lf 68727597867061) (lf 68727597867061)) (lf 3424633)) (node (node (lf 7046897703) (lf 1080966172667183162) (lf 7046897703) (lf 7046897703)) (node (lf 51132995625029) (lf 81371108376588) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 1099005866923688040) (lf 8389615707) (lf 8389615707)) (lf 7084252365015470014480))) (node (node (node (lf 13356032135) (lf 900819985864507416) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 115455096930316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 81371108704276) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 46732801155093) (lf 7600959364060951412764) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564847) (lf 891820491177246788) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 990889780730888242) (lf 1957999) (lf 1957999)) (lf 3293511)) (node (node (lf 270363) (lf 9150449850652492824628) (lf 270363) (lf 270363)) (node (lf 7181393995) (lf 801715507710803976) (lf 7181393995) (lf 7181393995)) (node (lf 1135043461982863540) (lf 7453376426261984362564) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3473791)) (node (node (lf 16040452263) (lf 981890277923520576) (lf 16040452263) (lf 16040452263)) (node (lf 119311441649815) (lf 101159096745996) (lf 119311441649815) (lf 119311441649815)) (lf 70926889558077) (lf 7600869285471334072336))) (node (node (node (lf 13624270987) (lf 1116998268757737496) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023605) (lf 882810540257738772) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443547845) (lf 9002956945263654748180) (lf 16443547845) (lf 16443547845)) (lf 3490077)) (node (node (lf 5838921751) (lf 810743596075876398) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 1044946177043005514) (lf 1614019) (lf 1614019)) (node (lf 13577380161132323242088) (lf 882806686598266936) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408215)) (node (node (lf 1564815) (lf 1135006070466052148) (lf 1564815) (lf 1564815)) (node (lf 7315628045) (lf 972885280778911752) (lf 7315628045) (lf 7315628045)) (node (lf 16577781943) (lf 990910678431400004) (lf 16577781943) (lf 16577781943)) (lf 1116991671687872547)) (node (node (lf 102816619602099) (lf 981894675970031688) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357961242) (lf 134148203708428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056891) (lf 8855301925681393827856)))) (node (node (node (node (lf 1204363) (lf 900805692213133336) (lf 1204363) (lf 1204363)) (node (lf 64325524299797) (lf 9298276037806919712880) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369947) (lf 120953527566348) (lf 8389369947) (lf 8389369947)) (lf 8658067577)) (node (node (lf 1187857) (lf 783712102706954268) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 127556167467050) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8121098345) (lf 882796793678037030) (lf 8121098345) (lf 8121098345)) (lf 3309875)) (node (node (lf 12550643867) (lf 9298086850338686091310) (lf 12550643867) (lf 12550643867)) (node (lf 127008023060679) (lf 909801896485683208) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846332147) (lf 1044953873154637880) (lf 16846332147) (lf 16846332147)) (lf 3457393)) (node (node (lf 1368103) (lf 9298276005921082507318) (lf 1368103) (lf 1368103)) (node (lf 1974417) (lf 9003001974662858768392) (lf 1974417) (lf 1974417)) (node (lf 136905641107641) (lf 1044946171472969802) (lf 136905641107641) (lf 136905641107641)) (lf 837748699420622864))) (node (node (node (lf 1006706695) (lf 819754091852234776) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855638) (lf 81370235961356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248788697) (lf 8560090972305744085012) (lf 17248788697) (lf 17248788697)) (lf 3187075)) (node (node (lf 10403094675) (lf 7084387479601361141788) (lf 10403094675) (lf 10403094675)) (node (lf 68723570810909) (lf 945860937456959544) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315742763) (lf 107759387836458) (lf 7315742763) (lf 7315742763)) (lf 3440961)) (node (node (lf 85837127537679366701088780) (lf 7379535397975390371892) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15638012103) (lf 747672312182259720) (lf 15638012103) (lf 15638012103)) (node (lf 112434676557187077582389300) (lf 118761349333052) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3187075)) (node (node (lf 162734700691494) (lf 7600959383852160712768) (lf 162734700691494) (lf 162734700691494)) (node (lf 46734814781461) (lf 101158828195852) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 1099005860212736104) (lf 16980599019) (lf 16980599019)) (lf 6641611572038928285712))) (node (node (node (lf 40133852274697) (lf 1116992771199516696) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737953558581) (lf 120952655151116) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892547) (lf 7748515297854340235284) (lf 1892547) (lf 1892547)) (lf 3293461)) (node (node (lf 83418980840616371454885892) (lf 9150485866255372320796) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11806208975238779568160) (lf 118760409915460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 110620845065368920025317422) (lf 7305793456577180106802) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539273)) (node (node (lf 221199) (lf 8855337974269622157364) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 8117396129536604045320) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023543) (lf 9002902928456405270596) (lf 2023543) (lf 2023543)) (lf 878307490117713936)) (node (node (lf 1433745) (lf 8855401031261475225664) (lf 1433745) (lf 1433745)) (node (lf 972895731106496662) (lf 945857082320945164) (lf 972895731106496662) (lf 972895731106496662)) (lf 68726792364093) (lf 9150395787665754980368))) (node (node (node (lf 1946296333) (lf 981894675969933336) (lf 1946296333) (lf 1946296333)) (node (lf 4362543129) (lf 990896931314827284) (lf 4362543129) (lf 4362543129)) (node (lf 7449944167) (lf 1098997066267262996) (lf 7449944167) (lf 7449944167)) (lf 3490079)) (node (node (lf 14429642887) (lf 9297969756748374245422) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 127557845188703) (lf 1613893) (lf 1613893)) (node (lf 1657395039200723048) (lf 101162318004280) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3473755)) (node (node (lf 4362346525) (lf 9150666023434607001652) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 9002893888271801679880) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445950943288) (lf 8560280149878373056580) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 878307492936286266)) (node (node (lf 133603213615283) (lf 8855401035659521736776) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733439131) (lf 990899676335603724) (lf 121510733439131) (lf 121510733439131)) (lf 1007735) (lf 900799095949033488)))) (node (node (node (node (lf 1409359877) (lf 981870486713761816) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025331) (lf 860268901815189512) (lf 134702591025331) (lf 134702591025331)) (node (lf 6241820701) (lf 6567788569145960087572) (lf 6241820701) (lf 6241820701)) (lf 8658034753)) (node (node (lf 1224996691971784716) (lf 7084360458003596869660) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 137451705688242) (lf 882803389875388466) (lf 137451705688242) (lf 137451705688242)) (node (lf 136904835915977) (lf 118758396756006) (lf 136904835915977) (lf 136904835915977)) (lf 3424567)) (node (node (lf 12550627467) (lf 1116988373153251374) (lf 12550627467) (lf 12550627467)) (node (lf 8486430125394151096454) (lf 74774038544392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577880243) (lf 1044936275868319800) (lf 16577880243) (lf 16577880243)) (lf 3178869)) (node (node (lf 127005338427527) (lf 8855301948771138011194) (lf 127005338427527) (lf 127005338427527)) (node (lf 63228026200147) (lf 747678904554258444) (lf 63228026200147) (lf 63228026200147)) (node (lf 136904835801273) (lf 1098997070428012626) (lf 136904835801273) (lf 136904835801273)) (lf 79170474541072))) (node (node (node (lf 9597689991) (lf 927840484519739416) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669491) (lf 105015708942348) (lf 135802102669491) (lf 135802102669491)) (node (lf 2105561) (lf 7231952420594004721684) (lf 2105561) (lf 2105561)) (lf 3293443)) (node (node (lf 14161207443) (lf 9297996768450533867548) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 105015709368376) (lf 1564735) (lf 1564735)) (node (lf 137454927306954) (lf 127550597431338) (lf 137454927306954) (lf 137454927306954)) (lf 3547567)) (node (node (lf 85837127663781805736230924) (lf 9150422829054728552500) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15638012101) (lf 118756382949384) (lf 15638012101) (lf 15638012101)) (node (lf 136905641320629) (lf 14496399420) (lf 136905641320629) (lf 136905641320629)) (lf 3416479)) (node (node (lf 10994736881380117200906) (lf 9150485886046581620800) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045589) (lf 134148203560972) (lf 64327672045589) (lf 64327672045589)) (lf 16846315707) (lf 783705505637187600))) (node (node (node (lf 79174032212100) (lf 102260219002904) (lf 79174032212100) (lf 79174032212100)) (node (lf 4362543159) (lf 7248535564) (lf 4362543159) (lf 4362543159)) (node (lf 7852597349) (lf 882786898073387028) (lf 7852597349) (lf 7852597349)) (lf 3424537)) (node (node (lf 85771907383428) (lf 963856087936303132) (lf 85771907383428) (lf 85771907383428)) (node (lf 11806492703664705568800) (lf 107764958199876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943823) (lf 882803390747803698) (lf 16040943823) (lf 16040943823)) (lf 3408207)) (node (node (lf 1319063) (lf 7896134304032744914996) (lf 1319063) (lf 1319063)) (node (lf 7315480645) (lf 945830694041911304) (lf 7315480645) (lf 7315480645)) (node (lf 7986667575) (lf 8560199085085080240196) (lf 7986667575) (lf 7986667575)) (lf 107215269134360)) (node (node (lf 1974417) (lf 9298140903429819285568) (lf 1974417) (lf 1974417)) (node (lf 14564384969) (lf 101162317971468) (lf 14564384969) (lf 14564384969)) (lf 114852675792886373586534460) (lf 7379535378184181071888))) (node (node (node (lf 3154255887) (lf 113255335444504) (lf 3154255887) (lf 3154255887)) (node (lf 106115288719541) (lf 860285396503117862) (lf 106115288719541) (lf 106115288719541)) (node (lf 6912794663) (lf 1044916484659019796) (lf 6912794663) (lf 6912794663)) (lf 3162411)) (node (node (lf 84626873552489231146975240) (lf 837765193840148526) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 109964384813188) (lf 1044956072647655516) (lf 109964384813188) (lf 109964384813188)) (node (lf 17248952553) (lf 972885284000137272) (lf 17248952553) (lf 17248952553)) (lf 3514795)) (node (node (lf 10805813393) (lf 837769591886659638) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 972888579313844232) (lf 16040714443) (lf 16040714443)) (node (lf 13872528070710125199416) (lf 9003056050843736145988) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 963877535526600768)) (node (node (lf 1089973376486105234) (lf 9150666034429723279432) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 138003407855819) (lf 909835981346619404) (lf 138003407855819) (lf 138003407855819)) (lf 2105595) (lf 9150485859658302554128))))) (node (node (node (node (node (lf 1106053) (lf 1134986279256752144) (lf 1106053) (lf 1106053)) (node (lf 64325255864371) (lf 1080981565829988436) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126020867820241050) (lf 111057922768908) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2056431)) (node (node (lf 9731956875) (lf 136347495596056) (lf 9731956875) (lf 9731956875)) (node (lf 1116998273120780468) (lf 105014501408806) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16040911047) (lf 972878685722312742) (lf 16040911047) (lf 16040911047)) (lf 3359023)) (node (node (lf 10330428900450345582600) (lf 900815588623450158) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 47834058006599) (lf 134148204101727) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852679251) (lf 891813888537444408) (lf 7852679251) (lf 7852679251)) (lf 3342691)) (node (node (lf 1581217) (lf 9150449851752004452406) (lf 1581217) (lf 1581217)) (node (lf 1071970524325265550) (lf 9002956938666584981512) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905775456441) (lf 1044943972449714246) (lf 136905775456441) (lf 136905775456441)) (lf 109964249694280))) (node (node (node (lf 10000343173) (lf 900815587817930776) (lf 10000343173) (lf 10000343173)) (node (lf 16443187381) (lf 882780300131205128) (lf 16443187381) (lf 16443187381)) (node (lf 139103053766813) (lf 882786895388819476) (lf 139103053766813) (lf 139103053766813)) (lf 17249050817)) (node (node (lf 1204243) (lf 8855247889082935050268) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 1044940128856637490) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117024664621465828) (lf 14496006186) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506491)) (node (node (lf 33537051025421) (lf 6863008549512073887796) (lf 33537051025421) (lf 33537051025421)) (node (lf 40136939708425) (lf 7748299118475156291592) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727329415253) (lf 990899676335603772) (lf 68727329415253) (lf 68727329415253)) (lf 3277175)) (node (node (lf 126456052375686) (lf 8855337977568157040698) (lf 126456052375686) (lf 126456052375686)) (node (lf 981902380672499858) (lf 909808493555515404) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445854497302006923448) (lf 120960775454812) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1134986279256260624))) (node (node (node (lf 13355835527) (lf 1135006070465789976) (lf 13355835527) (lf 13355835527)) (node (lf 135801968320663) (lf 108858027065356) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 882786895388966932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408145)) (node (node (lf 1220629) (lf 8855301932278463594524) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 14496292924) (lf 1581247) (lf 1581247)) (node (lf 8389533805) (lf 9002839868166017318962) (lf 8389533805) (lf 8389533805)) (lf 3342661)) (node (node (lf 120957017759898) (lf 7896071253637961613364) (lf 120957017759898) (lf 120957017759898)) (node (lf 8560262138234951729288) (lf 7305712368694143107080) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104664461493) (lf 127550597431356) (lf 139104664461493) (lf 139104664461493)) (lf 3383707)) (node (node (lf 11142328850567594852366) (lf 9150512907644345892928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248573974) (lf 990889780730806284) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2072701) (lf 6715425569931664982032))) (node (node (node (lf 2885787659) (lf 105558753935384) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136281) (lf 860285395295158292) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443580645) (lf 8117513229723985657876) (lf 16443580645) (lf 16443580645)) (lf 3391773)) (node (node (lf 1237015) (lf 9150666010240467468316) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 108864469827654) (lf 565315) (lf 565315)) (node (lf 8855513644349823500462) (lf 990889781804892210) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391829)) (node (node (lf 1564827) (lf 981883680853753908) (lf 1564827) (lf 1564827)) (node (lf 7315628101) (lf 1098953083654209544) (lf 7315628101) (lf 7315628101)) (node (lf 16712130743) (lf 8560235113882099269700) (lf 16712130743) (lf 16712130743)) (lf 878307490923020316)) (node (node (lf 92487031319406406334308386) (lf 8043708267617806041160) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1794139) (lf 120952453562380) (lf 1794139) (lf 1794139)) (lf 140754468946140) (lf 864770298930003984)))) (node (node (node (node (lf 1138823) (lf 819740897712504856) (lf 1138823) (lf 1138823)) (node (lf 33538930286613) (lf 1117024657037197396) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241869909) (lf 14496399372) (lf 6241869909) (lf 6241869909)) (lf 1958079)) (node (node (lf 13892706439) (lf 1135043453861691416) (lf 13892706439) (lf 13892706439)) (node (lf 136352328261812) (lf 6375833642) (lf 136352328261812) (lf 136352328261812)) (node (lf 15503777959) (lf 1098969576328626214) (lf 15503777959) (lf 15503777959)) (lf 3162419)) (node (node (lf 6107389979) (lf 927837186387722286) (lf 6107389979) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 74770817318920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255332403) (lf 8117513249515194957880) (lf 8255332403) (lf 8255332403)) (lf 3375473)) (node (node (lf 1482885) (lf 1080963973643927606) (lf 1482885) (lf 1482885)) (node (lf 1695889) (lf 1098997065461956616) (lf 1695889) (lf 1695889)) (node (lf 141303956283577) (lf 118760812675146) (lf 141303956283577) (lf 141303956283577)) (lf 783705503086870544))) (node (node (node (lf 13221666949) (lf 1080959575597105176) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 105012488142856) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 7231925398996240449556) (lf 778327) (lf 778327)) (lf 2105585)) (node (node (lf 3422773267) (lf 7084369465202851627036) (lf 3422773267) (lf 3422773267)) (node (lf 35738221977629) (lf 882806688410271800) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117024664621449416) (lf 118760409694250) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3350935)) (node (node (lf 51131384569877) (lf 9150404814656219037748) (lf 51131384569877) (lf 51131384569877)) (node (lf 1477237857281687560) (lf 666607518889443336) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66528305913909) (lf 118760543928380) (lf 66528305913909) (lf 66528305913909)) (lf 3449251)) (node (node (lf 7046750217) (lf 1135009369000935482) (lf 7046750217) (lf 7046750217)) (node (lf 64327672045651) (lf 1098959680723648524) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 134154915053676) (lf 8389615675) (lf 8389615675)) (lf 7379400270195359711248))) (node (node (node (lf 7305658333200028598407) (lf 100061195714584) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651826838) (lf 14497079308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 1098959680723976212) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 46732801187861) (lf 900805693018800156) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 891820484734795844) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 1044932977064640562) (lf 7584211023) (lf 7584211023)) (lf 3342663)) (node (node (lf 270359) (lf 9298023803242437673012) (lf 270359) (lf 270359)) (node (lf 129207314768011) (lf 828737102253850632) (lf 129207314768011) (lf 129207314768011)) (node (lf 1117027414004498612) (lf 972886384317087812) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3506559)) (node (node (lf 16040452239) (lf 1080969471202066496) (lf 16040452239) (lf 16040452239)) (node (lf 135804116164807) (lf 882806686598234124) (lf 135804116164807) (lf 135804116164807)) (lf 68727329366109) (lf 810727103401459728))) (node (node (node (lf 13624369291) (lf 1135012667535654936) (lf 13624369291) (lf 13624369291)) (node (lf 3825639449) (lf 909832138022010900) (lf 3825639449) (lf 3825639449)) (node (lf 2007269) (lf 990910675210174484) (lf 2007269) (lf 2007269)) (lf 3522845)) (node (node (lf 12282159251) (lf 8043591159733843034158) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 1098989372571549770) (lf 1630403) (lf 1630403)) (node (lf 13577380161132323242088) (lf 891813885987225656) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3424599)) (node (node (lf 855771900466610318) (lf 8855401024664405458996) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1495254456089526340) (lf 8117450172732132589576) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16577650871) (lf 1044953873959944260) (lf 16577650871) (lf 16577650871)) (lf 1116991671687995444)) (node (node (lf 100617462112403) (lf 1080973869248577608) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825608357357895706) (lf 891820483057057804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056887) (lf 9150449830861283524624)))) (node (node (node (node (lf 873778601320824964) (lf 927827290380009496) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 93091568025198314593337364) (lf 107764958093380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869853) (lf 1098999263142838284) (lf 6241869853) (lf 6241869853)) (lf 8658067569)) (node (node (lf 10035172900632860393480) (lf 9297942725255005323292) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 94905178124558541550600218) (lf 134153237332010) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7584161865) (lf 9002893904764476096550) (lf 7584161865) (lf 7584161865)) (lf 3326259)) (node (node (lf 14698127515) (lf 963865983540953134) (lf 14698127515) (lf 14698127515)) (node (lf 118210990497927) (lf 118756382703624) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443662547) (lf 118759604715576) (lf 16443662547) (lf 16443662547)) (lf 3482023)) (node (node (lf 3691372583) (lf 7379562422871689527354) (lf 3691372583) (lf 3691372583)) (node (lf 131955221397648) (lf 1044909887589253128) (lf 131955221397648) (lf 131955221397648)) (node (lf 141303956185305) (lf 1098989367538319434) (lf 141303956185305) (lf 141303956185305)) (lf 864770297587499024))) (node (node (node (lf 2617319431) (lf 837768490630152216) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407757334) (lf 105014500835340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832836769) (lf 801722104780570644) (lf 14832836769) (lf 14832836769)) (lf 3195139)) (node (node (lf 12013707411) (lf 7379535384781250838556) (lf 12013707411) (lf 12013707411)) (node (lf 11658630518499585720348) (lf 118760075100216) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7181262891) (lf 1098986069003108394) (lf 7181262891) (lf 7181262891)) (lf 3473729)) (node (node (lf 85837127663781805736280084) (lf 7600896326860307644468) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490512009) (lf 74770817564680) (lf 13490512009) (lf 13490512009)) (node (lf 112434528969722038816768052) (lf 1098993765584617532) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3219847)) (node (node (lf 1333122668064718856) (lf 900825484228100160) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 64327135158293) (lf 4026875916) (lf 64327135158293) (lf 64327135158293)) (lf 16980599003) (lf 6715398548333900709904))) (node (node (node (lf 4899086345) (lf 1135007169977434136) (lf 4899086345) (lf 4899086345)) (node (lf 3825655861) (lf 127556167467020) (lf 3825655861) (lf 3825655861)) (node (lf 1990891) (lf 972885281584218132) (lf 1990891) (lf 1990891)) (lf 3326229)) (node (node (lf 99516339626131) (lf 9298059818845317169180) (lf 99516339626131) (lf 99516339626131)) (node (lf 11806492703664705601592) (lf 990899676537126980) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175194347) (lf 972885283597484082) (lf 16175194347) (lf 16175194347)) (lf 3391821)) (node (node (lf 188431) (lf 9150485879449511854132) (lf 188431) (lf 188431)) (node (lf 1053962173196812426) (lf 828737105475076104) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147479) (lf 7748542345840383574084) (lf 8121147479) (lf 8121147479)) (lf 900827137522073616)) (node (node (lf 1974447) (lf 9298122889031309770816) (lf 1974447) (lf 1974447)) (node (lf 1108004270019068054) (lf 118759604289548) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 114852675792889672658419804) (lf 9297969740255699828752))) (node (node (node (lf 1946263557) (lf 1080973869248479256) (lf 1946263557) (lf 1946263557)) (node (lf 8120705081) (lf 105013293449236) (lf 8120705081) (lf 8120705081)) (node (lf 7047274567) (lf 8560280123490093989908) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 14429905047) (lf 6863008546213539004462) (lf 14429905047) (lf 14429905047)) (node (lf 5704851525) (lf 14497079404) (lf 5704851525) (lf 5704851525)) (node (lf 1657395039200706664) (lf 1098979471933276216) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3490139)) (node (node (lf 2214797329) (lf 9298239976024551850036) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339945998) (lf 972886380290555912) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13872528070710259515448) (lf 990899677409542212) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 900827140743299136)) (node (node (lf 837769598330101906) (lf 9298122893429356281928) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 138003542139083) (lf 1044942872669356044) (lf 138003542139083) (lf 138003542139083)) (lf 1007727) (lf 7896107262643771342864)))) (node (node (node (node (lf 4630585349) (lf 1080949679992307736) (lf 4630585349) (lf 4630585349)) (node (lf 12148170901) (lf 860285394489851912) (lf 12148170901) (lf 12148170901)) (node (lf 68725718556701) (lf 747678906030800916) (lf 68725718556701) (lf 68725718556701)) (lf 8657969217)) (node (node (lf 1224996691971784712) (lf 7379508363183486566428) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1126004372998078618) (lf 891817741525762098) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136905372803301) (lf 1044926380263669798) (lf 136905372803301) (lf 136905372803301)) (lf 3506487)) (node (node (lf 14698111115) (lf 1135002771931168814) (lf 14698111115) (lf 14698111115)) (node (lf 8486466154191170060422) (lf 1098953083653816328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846315731) (lf 891820483057057852) (lf 16846315731) (lf 16846315731)) (lf 3277173)) (node (node (lf 127005875298439) (lf 9150449853951027707962) (lf 127005875298439) (lf 127005875298439)) (node (lf 50033483997203) (lf 801722100888010764) (lf 50033483997203) (lf 50033483997203)) (node (lf 9445854497302812360920) (lf 8560280157574954451026) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 963849490866044944))) (node (node (node (lf 10134560903) (lf 98961684070424) (lf 10134560903) (lf 10134560903)) (node (lf 101717107859607) (lf 12818284556) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777825) (lf 972878684514353172) (lf 1777825) (lf 1777825)) (lf 3326211)) (node (node (lf 12013756563) (lf 7379562406379015110684) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 1098983324787834936) (lf 532543) (lf 532543)) (node (lf 7584194667) (lf 134148204101674) (lf 7584194667) (lf 7584194667)) (lf 3178821)) (node (node (lf 121506572230805) (lf 9297996781644673400884) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490495625) (lf 1044909887320309768) (lf 13490495625) (lf 13490495625)) (node (lf 139104664576181) (lf 134154915053628) (lf 139104664576181) (lf 139104664576181)) (lf 3473789)) (node (node (lf 1433647) (lf 9298059838636526469184) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 828760191729549324) (lf 64327135043605) (lf 64327135043605)) (lf 16846250203) (lf 7895990169053459496976))) (node (node (node (lf 900799099506311300) (lf 1116994970222805016) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737953558553) (lf 134153237331980) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258181) (lf 9002893894868871446548) (lf 7047258181) (lf 7047258181)) (lf 3473689)) (node (node (lf 98966516703378) (lf 981870486714220572) (lf 98966516703378) (lf 98966516703378)) (node (lf 12953526433) (lf 107759388057668) (lf 12953526433) (lf 12953526433)) (node (lf 16040943791) (lf 8560181060790966075442) (lf 16040943791) (lf 16040943791)) (lf 3440975)) (node (node (lf 1319055) (lf 8043708256622689763380) (lf 1319055) (lf 1319055)) (node (lf 5033730061) (lf 118756383096840) (lf 5033730061) (lf 5033730061)) (node (lf 113038991888536552793096246) (lf 909834884116725828) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 109964249595928)) (node (node (lf 131954281660560) (lf 9150666030031676768320) (lf 131954281660560) (lf 131954281660560)) (node (lf 16711885015) (lf 107756703416332) (lf 16711885015) (lf 16711885015)) (lf 139105067245789) (lf 837748701165731856))) (node (node (node (lf 5301739535) (lf 1117005965339246616) (lf 5301739535) (lf 5301739535)) (node (lf 136901614297269) (lf 860288695038050342) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040927463) (lf 9003056024455457079316) (lf 16040927463) (lf 16040927463)) (lf 3244331)) (node (node (lf 10330320810210796666888) (lf 9297996778346138517550) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1026930679425286276) (lf 120953527591004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974505) (lf 8117450199120411656248) (lf 1974505) (lf 1974505)) (lf 3162467)) (node (node (lf 12953329821) (lf 9297996782744185028662) (lf 12953329821) (lf 12953329821)) (node (lf 13893197967) (lf 909801898767892488) (lf 13893197967) (lf 13893197967)) (node (lf 136905775554793) (lf 1098986069003436100) (lf 136905775554793) (lf 136905775554793)) (lf 981891934036115520)) (node (node (lf 1089973376620322962) (lf 9298239987019668127816) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 120410684874907) (lf 1044943972181000204) (lf 120410684874907) (lf 120410684874907)) (lf 2105591) (lf 9298059812248247402512))))))
set_option maxRecDepth 524288 in
private def p22595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ce33981588ce319dc0ac463f8ce20562002c63f000918f631e80048c6f18dc00246338c66001214ac2c105290a5e160829687db10b41f643c5885e0f121e3c42f078d0de621883789cc70b24731430185da0c02171c2c705c539561768e549c830b247204e5385e6394a719c4b71c65383e1788e0e9be70b046f942ff85da0bfa05ac2c901690bf601782fc83a30b340e842fb85da0bea1a9c2f106a50d46178835084970b2c125424f8596093a128c2cb04a10e9617983a49d170b2414e429b85920a6a1d3c2f3074d0c7e177831e84930b2c124424d85960932190c2ef06410c76177831c86330bbc18c431b85de0c6a1aac2f106a90d5e178835687570bcc1d54db985e236e2632c2ef18c9386e2378e1a9bcb0b2c6f24e89805e371a06dc0271c9a036a743c0a903d2386406a465d8e5e1972742c553034e12141a34e11891e3842741c02505f13a0601280ab1cff035471582f89cfb119c25384530a9519ee397867a8d3b1cbc34e4e7b822a050a73cc1a1034639de0038e758892064a739c53705f239c63628720984b02a44c34c2398463092737c6550e4139b6022808d034939ae020804d068d3196026848f064102360468089002d0be617382f8930326041db83b318ad260663283bf1ac521364c082751099324613a825d101d2606431826313010ea617983a8984739ac61183bf192139ae1db83b3184139a60ba82a5021604da6b2c3b71ac9399e1df83b71acd399608f808702dd19be35e866e9cc716e414e430180560c02730c4850955135e26c84d708b11cb6397872c9b4709ec132827710952cae4e789d507362762584cda3165604bc0988b0896572cac0958b189cbf12142534da396462c3c0968b6098130d741b58c08993331ec6bc83b51b45261e173802501a638ac17c43a98a460ea242ac98710a9325e0898142984b309464c83b5192d34de6278d37076a34b21d4c0c30751201644380531009397643c80530ff9396e1a3837b0641004e22a8013034d0a7e164829e9cb300a4020805c9caf12d4033844703761c1c342c6af0d09261e13a8263130d3956018830290ab215412e886c9ca702e41d54e51801a004c02e4e4f804e0374726c01100b9392e0ff8017023a0a82724c041034d391e24684890c2107a60c681e89c8b0ed45b64e4385e602e41d44e418b720a7a6f8c6231be10b8e31382e29c7f0bcc1d4484d909a09744314e3d8ec209d43bc46c9890a068a343c6c90d0d388603e81c885430b241504d81859216e41504d4f822a051a271c4e309be116260ac18b00ce06f2603cc071ade0ca46a74c0786560c9c6c04bd797ae03ec5d4492f92ea25cc710897884c309844978bf506ba3052497c261125e0d6c5fc4c038656117c17c492f86c209821acc37d06b109866038c0306ce2fc212cc25904c238f44948279125d38f612f82671299098612c8845106a098441c4e3b805a036a71cc6050bfa169a71bc36306be35da71ac2c90a2a146414e4e33831601ac0de46c58df61b12718c4710062064a717c46f0a95195637d86549c5b13f427c86109c571b1c32bc6af0cad38a61b383691639171622884530b89154e24785529c4f18243038605033609440b481d09c4b0b1c318818705c5388e31385e6838f1344162807d038d388630b85ad098e10542ed84f31c3f1cec39e87109c3b186416c4e1b8456385270cc68f0ca1166670386210c21161e2c385990c211a3e39a868e9c2f089470ac02d032508d616182349c270bbc02380910641384602681cd0349383e08b811306a538363a386868ccf1cf43334df58ab237d2705c4f51c131b2436d4e078b6a16cc22c4e0589760d442dd84589c070b1c1714e0188ce164c25343e987d20fb41b28dff82aa0272213c5b7084e179a6fec10d07dd37ee26884f49bf313440cb81c89bef18b42d9853b0bc537d6161819709a207240ab82369be716c408782949be3135c3084def8592170c30842ff805e0bfa0a5c523018607ea0a4c14902b6052a6f6c20d077e02a406a46418e6e19022d4c5b90c2116962d485ff0b4937ae31a86be9bcf029402e4d1799fa379c68b4de98ba214e26f3c36b17ad18ee31d871f0a7137962b780f70499378e1db80ab01a937862b780f707ad194e38686529bbf15fc2c586109bbb03ac2ab81051bb715ec6ecc6610dfa1cc2072c2c301d2156411b857b0d361d1c39440df8b6e101a031c0e50016037a030c063000e01826ebc485047e01240d34dd58166036a05ac5c1053902ce05a80b302dd17ae27283868bd317a42fe85ea8d9b1bec36642fd85da0bf2364c7470e1d18d631a86c89ba702dc070467d8e6a19f217ec33b05f9374623b830e8d97005406e46938c761a4a31cc6390d95373e17682fc9b9b0bb41804dcb85da0c0a6e4c61709e9371e176846d0605371627f84a88e4b1a4433fc7250cfd192e38b864a9b8703c407a80169b8303cc07780169b7f01f404f4553809a069a16dc2bf05b5153605b81fa84b7154c226854c84b336fc12c827304b6212a12ccdbf130e09644364dbf84da095413588549b7b14640fd4dbb82ba058c0a34db98226045c1ab4cf99b72342c1b58cf89b730d941af8d029a430dac6904db782be05940a34be797ce2fac1b48d4297cf0dac1b38be696ef0c941958b769b4f36dc60783691b4d36de1b583671815) (q (ReplayFast.packedGroup 6 0x11ec6a78147127a045c7078ed312e625e41a5836f0c4a0db41b584430676356a121c1c711e6074c4a682cd12ea22a40c0840d084a10a44b98979098e16b477d82a7127a045414d82a10c0e16f4282807b02de074405d824303f51416454842912f2071c47981d3129a10944b985ad081a25d42638efb054e24f408a82a10b7a181c14d82cd0302050c05b81fb06de258c04884c982de090c0e8436f899e0d2c28241c7899225340e3836e885b103c4b5436f8faa22a40c0897506de258c1c48957129a134416281491b76353c0a380c7127a045c4b9842d0b62211402a86bd0c92191432e8e0d0e06041c39a85551ddd0dbe268807d08f60dbc1b683630a0b13cc704837688f737b404e84c70c8a3bdc4bc436f9a9e051c49e8109022e25cc7668ee7069b1bcc36e41c792ea13443ea807d058a22a43b7876d081a1094214868d12e625ac4bc892f12c610b426385ad054e0e2478284f312ae1c64387871105ee1b6470687030e1a0dbc0e3873508f6175c1a68c150a62141471044c992ea13443ea807d11520604712863104a6142c4ab838912c61a3422183dd108a25c402980eb09911a362688425085225cc4bc8ecd098e1b6c2fdc70f09e5157e0bb88448a17125c02b8e8e899304141f4ceed013d08ce30c84d300fe10c415f876f0eda1034212897312d616b4766834b05ee1b7437286e10dae1bcc327868d0d7617ec1b783e90e6a0b74119847b0a161304264839b0abd3b4e30f84c70b5e0a9c77d840d082a37fa766c34b1d4f134c1bb451d8a3a184271bc17f1a9d37fe6ff814691531f544548e370a020e344b18ea703ae23ca753c17300ea01fc04e864b0d6e191436d84d306ee0d2c4b981db129a3b1c4bc8e5b8b6e108c2f34e3791523a9c4ba87d5115201d472d81d3129a187c0b98e371d3f192c35b8ecd05b938de0b98e9f1c6e3b4a72dce5b12f21f54454807502e623cc03e809d0c8e199c76b894d1e0624f46c08109026a25ac06588449daf23cc4ba87d51152396c4bc8e2504a605cc03a807d013a191426886470cce1b6c324867b108a014c76b8957092e06e276bc38912c625ac76b80cb127a042c09a4e5b92ea1f54454807502e6185c2638f0511e6074c4a682b31cb63b1a782c07d09a237b2781c10b054a04e2763c2b31d8d0cbe369832e9e03182c0e84eff88da37322afc55f088d3bf630c8efb85b6176c77cc70d0d653bde36d83771deb0d241a589730b6e3b12779c6ef078d3bc602a809e9ddf0654129824f04b13b5e2dc837706920d2c4b984231dad3bb632e86489dd7055476c4ee99c1a1912773c5b11dcb0d2c1f74ee39d460412770cdc1049d3b7e04283789dbb374404e440b8b86102a757c4cf1d5d3b6e03f8379065213d276cc2db1d66027272dced90d6617dc72d4ed99d723aa42794ebd898e185c210810d0b5a0d2c2ed8ebd07dd3b5e09084088cdf176c33787429dab04e4746ce8d01393b4e02b89569da3043c1f74ecf83723b3613a88449d9712140d24ec981d60412763c61905b53b1608b84089d87133c1bb431f891e0c7a760c10d08323afe2d683ee9d7b1abc3a046f98242170c20444f781fe198c37c44f189ee17c42784ebb85ee25aa75cc1751d6f187c16d4eb58bee13ca759c64d0d713ac601481929d5f01fc1bb4ead8e2a13d2755c4cf060e0de271bc3891c6e0272754c6bb0e353a9e20e896a9d4b00a4702465b8cce196a751c6610d713a861cd83ec9d3f01d40504e9d872a0e3c4ba89631d37125c74cc4cf09e93a5e36d86449d2b02940304e93892e37ea748c4d303913a3e04f8dd109e93a36325866a9cb71c342ed474b81d61d2a72bc00b1c7d38de03f89629c431a1433b4e1d805a381623581929bff045c4b94dfd807a00fc0b74df58c7a19d26f8cdff02711c1e0ac87069bdb02742798dd18c9e1c6a6dfc00f00b9368e2328e72980716b438b485580fe027a3a7c0c30a4607f23a6c0070022038a3a5c65d02090fa621683e88e930bc472d47478316395a1acc2f106b11d161328df481cb099c072473d86ca38da39dc01f18051cde2da8df086070bc41814735858a388214ec2cd05391cbe6d188548e4f0afc70e4717885a37f237ec2e91ba11bee1788e048def00946f641e5831a079216ec2bf05b906f60c581bc8377062c0dd46bd82f636fa186c2e906190c461748310846f0b0c11b41c9858a07220f5c18d03d5079e0c681e685b30afc16c42d7857e0b5a16ac2bf05a90c3e174830e87d710b41f543ef885a0fba1bbc43106ed19c635e86708d771af435d468d8d7a1a32331c6bd0cc5193e35e864e82b31bf40ac466d8dfa19b236cc6fd0db11b8e37e86e28d5f1bf437b464d8dfa1932330c6fd0cc1001635780048d5b1abc35646978d5e1a5a31ec6fb0c791c5638b87148dc31c5c37046898e2e1a2234cc72f0d311bbe39786ee8da71cbc369470d8e7a1cea379c73d0de51b9e39e86e68daf1cf436b46a38e7a1a8a381c7470e051bc63a386f08dd71d1c37546db8e8e1b6a350c7470d411a6e3a3869a8abf1c342af471f8e1a1c7a355c70d0d55135639b84d48dff1cd437f46338e6a18ca2fdc74d0bf51c2e3a485fa8e0f1d3c2fd47058e9617ea381c7450bf5157e393855e89ab1c2c26a44478e06111a380c701088d1bfe37f84468cef1c1c22346758e0a111a0acc67502b1) (ReplayFast.packedGroup 6 0xefc1dc83b314d629d453883ab07e229bc53282930741299e292822c8dfb06341738201044a386c5588a8d157e2aac284829307422acc1aa835706ea1bf436786350d2e1afc0f582f901620ee455a83f115750e8625b8e211c6501ae00f81a9008228b451482e7059a0b2c0d184510342003c2398453089200440198f39152a3cfc54f8a991516385c7a0818b14ce2aa41df82f90d7e18d4187831106ea0f0c1aa8aa1096e01ac37f863307422a2254aca2d00822a540d88a19154f0dac5174a95945a01040d88a2494530c941958a28945b2c0c79f8ad9152a062c0d48ae5008228b4193803905ce0b2c16684b50342068c79c800f08a211cc553835d15da0d541ab8375061e18e4380851106ce2bc41f88afc9e7f3cfc56c846316053d0616582cd044e39e2424c85904ba212279fc45b08be2b7279ec0eb1b263764080499184ba2642612c3bf18493cee003801101c10a1e16582c7050d3cde3668f3706a93ce616482cb059a068400881ff08a6068a79bc375061d2a1e29b82cb059a2a1c22481a29e6b12d437f4f3385960b1c3974f3184020a12791c00b1b952a8e2288354950f2a1c29b46378c7218da544ce3f15452a1e16582cd1b96001c0d041a985960b34247804d03512a0616582cd0d910c3623b830c94ff0cec17d49af854a0acc4d7430188da0cfc1804a7d867a0bea53dc46905f5298e16482cb146f030c29181fe915b0fc421546898d1219ca29bcf2314c628dc29b86090592180c0b08167150e2a040a18a7b02563cc44568a7f044e086454485e314fa174414988bc9e632a0454385370c120b2430182c7116a0a4c53e82211512178c2e888ca915b097454085370c120b2430182cb115a0a4c1538a7d11663c9e11085e29e4714dc30482c90c060b2c163822b044a087c5448a7f14fa2a0454385e314f61744149897f04ba2682790c98904c621ba49fc2a5127d3c7e1498f1d896a3052542c29303d52a0e28b868c9137227444d82a71155249e194847700720c4229bcf2105920b2c78b8a7d0a6e3c7c4938a81052629ea29bcf1714fa38c45418f311e420b2c1638a89150a298c7938025077e3c8c494850903d21a5434786550e3a034c29b82791e393c8e78b820d14f92a1654482c905960b1c4ab802d150a29f40c9820708d629fc143cf23050d3cc67188a8308c62a1a790c2cb058e0a147904f2f8a1214da793c2c90596029c05481f714f93c8679082c71e4e29fa796c25d12893cae16682c7014a13fc0ef4f298a2e394a793c25d04c620e2792c2cb058e0a12542ca8905960b1c016819308d62a1479181c7050e15cc53f4f238c060b2c30682c7050a1682790cf1714fa0b2c1638f1f1512081c78e4f1f9e2e29f416582c71c36298c1028f1d850a29fa78dc0291e3311bc0c94f1785920b2c0fc81f7089a3c56005819280830b2c166804103411c0e26884f285830b042d787029db3187c0bd8ed89e27227c4ac82ad12691476290851c8bb716bc2ed4f1180ea05cc09c4f0f892613c2753c0851d4d3c361b58c569e1701545b64f0982aa0fba203c1210b86101a783c62b0b453c163158ef49e073acc16e4ef78b5e0a5277ac18108853bce075855707893bbe210866f855a19ba76bcdc1002e07bc1264ed3899e13ca767c26701d2156411b4ebb825e04c45d44e99892a3a6274fc0f707b5364e2ab85769ab704440a140c184c21cf46ad836b1b2502f606080bd02dd363e6c78c0f06be35c26d3cda71ad900ae19f802a9d3b18642d684151df537fe164811502dd37c608a82a084670154119493d81da24f22fdc4290302353a23dc1730c2e01d423d44af8e0617ea256c4ad089212ba5aac1730c9a19b46f843e982e6032402a83e9020d18fe31f865d01f925e602a810492eb054c14b4973819205c409b49718b5a176a02fc02700bd25ae0f18df292c7078c14a4957816e07da4a6c0f707b1101617982f1080924f62ae8234925f3bcc36f48f38ce21b92337c10b0b5e19bc09c48a98cba18fa422c10d07d91a0e32a86828c7b18f434147d58b820a823b7cd3f18920efc692476d9bfa0172015c02b1b9d1d2e32e86b505b9196e0b880cb020e196c09a46e1822e10940a346bd8896115c2a7468d88ce153a309c0cb026917c60bb8053013d16c616d81390abf19b435c453180fe027223dc4c71e09071e0e3839508f5141623584aa88f714144ba847b129a187c0e3838f12c6133c1c9895703aa23cc04284971d3a1c4c387871b0cf6383435d81c905ba06ac767450588f625340bc884488f707640e3442d89a237e434384f286df04440898016846703a408241c78faa22a40e38391071a255c4b1823302f6076c4a64233846601fc0c081db03ae253447980570d7a191436d8ecd1bfd090e08b8146846710a44bc81db03ae253411988f2838f1f542af89750faa071c30f894d048601f40e988f2848725d43ea82430712255c24b8057013e19243698ebb0661090e0e38613115206044ba861712f210a4221861f129a389412985f10faa258c1cb8ef507ba0ddc42289710dbe014c3a541c791521f540e388f303a6090c1b7807f12c60e240c08147022e25cc21687d512ae015c4a68845051e018413a8b5486df071c47981d3129a1f541b7838912ae015c74f809e86df090c0e388f303a625344ba88a903021f544b18397099e))) (q (ReplayFast.packedGroup 6 0x15f66398f0d175115e62be85ef0af13e4629585d89f1f0db45f94f6987b23da41e94f8d940227cc29789589f17043c7c4c34d1d993e1e06680cb112124be04280ed81da24ba7c2c52b0a5a20fa7c0cf81123a3e0e29981c69f0314b429588ec925f0c1c2ae892e9eff10cc2cf4f7d819604ea776ceed02053dee00a801101253de60f68de49eef03dc1284f7581da0f127b9cf751ee6229a7bac0c9019625a279ec0cb0a563cf27b9c0cd11c1226644c80cb12553dc60648eda925f24bc1bc4ee5821a3b927b7c5ef078d3d3607482671bb23d327b6c3dd12993dae17b83309ed303c41d54f6783da390211ac0e90469301e7518ef88813108c2044b77980e2dda7b2c0b301f13d8e2ac82670af50c4e18984e69ec302fc0b74dd99bb2041267cccf917ba2f3c1ae8bd29ebf048408c83aa9ebb03dc12746d186f21b6c3684f5b87be169a6c3cb971af60c9c6c34d919eb610cc130873d1b2a35741b38d909eb736ac606836b1add360e37986b28e6302f41d5414f971a35c41938d82829b1674256413d819203f209dc13b029a04f2083c57d0e621984081c107029e040a7acc153026d3d5e13d886a9eab01340d24ddb8ab2376c1194ae58a5a2b925bbcb8b16ee2db25bdcb7b17320c945ba4f538ab203a43834f5186ca0dda197c32f0dbd0f1e18383c69e9f0ca41958d529e9b15642bd4f4b868a01827a4c115053d1c16382857a9e8f1cb43894ce9852633a25f1cbe306ba2f7a7a2c35f17d518d631a80d49b2f35fc6cb835f18353d0e0be81429e8300941df85091b453cfe021831c9dcf142405481ea83d302a40f440b185d602c21acc4b906b112de23084b6846705dc1194ddd88be37722d4c2c90b513b360428ecc821f043c7734df9858a37e2143c225050d3b1e0ba8ec68dc30604370473b85ce1cea0ddc067096a06ea79cc3f106ad25362b7894c9e6f11fc2408610846b156411a4f3580960c6a796c48706393c8e023816e850f386c70b846b050d3bee28e81fc9df305e40804eeb82ea05ec0bc878c9db7208406688e29d5b3ab476d89450192219a76dc0cf019620e2756c813113a03344614e9f899e01fc35c86b70c9a1b8c38a8edb013d137626e84589ce701fc26783789cab061c31884429c7701bc1fc83569c3318842cf4de982fe380a6f1c3a7089a3c8a0f4c50903d137761928e828a9714642a54af388de2bca580cf2d125529fe2388a7e95fb11c472a4af3844e064a578c0a51cb12bbe1138f1a847308e40fd801114e92bb601282f90d7e1a3c05481e91d9e261a575c18b08b63cd2288c0b7043e07f42268192816302c42888676959b14440588acc95cb14bc5084ad9816207aa568c0a5004e39340704acd85261c92565c3431d2923ce4798376915322a407f42238a3202dc11181fc8e0b1cb43824abf84f6377231dc63b0d85020e28c81fc8103020404186329577034c55ace6f0a712ace30f84cf02f62ac616e8ead0d6d2aae77c85d89553001c2248dcc954302dc71d4a4b8a1202a417c86bf0d8e1b0c347865714952a7e31284291de916c6210807502e6185c1598eeb0b612a662e1812105412a5e15982ad10b12a5630c85ad1df50c7e026831e951b18a42d345a98c4616a2545ce1903d52a2605e8e3e950f16742554a85890a29d2392c1eb0e4a3c72540c483063929e62db8402896f085425b812b0e4219546f14a758472069a538c5b90bc529be2198db294d708e40fd4a698c0a17fc2a385e294cf15bc74f4a65801e0d52531c11d0535294e1f88e5294971c7c519c1eb0dee0ab429c4a199e562862518c1750b61000600081ea945b165412d46978d761cca33bc1eb0d2e19da354c68f0d5128a630e85770e661aec16e4a258c3a0b7250fc34300c12876156899a8c6b18cc32845379e2e14dc52d86cd0c6a298c5218a330402292c0128a3f096e1c8432a8de3025e294c2198a4e92af06b4020450785920b2c28346fd84323c5a366c2c90596087c4ab46358a6e1194521453785920b2c52f85078a3208840fc44b7876e141c6f443a183ba12a2188c4c71bd906a634e864880d70a4c54840418a6e2a045438537152a28b479f804103520b2c16681a1034639e479c8033001e0044224845108a611cc0358a251442287c5148e171e822874518802514c901ae16682cb034611440d0800f1cf20804239844900663ce454a8a2d1e7e06a40358acd155a2a6c54882e90652385c7a0818d14da2b8456080a90a120a4c1d081eb15a23cdc34a406b859a0b2c0d184510342003c2398453002200cc79c8e79152a28b479f8041035228a400f806b0dfa299425b84450a2218d45588a8d156a2aac14983110d9e1a1460a8a3c8c6b0b3416581a3034211cc2298011006606a47a08aeb152e2b2c579829306221b3c3428c1514bd0c4618883c31c7d12de0c682e7059a0b2c0d184510342003c73c820108e600cc0d486cd05f21afc31a868f0dfe12dc7a08a79152e2b2c0548a84896f2ac4546830f096e0dd41aa8ab28d9b063417382cd0596068c0d0847308a6004401981a914ce2ac45468a6907760ed455d8ab51c7e0eac1f883c315660c4425b86758d9a19d2533c18d05ce0b3416581a3034211cc22980111e8229e454b8acb07760ed41498b0115e60e841d583f115dd299637e818d05ce080416582c70a12299c14685711ce6) (q (ReplayFast.packedGroup 6 0x2b8428486cd153601ac56e8a910e4a290a37ec8f711261bf454d489391ee2b041438a6d059205840b382cd00d6224c52148f791ee1b3454d806b80d62b02366c53715ba1b3456048f7955a0b2416582cd058e23dc12e88fa8d9b0b241658a370a0e1b345698ae1096e29b2449c1430256224a497c4d3125d33860c580670c6530e60188dce8077062401d4c3199c230e41d98c3099c30efc1da8ce0908b3d54048849e828b045c0c0842502891bb620988448bdf15941e943c58bde17b41cd83c507da1bcc37650498506380a823c4ff0b4d047e24183188237047c08d5045850237a2821c2531c49410613e8e248e8704842e1829e8d771d0c35d82da8d2f1a5c2ba4ddb88da0bea08dc11b002d157e1338dda85b3157c16c440b8242102a2ddc5bb0b7e1162365c0090d9540fe1e483f11e72115c1d24dd3843e374a217c5650b3d0c36218842f061940f623984a88997174423084ca9ff302147fc503b8a76150426e50338596159c3084abf82ee014c55f449f809a40ca24dc49f0936116281ccca919660ca459c503781fa02660ab8098a06b20ec02987caa067123c18e503180b2015c3c84f8d9f1a3e0c4a9852d13e140be02988149f0714ac7c1451b8a3e146c3084515890a069a289c5150a261842816c46f0aa140ae06b80d901193a460428e90956f2adc0b75029832e1cd2813c5f90af540962b1856108b1408e16e81570d6a19744bc50218c5a0a0c6f44ef382f63bca68ccd0d1a320ecc67e501f8aae15ea80ec56707be03dc7ae83d704a209fc3a74f0382f6014c779cf03013d15de07585570c3a0b7435a865d0dde1cb477c8ef3076e15da4bcc17712f13a8e7518fdca03712742508e06a033125430d807d1bf61a1c6fc50178bf213d21ecc56507b1405623286f70a122ad2285c4d100fa142a6e6c4691b993e5e224844d1f2e3da41d580110639404e18c8faf2023122c308500f89263d1c7ef4f019e020942023c047063540362688fdea01705ec16d4fdf8c363f7a7fcc4d31d4e3fe40e44d679aea0ec46b350098a2e0e9263fcc7f1af9401e2678d88990f09dc6435005805e373a801c4bb06a1039624c80e4a00315c41454fff851e37927fec5430bd13fee24f849b1c0d3fe6371868a87df0d2c2678617098e10542d684ed0e321abc37183ef1fef05541bb48e9854e23a27f9c49709e112de01084b69f9305dc7e44aa1843e2a82204c5b708113e4e2b58f92846b099c11a4edf89a63b7a7aec56f1eb93d562478f5491e710c44794677831a19da216c2c50859132616684c89e5b0e047964feb84ea09dc4434f99836e19ec35a4f9589720d42793c0a51e4d369647e8903054a225263fcda5076a31fa793c4fb1fee0e3c1c981d51f2a3e7c7cc8feb1fe607647934ff78c0e180421985e69fe7181c30085e303aa3fca793c60b1e4e092c3978b529fe72dac7fa80491fe53fd624481a29fe7182c110824c930b2614131886a970f2e1c7ee4ff183da398a7f7c47f1fdb11ac2544c9f881a179a59acc9f172e06b459a4c9f836206ac64f4fcf88d61382793c6070c023c9a7ccc6070c023e626d1c4870702139a6c4cb871d6d2c6e02c810496272c4c1928b1a9a2b0cac1938d889a27126424b8a0e9a0b126424b888a970f3aa47ed403b807637d24c3c0ab076a261a5b5c4890349007e00f8da296632cc41df83b51a252cc668283b719f52c9e5b58b25164e0ecc5984b6b96d60efc1da8b8696d72dd41db8b6a990f12547e74b53990e34540d78b529fd718043058fd69fd300941df8da29f8f148c7e340b183160a4c0584fe78c0e18042f349a5821a042c4d24fe582f209e47ee4fcf8c3a3f3c16e4fe38c1e3f8605e83a69fbf124c27a4c6798ce0ecc62c4fdd8c3e0b727edc61f09e53f6605b80dc97ff0c9c5ff461382e2184a7ebc5430b453f562d6810d08320fb2189c48706253f4e3d587f09fa31804221873d8846098625c837d06a1030613080c10e7a0db41b48d5e9f9f1a5c2bc4ec58fe20ad43e44dd986ee0d247624d9381d637646c947ab8f561eb415687da9f9b131c2ed4fcb85520aac4654ec5884a3b123d5c2a705661eaa537ca6f1b5d3f260bc81710f593f1e06183aa9f8b3f147e387ef04e61e5a7e3c26b04da1e927e2c1c70f9209e43c84fc39f860ac415987a89f871ecc15787d69f830aac45b48999f4622627dfc15d049d2b662848ad89f7b035c0a14fbb8552265a7dcc1ed14c53ede68e8bdb06d634027dac2a7116d3ece24383209ee30d7c62e4edb9ee23b6a7d8cd3b1a4a0cac5af4faf890e0c627d6c18508853e562248fac998f08246634cc193c2231c156899c987733dc61d820d19813dc67b880cf110d370e7ca8dc2917b0a8c15782b111793eb622584e69c6b38d47174fab855e0ac44744fa989720d527d3c0070012024a49ec1e312793e961958b16820309e40804f479e8e15e26a1cd3d0866350a7d1c0c9019a22c27d0c6e30d713e7e23f84a88e4f114c22b84e68203032c0bc82b3083e1c9c35a86b90cba19b40804f9d84d6071a354c6a905753e6e126824b01e606927acc1ed053d04067ac81009e8b181c30085e289c311fc25344dd89c21372699cd331e8a34aa7ccc2270bc53e5e1eb83d301ea0c727cac2f305de0f4a7c9c1f104993c366f082848a5f033424a861b0a5e041a6e1cdc307b1) (ReplayFast.packedGroup 6 0x2db45be835d17190c2e7df8e02861305e413a8fdc85e70bb417982e5930235cc63a83b51b3901de30285e280e70c241ce82e50f0a0c241ca838f0f021de403b80730ecd01de172878500ee1dfc20187690bf61dd41858f8a873b0e4c3bb430b881e1dea184c40303be3b741728785071a1dc43bc42e586121d9c202877f1dba1dec185838d0ef20d2c1c882e486173b743c084c708660bb41788d8e8613100c3b482f105e60c24156877508160c2c3bc838d0f0211ec1c7875486171dfc21084030ed20d2c7c48c0286130c243c082ed05e20e541c887550eee01d4056877b05ee2fca184c4030ed211ec3aa8309071e1de2184c4030ed211ec3aa84c709a2185c21082ed05e20bcc21880851d7a1dfc2058775187e1d0439c873f0dc60b0438a8edf0aae13b43c183930eee3aac192877d07be35c2172c2ed05e21ddc17b84331ab101de2118ee880e71d4417282ed05de0bc41798edd08461dec3bf82f7069635346af8d5717e20c2c18484bf098a0e741cf807700e637d2201c1d508053a3e30d807f099e1254747476180a61d823b1c0530ec53dde227800d03253d961f18e548807074c2014f578506389255fc61b092a2afa774c2f105e629e21a6cec3069a1c5a3b8c75505da0bc4214842307221d9c3bf877b0eee01d41a582f717e11d7603a81388aaf0bbc17985590aae1dc4533877c8807075c2014405884a1012201cf570ef21d5472884031dd21e043c2861705da0bc42638b7316fe3b4c1af87190c9a026a2edc2ad0bb5100e17882f30eba1dfc2db842308051d763aa8ee90f023d5c3bc807f06963b0c372864f013e05dc3ae4f5789ca0bbc1788091070d3ba63aa80530eb9367e6cf83b518ed36666cc8d6d076636a2202c117080935466ba8b6f0652354276ec2ed05e203022f5c0910bd53b660f681c099830acc0b5493f82d622f449f4a5784f609dc43743fd8c220ff44ca49b383da0a3a197c32f1dbd23a6581836b14ad207e7b9881f019e210a45dccc111d222ec15989b291d30a944744afb81e22bea759c06d0979388e30586010b4d387e29d854108b1290e3168a429c0321bc15588589a8b0ad44d04cd98aca15bc1454a718c4e29c266bcc73077e36ba222c48b0aca0c820f5c44503d52bee2b283d695ef14240f548678392219a000c293000206f2562c5d71c3e13ba55bc56f1eed2a961f88fc694fb11ac70b4a7386d62bf466b836b15fa0db42198cd8949f12ec1fb8356932b146c1d5498980da0dfc1a948b587ee400a459c485113711ac6e2489789fe12b2407c3f1075517766a283bf1a4d141e759809a88d30ad429685dc8273042c15681388463112c22b855082db11a453e416b913622f47e588b482c305847008e3100d505862838231154a05ac0b6860302c2059c165860d058e388a283c507046301040b5860902da180c0b08167059618341638ac5101e08ac1128afb156e168c1188af70bc617444ca82771311203e5398ac502c2059c52781430256203c57d8ac50082182430182cb059a2bdc2f185d11166065c44b480f94e62b14527812b02c2059c0a1804102d605b416582c7044e2adc118880f04ea22ba711c219156e168c3974e019c022bda283c507154938061b58a4e87a311ac10081928623115c1d541ff8a3a07fa0a8c617062104ce3238667026502861e883208137026c0a880a09bd3186c35a86b70e5a1c5480b857a9b6b0b0c07486708a530d946c744c38a52130c2eb4a3182c60a7a20cc619021a1064518468b80fe3b620e4cdb51bd2221c0e4881903b21e740b981d31056389403e8281109e37e4345864d00ea02726f4cdb50c3612540ec879d039220640b981d3105601f403a8edd1bf536d60ed88849a1b16e47114c3f8c2e3f320c1c62d0306380a444c62d2091220e22484530aa110b63168de88393074c41581c9111207640ed879d110a01f430b84c7085a1c0c42787130e5a179444384951c4a094c13e8f850af117963169044839307240ec879c8393076c0bf8627084e220c171888503a620ac0e484d1109e0a042f2888710fa186c24a84f515c3382476641c9910a189c415819700fa13440e4868b0dc62b84213888295c33b342f2887c95bb015c5c54aad81221cc628d87308bcb2214556817f05c6094c2148a9f0712353c0a688730bca213c1408887092a015c30d81d3105637ec569c713158319ec0dc45e590ba21cc04a883f0c4e08bc0f18ac1110e165403085e500ae125c2d981f916952b061179000955b074c810888702fe0b8c13e884f105607640ed879d203222124bac975046d2a6e0cb807d09a21cd4774809e83cf142414981e69523181c3008a6d9e6e3802521c281142f159c2d348fb87e60e92072c19701c923de228845703fa3e6a449c26f04f6071a3a5cfc714cd1c1e0bc874a8dfb0bb4056457782f215da076c4cf01d91b367b2816e8d27118c22f84651b69143e67e8d0d076a30fa286c2771ead0b4e445827513bd0af613a888e850f114422584a68407115422784a683cb0b3431784db0c21070e16580ef1ec207062b3824c815f0dbc0a140ad88660302035c6cd15361bf450b804105920af416582c7050e2ab41188a4300d62b0456e8a9112f6080c78f82d105a6070c0e086810d2607940f380af015a143c2868706850f1b3454d828714da02a47928201044e)))) (q (q (ReplayFast.packedGroup 6 0x146c71f481f9ee6207c4424e2f8a2638ba803c01501252ffe02281a09627401c589832b17fd40463109032a00f2fbc5fb8329162103c60a580f0a0030eec62a4bd798aa0efc64c4bd397ae2c5a1b0cbdd17a60d845ec4ffb98fa31741958b2e9fef146c5444f719ee2318a5d3cba5175a0d745d34fdb877e0ef46b6431d890e0c722b5c56d0ad611627ebc4bb0c213f3666b8d709e9f160c2c786109b0f0efc1de8d769a63005407c4b79819a040a59fc5890b36184255acab501a92cee6c38f4f16e60c945bc4755a0722cfc3aa8b3a967f0c941938b3e8ecf1d9c6988d1e9f4b30347d28bf29f97159c2d04fbf96be03ec6244fbd8a863ed631085e29973069c1b78c0902dd148e30285fd0b41030e29180c3197134c6698832b16b53e7e2898458879b0f3418d4f9180163dd27c4cf891f221e44067878c9f23032c06687a89f131e743e780c90f6103160b281690189120604181f901de1202252c0bb01f112063a9824f090212927bbc20103f51c0625887009eeb14740fd4f5989f23e7a200c40115213d4e7cc82dc824716dc091411d823a3d2e08c80169a5f2d7c1938d2e9e5b2a647e348a9858603a44544f238c4a108c22143cf879e0fcc1fa86111b823cb278ac41f1cd13c0e04681d0808b0124022816e9d0708047184e2b9eba0ea263dc4651d0507a610681e898db0efc37b8e2b0eb5319e00a80e098ab319c63d8c6d0772315263dc3ad075e317a633cc6718f53ba60bf8e7a9cd318547c842d982ea0a9416c8e689dc335642d14edf9b820c72217c62b07be10ba76ec453089a12a276cc44d094d30962328c249daf0d042564ed188ca0c9c6124e9f9d96075c72f454f88a6153a72dce5b032539b62c984670d1a114c3bb4e5b800e0692612c20d184939460528f4a9c9709bc13488629c8312142544e3d841a405270fce1f11ad264613b8990955b13941668aac9c3f3ed445f4a97952e204415388129b7f00246df45699eaa25320d4c1771d9e06a404e43d58a1211842e884b50a721c7433e868f000103c62b480f107a9152e23385930a951c0e30b84c70e05385e2b285a29c0f131c5c3475d82e610843ae4df5869203a44794dc180963c8a5aac4a1093a1162203c07516a9048609085c31eb10a7e09085c3080e0ea414f408f811e005a33ac5171ebe39022b4c3d3129a15a40fd430f8cea0c3a6cbc4850906013c00b4d8f8b6e178a294c415099e14a24b8c617098e25c2603c0cd04d603ac60382d48e57088478a8082890f121c80846e78af20f04373872a801b003470f45bb801a16ea08dc00d023502be00680ae86df00341b74d61801a406a6afc00d1ff5356600690249aaf00348154d4d801a3b82687c00d2075126e006849a89bb003426e4cfd801a3b5a271c00d09c533060068e6c89af003426b4cb9801a392a2ccc00d0b31324e0068e06981300346e04017801a005a22cc00d08b1300e20a84cf098e185c2d685290e82175a600c4251ca92fc619c84a88cef02a428486769523059c308439f882a0e7a202c4d108090bb616782ec83cf082c0f3460f8c1e2a42570c27f1db1028624580a091f7147c47d408d801a0232558c2c31ea514be13d852e84cf0a8c7e5423384ce08ca555c1111f792a6e66e8a3194e62f0a04bc053012d24fe3128e5a8f171ae416a424382fe090a3c4c07f1de51e1e0bc82750ed11d860bd861f0ec11dd603f87748f0b05ec7ee478384ee12543b4478182d207423bfc5af082a0d2c768477d82f6401a3bdc2751e050d361a5834c8ef305dc02980fc8eef13fc25344df89be07423bac61d1de50f1e1408f5c86f30c1c36d86eb06f217e41e3458d82ee40da2c0c5810b1a18421dac3bb076a343a3b9c60b0c02167a23ec61915560b5a01dc47d00751dc6156894e8ed71dac15882af11c91dae4b682b311451da630f8ab08ecf1d9c5ac83291a511d9e193832516c51d8e21981488ec33a7c7ee475f80a604123adc46505f11d6602c8b2c8aaf15742ab475789a22b847ed4755865632e23a9c567049d1ce639c8d788ea3365c6048d6106ca2fea39cc4331ae51bf615282da8bf7186c249855e8bb305e47ee455787363dd2294c6e30d5e0d2c7fb8ebe85e302b4009400d85e21bf400644c58c56110a20cc2b30831115630c8ef2889f0c1c76f44058c3e13d2201c17700a62a6a1cfc34b180504de0ba810d026d0e762d686190bb10bce2b3824a85df045414d42ed998224fa009cd8f002635641b28bf280270d74009400d85da029400642ed9ca20032009c36b18010036006844f05da115417780131b8a2dda0eec1ed049609243028a3080270e7400680131eee0bb41cf81dd1a2e113c70b822705e61e1a0eec2f1036236341ae8daa80273ddc00682ed16da004c67e81b1073e35ba009c44f05da11543af80530eae004c13f878b095635bc24a81dd0f11004e17687730026324c0cb81d50ed50e7e227845507421d5c029875e840718142fe85a280e718847eb400d85de0bb41a384ff073e01cc101844f001a3d5c0c9439f873e0e4c1c482ef05da0d1c2488403098a10141ce44c58c3e1d643a984cf02f22ac2202cab30ec1100e17782ed068e0e7c30f82cf07260e242488e3d099e13d438c864d0dc60bb417882750ea605ec03f809d0a520dda1cfc39305de0bb41a384ff0eb61d8c1cec2ed05e2) (q (ReplayFast.packedGroup 6 0x334e7968a3698ff0d7c1b58d94989f09dc4104c2d838e20f413c89428247068c72385b9032a01040d181a117fe391c007801102452dee7148b7306da2c42109cc7f1cce31a41d98c5a840f2dec68a8d55065235f2102c2050426081c6164205989e08146694d979b8205bc76f808b002d25ee531829b02ca365a457c5651eb5098e13188ae910f221c433826d107d06b685a84ff035a43041ef83e312f60e3421980ad217e35424bdc3e30c5e076c426897b20e5430627f81ad216a0e4486281db0e5e0e3421990c0a18b076c69050c38a320bca860cb331aa32cec589836d06d6354285fc319063629962288a64a17b38946904f3d8c2a3cf285ac1ad017710cc5ec40938022024c05d50a986fe05ba4bdc2f30ace08842d04849909209d4131897aa0d30dac5b7505596520efc5c74ec59f863b143d65025a15241a25eec16920a92f6685a8bd906d20dac68d4bd997ba0d9c5ec5003a04a363c80150bb9b022a6483250b997ce2f7c695836d1a4d374e0168dd29857082c10a8c2a835b345c27f81ad03ae42ec7aa81db21722ddc69050bb8c52388c71c903320b542e60d684ff068e42de0eb8f54835b13fc0d650b59a0633fc1b68bcea0eb0bcc4254feb9fd6219c13d89d0a057146c1d24f359e6a09d483a4f358f2e09dc3d24d359a7e34941d98d349a5f34bc6924f21809a353254bca97205621bc152886097a701d45e9485790ae3c82599c49f1665326e79b845896a715ac1274b339eba0c6479a848b049d06b65a981ad19362cca859c4e5216506b60d681ab1715326e0d881ab193542ce04881d0a1632c740d88c1888c715ac125445f88be118c68e4c85835e321243cc877092a21e2715ce2b146d42be02981771d1d212e42590af1072097441a50af84ea098c49448f79d96004447b50ad912621e4138883aa0f302ec0fe506f814a41e23b5c76b20de2512854d0a9137e0ad445f50798052396402e803f007a41e4146828f04323c040ef90ab8722018283cc02900ba00f472c806115de287c728877303a20e440ef4a1d937a12544dd49af935e41e450e89d2a1530ac415788d6a14f131c7f949af935e41e2852c08d09bd009e0138141027e1db21f0c3e11299428e1f083d8a02f405c5fa812f1749405e098812b18b131b60b18c6c9ee3094c3a9907c9ec3182c80b4e7f83fa1c9c77d4d6b804a39fa05dc0bb1ec1315605980e097af2f5c62a83bd1ad5285e3158a1698a70a3c142862b0b3f159c2cf460d8c1a180c2d0440982b610225d3cba71ee20d941b58c52a14311dc2848aeaa13f3f5c1a8440188021cc25a1c0bf01762d0c0fc509d838e126424a8954a1373f5c1ab509990aa425e6e88ed2909709bc1348257109512ee25c84bb0b0e0a1a84ac94504ea20fa849c87312a60324467509180523814758846f0b49423e39385129faf12e47eb508d8192040a59fc4b909762cfa845c3f1074d41ce725907312813e7613c8f9ca023404414250898bbe41fa843c26904de219a79fca3d06d62af26c6c499092e277a6b7cd8d06be35ba77ec5f71df92a8e1bd8aa31e7d3dfe3158f7e90af09d412e8856a10b3ea41aa83530b7e3d3a841cc0b025631ba286ce3f05c90fd61fa83aa85a71434169508188a2112c25442bd857a278a638cd6f18e20efc6d6507f8c0a17f42cf4ed988a63b626cec3ad1b3941f6833898304c6219a83dc2b3132d41e645c88e5054e230a473c4970932239a83bc56b1a993a6e6f08fc70ad139360058e4c9c7b18643c44c6d82ba050a1eac20b07a92de61398b7892e3009463645bd882a25c22a5c61f1d3514461df8e3c843b00b428841f58b7a07d2050c21d0a95012e02580a09c8f06547234ac58c2e2b1274cc61b1d31130e30d84c288d31854234507584f61fba6b6c1190541315e6b68d73077a315a4c8c991130609944e84973821625ca839c2751075400682f889d04e223226b5c3b1200235aa838c35106a6114400781a4a0df274c15a88c2a0db09cc4e8506b84da09ac4434d4584ea2a5c6a241f583ea3a2a833c27504ba213a7c8cf91032534261b28d089a8b09d4833886083e707cc14d47718ee224ca133c2671a8935964a7839f1291326615289aa962b2dfc58a835d16392dfe1b5835f16fd2f5e64c8bd71aca3152834c89f12820acc4ac5067854a40aa832c06f06a5418e02281a4a0c3144c346505f84d209dc0e3505d81ae036400b4d23877e0edc69142d78c3a0b5a82dc1950346391e0208e468ad315a455b4c0782f2301a690cd2110c609dc43c5057a0ae34a282ccb5919da03ec623505796b206bc644505582c601c4604505386de1b32828c3a905c9413e15081191eea3a2a06ec0b301b941360cb8e908aef09e42bb4f4191263d04134827110d93d060e3827b04ee20e25a1c2c902dd2c8e5b38b5916463d045a1400d801a178a825c24f04a2086414749b3849e26cc128504984f609d44644d2184f609d44de403b85d200ea5f1cd2117c50f366e083cd02dd3d0e7078f429a430d946905045991a2d940d78d46a07733d45e6836b19d940e655b849f12992aa60d18aa9034140de07b856f03da0942815ca971045013e027836ea04b188c2f140f98aca03e280dc56b04a140662e085bd16a93e1e30d857a8c033e1c40580cf1049168e30586010b45405e30284bd0ad534c60078d30a02b) (ReplayFast.packedGroup 6 0x8ee28e823a90b3216413a827b133d216642f827710b13a8620d8c3e9d1f174415d4c8388d639022b6c5630ada0a2a11ec5ff047a320a704c34b1d5e382474c44f780b205e430f84971f3241d2209c0eb02e2104c75080cb09ed31ee1df8c7a9cc30efc1918c7a9b8b08940314ceb895a39840d640e3814e038a5e5ce8f1d952a1e2418dc48d572bf40d64681979629cc675433988d6120c19c8a86808b011428a42bb9e3e0a4c34086ab0575331e5e485111759311684d80151329141e2838784985730ac6638c44910f221c86e906b20d943760e382791289436e63683d6804f009c5658160a1b317fc03b4c9b8bc2177c2898c9a9f3f075c76548d19ed223422a7c54f08de3e7a2f5cd750bd52a7e2148a9f0291435e2f485e70a9e11bc6494a9f953e10a421f90d71e7600b40a350d7885208ac2f450d5805a03827a8c4cf1ea1126e24d907ea00f18748034b439c7e0eba11dc23b168508e622684490471434e85789c29d43043475040f9a06603e2868cddb02da10ba867c3f30e61425e1a586450db63aba6f4cde90f09420e1a58eae956b14240548ab4a0eb09d416e502381d625e258dc0eb1635403e30b84c71da53f9630b84c7212e17c2703c4cf1c0d3eee0bb80550c3a09e48118ef29f5f09ec0dc4f8f80fe21541bc86449ea301fc0bb82791fca2e1e5c386b90c9a1b8c7a8809c9dcf131c27987190c9a17c273ace7503493aee19a8a809cef092c28c84589ac335847da41bd896a06f2624cc491145369e83a8f4089c3168c2704d8d9b1a369a5fec36b06ba2ff26c6cd8d1f1e35c26c6c36906ce303a6c5c4251de935f627f8ed6841b08347734d7b902a108443d413582e601d409a4d499a560da46a14a15892e285269cc4d1201d31266248ebb210531266248be5025a34e25ebcbd708660b92689c969098e25b2346ced90d192da64ac84c712a91d463a88d33042a2e9a54dc751174e0efc54d45758bea15d258ac5b90c4a178a49ac935116f363415788b696032c545b44257960209a412b898299ff0c6c73b831891cf239c46a849511a527c66bf8b9b064e362a3a5cd1313e111b63a58de485ff11b417f4c4199fe0ed4620454f8892153a349c20d1a91116e349845b1afa11846bd445b88b611746bf4db1973608545974d5d9aba31726c6cfbb117d02d605a8d8c9abb08546bf43f987f2419263fcc7f06ca35726bac31f03a242cc7d74d3397c634ca31dc4650c75304e6ba8bf718320d9c6094d759aea35ec1b48db09aeb0db41b58d74a19b161c2564de9892637a26c6c1f508b128766c68a1c991734ec5af81af1915036e01380da888b11143a6813f1b81432e6968cc9041a311a54dc20d1535432627e8fd6a18f32d40338bf8a0a72e6c1b38b9496d32dcc5b48365162103c64a680f09eeb05e40bd879c9907414c7ba4c1f983e08346414c1d8416085460e4fff92d242bc4ad4fd38e8608f46f74eeb9dd6204a7c8c3b119f53d2e0b48f929e2f14f45aa4ed58c2a175a6f6c29b14c63d2a3d5ca9700a61eaa6dbc62b07c6169a062c1d1018a3c0a551c3e31e0d22be5488070866f0cdc551478189fe38a233bc62b115d120628c84808ad705cc76a430f85d20c3a2a6cf171f2114861068676801b188400641f183e215ac12784e30f01051e1b78146816f02dc2a6852103ed0a265ee824c83f33ffc14440bf83f607e405f8d80987718946c7404f9b6e36ec0278146840b081461d4dd5868e0e2419047e180fe29d2276c61b09d91ece0168dd48f573f4c3d587e1054a1eca53ac17300ea37b24eec9dd14ea232a038c11300e141ee20386b893bb105c21089dc94eb10544624a6b8016114e535845314e9414e16481f6a00f1e2446641438302050a4f8c9ef092a27c25a3c325168d3f065c783b317013a3e0038e049aaf355c5484d3f80a63a3a672cc331a7e31d41048ce4986730cc10a820d199530ce619820b18913c4e06c905291a30e94172441d8012064a207c40f13da105c467440f881e10744684e1f8e9a375480380e29c030a3c1f18c52926b24d44a082a5113d32664a2899b0552230a548c16502be050a14cc383068d08ee11d823d05322a440b74c239e26308c7e088d698470ad415489aa90c3387c64c907b05220ab470f4771937627fc15988d285db280415a88d484cf380415182b110c105ae3b8816b05da099a3b8c2ed0ee205aa4bdc29b02c625ea047cc230c21022e045808e916f0a8c45b50c583b20a3a860cfad072d42a671d90a883970b2c0e5823f0283050409f816ea16b2adc3a78de098cf00246334c239c8e139a593c2a708f921b6436888f05662082109cb27184606bc10945218a4237c214cc16f053241e23bec8e111861ec43be88d8a02f30241284f5f9146105c4b34b099612366480b832b18ee04ac6094f5b9d160a6c2fe815b08853cb685981de9c873c0c0ef4d9d8a36390a6cccb611a4e0cac6a043af875e366264ccc99137d086e10d8062875f36741dc83ae9b3b36746b94d639ac63f7276fc4951ac5312e43980530fe920de41b8847054e20e228fca991f8e3a2c14d851f1ebd17762ee8c4a9d5312542784e67892a37ea714c3410299365603a809a82a3133c0a84d639d5213c23a7cfc715321d3a6aaca99085525fe68a906e91ff23fc0cb897e96872d0c0fd4d1583b201821d7c3af1ac5))) (q (ReplayFast.packedGroup 6 0x1184284801d08ba31ec7f485cb0b921afc01a86c0852f2bf414b84b517be11840ac8509003e01a40c6820105ce0efc1b386f712e2194432a832306561bfc39084731e5e15c42828d3b0866350214bc1590a12007c034801d0402094c22383bf1d0e0b0c5478296888f2bf45ef429788c2142400e818d05ce0efc28886f712e23a1c2e585c90ca2194c32a832b09821a3c2238721041a156c79787050af611e4394869b0d4225d2034c29708ea00ec0348c3916b20dac5874475852e01a461c801f02b200ec11384b3058211d2259cc39040211842e884b3077e0f540108b0a896714240548b3905261c945884475a0a62dd2160c433171d0a5e01d8b41044e00ec5cd801f00d230e45b983bf02b22d94100867d163901a60ac803b003e089c191806917362d945a08293041a1a543628c7b15fa2dca034cafd044e00ec14b8b6708c205642848a230646063400f8219044a08041298b5916460b9c63d85710d7e1b1c36186c10cae1c7c034846b166e12d437f84730722129a14bc32302b200ec00f8201052e14242e8802515fa2c4409582bb1671009601283bf08b90a5e01d8227163e0dac57e8b74804300840958ab4838b11ac24183350955056610c81591f3208640ac84331159056610c815919a233340e283671991071610c8a7f1995056610c82270d0205642e985d119cd056610c801f044e1a041128159043222b4671415994fe05646738cdd025e0da4663415994fe05641b38a3082b329cc5e34081a116005481f4069877e14245db85c91e5e185434781e90ab23094074897102e20834085859b05ce00d45b18081020a0a5c32c82c115d500d64b88c2502e21a3c106810b03d21424054818d077e00941738081052e12d437f80350a3a11d45584035806a01a431940818ab20b0c07480a9031a009417386a50d4e1a8c34e872d02b21c2c5768f63010211d427584b3038a1352354c6a904192606347820c8b370efc2cd42c188ea0b0247dc3bd11f608042e78ab506da2f0a47dc02111f525ee5af8b8f0ba22e3247dc01d004a2c4239dcd231a6d1a0e47d82e48c7707440ef451d9b6a1ccc7b143ff88c2119469543119aa632a47478bee83d705d4512411198ae3f6c1dd8da880772bf401d405d82220ffc1888db880771cec5658029044e089401d80a505ca0584837805d1b7e393416f8dfd07fe0c441ab403b83d618ec01d8bdf05ce08645f5801f044e25fc0218e510646147435f8c7a807718ec5658d3d04322b2c0f5863b0d06329c284801f01521184052836b00ce12d400f802100751a0e5398cd08c7707ac565801f04320804341863b07aa22b65398bc48c7717444568bb90c762eca456c5d108c200840958ab514e51a0e5658cbb03d62b2c00f821904021a0c5fc8bc901520a4c57b86950d8a39844bf468399c619f60958021015214241498a8b01a907ae10c8acb003e089c10086810152203c3418cbf18360a4c010812b01aa194433e868f03d63052341c683196e0dac5de4683982202a4010812b1e3e1a0c06a480f97da34b41b58d4a8e772b2c009463b8a12009422e832312fd00ee0218e591a3e00ec644459b88ca02a42848a32808700a40218de6893f04644bd445d8c761d6a098d02f0f5d007e57e8227044a18dc24f8219186e1424098828320de2cbc5928c7d189a15c41008c5d1ff6079c00f880f18f20ecc2c4859b18d629dc5d382b787e2098462241e788ba1cea098cafd093e08945d6822513022c9424f8ffb18ba2cbc00d82270c6e086461b8c4d040204c411781e70d7e0ada098c63718ba006c09882b78eb60da466b843318f104c61468c4d186e30a414986370d7e1a3c56c8c6b0cfa38cc63186c70d5a0b3c15b82b9024a04c42e388ad18f1079e34781e718511cee2e983b90e7526065658980964b1e044c0c49f044a31ca407ccd7003d127e24f836b044a127c1b38bab08662ea224fc225093e2bf45d2449f901e29fc112898118b60864617880f173e3dc4113863718fe11845658b25093e31441748477184e063425a8e211e3d127e1bd8333093e06bc61049818f02203e8018afd173e3dc463f8227044a18dc100806b0ba2309c1b682bb05260f5462c81250e4a260405383f1101e098421586250a35400e112821915fa30ba5cfc227044a18dc10c850914e62e7a7b8c22515fa2e9a738c46b0eed000633e868f0a12000263fc22518fe311e57e8c469aeb40f437f4c7f844a2e8e1b58ba2964306bc590473b8a7239c439d4c05814a36fa344c2c50d1237e211fc23f17fd2aee38787459c1a1a6c3a245758bda15d22f5c0a90a122aea200c40106ca0d7457e8bf68803301457e8c7e82cf059c200423d812217aa0f9c60b0479046608c81f291ef23dc364448188ce12026a2c2c9209d188e31190028803056c2004c819ee23faa63ac2cf1a89199603f810d069604d433286db0de20ddc2fb871698bf186c30b8a00975f05c40b981750f2d20de71c8e23097918de31b8c5f19020dac5d7463798720cec63a44bba19212ea18fc0390c6e249a133c267106d011e18f90b3008e35d26c2cd7717260c9c6c24c6598ca092a836c0f3049141ae72f828708c53e662198ce29e2706148678fac9cdf39bc79740b7822a02dc14d4bc19ad235fc1db8c5c976f119429c451d97c22fb45f48bc121422eda06ecf1301b9) (q (ReplayFast.packedGroup 6 0x4ee1bd90be825b000411c81928253000411640d580023ac2069cc4717463132068c03720c102ae1dc8636815341ac39740a1839a3b2a04cc173027619a4335865d0c96026407f408382ee3a8c4bc408193a6131c4e7406b882e0d32034c4fb1b4501964a68f55206d01063838ef8806f01940208dcf006d01960188036808300dc19d816080772ebc7e48eea806f00dc03588e9007600dc02080651e4901064ab8069144100ee01d803700d62bbc79f895711d100ee01d85370c0618242f1804105920b2c1668a3f1476296c52f8a390ba20a4c47f403b806e01ac01d836b010218347998abc81030b1c837403b80d600dc01d4069835e010201dc041154e0dac0d78b02806f01ac01d803702c213fc79583411fda120c553836b05960b1c55e8ae7064e213201dc2cb058e00ec02ec001050900ee0208a3d0356286201bc78102c100d679b85a6804b0004718402180022bcc0058082803f203402987a8803b41bc16f876c803300047188021003a29f400f8149003235dc6958d7f0bd235742e988aa803300047188021196a29f400f81491a562fe40358ea516e601a400e8e050032001c23585931d3e43140128c9519ba00dc05482090eca1ea467080530ca2034200fc021000238c4035805d004200047188a7d1a5635746bf8bf900d2007470280190016001c7528cb5218e00d466e867d003e3e0c2ce8d70806b32d40c58d2b1aba2dcc2298c95006e1d3c6b48bc105d602ac31a402180d200740008e05001600247188a7d08d63a9401a8a2f163a2d045b28369172600ec5cd8db108ca0efc33e8b4d16fe07cc52784bb1c5a3ce40108e81170900ee01a80011d4a2c741b48b93145e00ea01ac78100023c9404085930d1a164c01a40818102303c0348a7d19ae34f46718ce51b5e19f465d40818102000479280a1004a36ba050c0011c0a002c0f98069077e303c04080011e4a0b9c00e8e05003200247188c9d197634f40c4803700ce085431a8d8d002602ac25d8f391b3500960008e05001607cc2358593004a020c05090c51fce34346c085a902ca18ea040c0011d4a11ac7188e05000e007403480d3150a338c4b880811d3d034e0a790b7004102062c98dae80bb13fc02e406994fa01a202ec46b0002164c02e401d94fa0074034c78118e500763c0801c807711ac2c9803b00bb39f43078287193500ee00085931e4a00d627c84fd20c100960f98519014217842ef861109ae29b200ecc0f025634f2000cafd003a000403287811ae1007e65a82930d5100760e28035003e01a400e8159040211941df8025007601642f5403b8402007c0ac8069003a00d40e28025077e02a401d86950caa0164069403b806a071401d806508d6000417a8201003e0564034801d004a0c8c1df84650152083415680d50caa1c8479785710956120c3c0814e804b0efc2328a4a80430c8c25484ad090616740a7400180ca11ac0ac81c50a1200d40c6801f040211842e8802109d2017438e8afd00020b9c0128323097e35d2000c065004213a47148201003e056401a8001038901761008159006a0714032802109d211842e885090a7214d42b88ed715fa071400f83bf0402056401a800180ca11ac01084e9000232ba001c34115a900062e884610a120a4c25a820d00021a4438e867f0a6a06f42b88003094e11cc2904021838a00d40ac8201004212d400082188043080400f8159038a118401a85d100ca142457e805d077e00945db802106461c7434781e9045e2eec2ce828d03b612b202ec06b0402007c0ac8069003a00d40e28081044e32c45dc84b706ca04b46568cab07e2017421584351e8a4364622405d844a31b4548805d086e05ba040c5d108c20ef40978ab480cb05640e28035003e01a4113820115fa116c03280810252079c33e8cb483cf0194100801f02b201a401a81c515fa089c22d81291ae210cc6c34129810204ac05483bf1ad619f41958cbc8103142400e80a918322fe41df832b03ce35ac17c808102521afc2e6866f1301019657e8159038a142401a803b003e08042e88065025a3e940128bf2825b174409582bb0a2232ba032c035038a174457e81590076007c112820100ca04b409582bb0a2232ca096c5d10a122fdc0128367025a1442032c035038a17441138afd08b605642848069003e0804032808117720f541de843317e90206195802480cb174400e80a9025612dc01082bb0a220ef46568cb100ca0d9465540658a1206341f88081062201941e1908b074a005422b835680cb11dc174831f124e019431c870106ad02061e4808084331c2426541c5844e071457e8c1b1afe0da453741c595fa089c0e2843304320d9c1b68bfa843335e41b58c16838b089c0e28afd1ae507161138daf044e0dac608403595fa00d4113880e825b10cc5844035825a007c01d803515fa07141b582191a4a0ffc21988fb1a4d04b60e28afd003e00d41b5812d1a4e10cc69241c595fa352401acbeb0402007c0ac844702da01a40e2829701960ce45208bdf17c20c9c01a433986722f920e2c44702da11840ac801f00d200741138225040211d40e2816d08b911d605485710b3a1dbc73780d288bb2f7c7688be0888f2bf400f8227044a111c1de876f08661772223c159003e01a401d820117be0d9c2238fb108663662223c367006a2b242198ac6806b) (ReplayFast.packedGroup 6 0xee42198afe87430ccc173c36b15f10af617384d51ca60f2c1f98226835710cc52a417d88662b5208bc43314a1044e192875b01f737ac186409587be18ac70b4079960e29841b58afd15c5016e0e98e78806702940be803303aa016c36483fd0346044c08b845100f22aa41ab859880f300cc0ea805b034611240d0800702fa0ff4364838b1c1e372c2cc405b8066076454f885700b6076426d84c708d605b40d5839303b2136c263872f109a0e84241814f0b2227c42e984331b09016e01981d909b62a7c42b84c7166900ce0ec817d0b0e07540198e311796166402d81930892112c6dc84f880b707540be8007005a06940a48c6d1e86114426040338b0e0e540198393190500ce0be818f0b0e07547aa8a9f012a049421e82bd2162166c10f80af006617245cb8cbd18fa03ec00d806700f2190c320805b15fa2cea2e4c39505a6125c1c98d208b370bbc42c859b03622d945a682931681166e6a38ce9197910f62b38253142e10f421985a11c3605222cccb01036236422c3c39502fa161c129846b0b323d04143906b031e087c64b90768b0f2a7c1298b35057a1d4c2cc81690b0d0af61ca82d3098e295c15e45998ea60bcc6368593843e38522c3c17d04a611340c8846f1b4e3d042918df10965141e43d8275137d13a66ff84b284c72a5c63a826289b70e544c2839504ea097442943e99bc60e921c2c2f9097e0e141cb84db1fc63dec1d34319825e0c6416581150b890dd63c28fa11ce50c6e71281de825f0f0c18d412b953e096a07ec82b01fa04ac82180fc825709d448140fd8256240c415812f0a6e1ef40c380fd06ea247c4448a9f11da225406483e9120e0f8c7b28f23081a199448c43e9825e04ac4818375123e2a7c44a8187111223b407e85370f7a01fc1f4882a86eb04ac48180fd09d214dc1ba81db072d13a629b87bd00fe20ac1c88fe5123503f6487882b0a6e1ef4097812b12060e24483805501fa0f7c48b90230cbe192c38a8d95112a2a7c48f81db214e246a07ec5370f7a04ac4818389120e20ac02a838d123613a448f84c701fa245c811865f0e2a3fca274ce55081a061c415812f0a6e1ef44448a9f1e4623b444a89190192365408686470cce04d207ec12b1206395420685370f7a20ac02a812f0c2e131c07e88951b2a193438c8eb509d103f6263812b12063954206812f180224642d684e90d5e03f2274c6170e321d0427885d709220fb6292842e81fb04bc2b285370f7a20ac02a81770cc219340f3815502ae0fb407e8399018e436a095c5370f7a20ac0bb812f02560b5435a86b90d661974326870d0c56141c48380552046245c1ef88550136243c03a8895153e362c1c684e9123d141e1c48391121e166448d44e9923216f448d412b8b0e1ae432686b50cba0b3c29b87bd105605dc2c9891b09d2166c4838055013e141c0ab80fd018e04ac44a81811cf5166e2c9891b0712243c2ccc537037a1ef22c9c5870d72193429b87bd105605dc1c8890700aa21541c6890e8b0f0b3c29b87bd105605dc09782dd0c32247c54f84e9112a16e41578fbd11d904be2c38391025d161e48d882b025e161c1c4890e8b0f14dc3de90af123904be48e8907105614dc3de8055025e243c03f81e70c9219ec24c8fae8a970f0c540412f825e0e3448d44e9920623f46d282a7153e247a097c907123a152c481812f1c4a14dc3de827d0b0d04be48385370f7a015c27484ad123a124c0978a9f123e096c7c08dad15962e62097c9070a6e1ef402b889500c22e2c5b1806308662cb40978b908b0f23e42fd882a8a9714dc3de8907123a09dc6f44537872a14dc0ea882b123609d42ec86b70e2a0e4c483854b071e243a2c0c3490df109562c0884f04aa20fa2c0c26b04be24aa2adc2270b6e116a2a7c6171ddd151e4b48ae5141d14fe15489728a730d2c630453783b2075448143cd887e0f32290c48520362adc231815d088616741f242959be60a5408588de8a3b039c0b742b78f9e25a44a2868b12b500de01b82b6847f00dc11f4035806e00d200ec0370039146e01b8f128a2700dc62a40dd806e0372288c0370a9d141601b90ce808b00dc022423b806e08ea27ec0370f65036e01b80da888b00dc22244f9806e418a275c0372199135601b8d9c811f00dc0474141806e0502265c0371c3d130601b90a8897f00dc81544bb806e365a25bc037202912ce01b9078890f00dc84d4479806e2cfa23ac0371511119601b8e7e88bb00dc7eb445b806e427a229c037211d111e01b9084886f00dc39843cd806e0f3221ac0371c5d0c7601b831c87ff00dc7a743fd806e2ffa1e7c037079d0f5601b8cb8878700dc6e043bd806e1db21bcc037090d0d3601b8580867300dc1fe431f806e2652188c0370d9907fe01b81fe85f300dc7f042eb806e3bea173c0370a350b3601b8512859700dc80942c9806e3cda05ec03701790b1e01b8e64852f00dc39b4239806e161a117c0370b3108b601b8dde816700dc0594227806e18420b7c03702dd089601b8ff6826704cc04e40ab877602aa10cce3f041b00dc393851a812700dc73f8015012507ce0e38fff0f9d07a62678eab06f21b7c38786ef1ede13ca0f3c1771de1071605f8e62837b05ec267807f170e1e120d5cc8d03562d920c6c857055a21220c4c209041618da0b0c0c901a5056629f854708b1))))) (q (q (q (ReplayFast.packedGroup 6 0x28c1c984ad0922273c433853709a20e4c4db838f138202141e6862b06ee272c08f80eb065a03b418381e913062ff404085670ab50dde315856507be0f4c28d822686bb219c27f837706ba26da1bbc9cf09220d041c489c1099e01fc1f78a9f118601d40b9809d0c8a1b6c1bb9083069227342048f2287df01fc4e784cf13a6020430b83ef1b9229d44e687191186362c37185fd1bb10d7602a8e5102da0d74219867486bb0c8c27f816d00aa39441ae809b1b2a230c54f808116e62dfc33a831d029d0d760b684ff139e394424886450c9a1bc438c84f101022a7c4618675081a108c4e684f50e2e0d745b644f58bda17dc27a46c587aa3e3431b42118b8e08420b0c2b502c11b0e7da85e90866080a214c4290bd11b060318f8909a91666625805900ae1e72195c59919f10c9e1938b4716950c9e193832b19bd1afe6278812877b05940af83bc8d770a0471246a997021a9e2198b828d4b0a9c77b46a3800e003c0cc8d4c8c23184483e450d81c2143234bc1d90d2e018434a833f18220dac6b9469783b2287a34acacb1b5d19ce7df8cf2825b0004096800714d516be2d78b2684871094121460f8842101a102c673040902f605e860e8a9f05cc03a854e8c03180407e45f984ee12543c182dd0bf21a5a349c2e120dd13667638d831d810a5e14b85b90b5213640064691942a2802347c001051d1a26397828d04c517ee2fd8f408ceb2dec33a468580a6026a33fc33307060e5a33ecfc116d919d658c906917250826104863701a6082c61a42098412333c10a868084130824349460d9f8e04a22ffc2a90c1917062e084bc802317fc008423f82c608fa01ac563006914162fe850489ef09d427b4673841e30aa0b3c16502cd19c61c983cc8793001c1e440dd81ba144a07cc0f9044d199620b86648a0b181c282466f84a6369a1d6c66f18ee316c1d68c688cdf359c1dd8d9e8cd7131c20d86699dfa362232bcd0510f1195681890348ca704540f6829a8ca3000471246438c36399a1e1c0530ee90c761bd83f9116a10ec21c83c30639153e263854e8c8305ec0bb886a8c7f10cc6a846398c563f2a31ac44908a2066c23144cb9f4e132a319c0a51c99129e03182c9953e08c2057c009001e319c057407788d60b24253407380e618842a180768c23159c6a6460f841a0eaa05ecf7b01790e7630c86bb0739183608589628c13388c39742899ec20a22176c2ed038d180e2788dd11b2917ee3a9884a8bd7018c26a85dd87aa424a28ac0631d5a1352242c43304c5084612d8f830c6d083e108820f0c6d098e57e8d16831b063413143b598820ed47c841178f3a22144338ab310f902860508117034f121423584a6822f01247cf40a180923e7c64180a10092375c24281a7048e2a8a050c0490a2a012405084670092045c2c58e9e822f091c242811708ba2f741668467090a091c1138c930b9b063c81640238712008a2e5c2011c39172637d906506a63e54759816e8b8b3dcc2cdc06301a516462e282c88b0f12643ac456983ae1ee228bd011051d0de61648379068d140e0008e0487af210c263884687a70f5c1e980f51d750f3e4a68de1079e3f1c2b48aad207113e603e809f1d2e3a9a26ac4d515fa30f226acc4306d62e82245c5330c6d08de0cb87350bf208da23fc48317e110c62bf845d022d0f56218847f10290136247804d07a90c866f2832109163192260c273138d12d62b3884a895f177c2f08226895703ac0bb80551f1d12364bc81570be111fe06580cf107510f65948e45170110c606580cd113d0ff676f8fdc865b0c1c368832c87e711d417243cd88fe0e547f643c9801e3c821d8c5ef0a2e3da21d0c56720b50d9e27d822686b73f1c33a4357855e034a19bc467059212a2192ce47034909161ab80128023091424681a7002207fa187c5431e35000e0018688861b000c4544301800612ba173c0030c7d06ae001867282fb000c33840d1845a0342088cd0f07fd02ae62b8111015631ba08bc467059a116203cc5911af900162c88cea80070014219807905ce000a089c45d06a9001603c800306d6001207dc2c9095501e657e817d15fa2b5c001836d15bd01be115802d0876144a036c467150d000e001806d146a01bc7448a4480df294452e8367035501b6001811714aa29440368a59068229741b380fa80db294408b8a5500da291c0378a45077601e2037c0030676376a036ca51022e2954001833300da0ec41dd8a4d148a145c1e48e571dfd01b60368a1b14a20ccc08b8a55000601bc07dcddb148901be19580fa80db294408b8a5500060c04522833306b6292419b837b00da01bc1e640fb886227941ad837b149101e619280fb1bb9008e45a8439044d000e57e8023000629140018a5d06ce2952011c117000701e4011800318720dac56a40798866044c03c802306d62b5a089c003187101e61b680238006008c61c8ade80472be4219800586d22bfa001c003000a2b7c57c834100462c12002c33b15f1000e001833d06760cfc57a8a2b0362009455c4003800a0dac0014005800a0dac56d400586d60014513834315a9001600d807908c20c8c2188113159e0ba41868477036200e43678aaf0d0a00045618a931e3e062c25a80671e3a2a7418780050522140c05381fc82270ccc56a4027804e393a011c3a100f2008c1b58ae90226) (q (ReplayFast.packedGroup 6 0x14645aa84e30b821caa0b0c127093a0594233857f02c2162c12581c1039a2f7416685cc82cb15fc2c5812708ce10c422e81cd1ced03164258262800b162c093807908ce386c0ea81d302fa03147f78e41095218ec241816502d22a440c1829b000a21342fd818f0a8637340c68d2e800b049c002418384421532062c07903a6386c09381b7030605a40e78263093a119c11685bb0b160b342bf8079024e17ec110818f018a0e9419a83b0836f12742c581cd086201e419e80128353049c03c82628307049c03c846703a2137c2718f170a3219bc131417d80c22bc478d80291c9a429478b41618a76138c1174153880e1e2a09ec4ff050d049e0008e6c82470ed426a411180fe133c7058ec2812f05dc04b400584c605b4233800481732d0c1d780b90155039e6af822c814302841264085a03238e2001c0df00060214073880703d60b3c4338177022227cc1f1838918022814506834b00a613e2088d02112da134403e82cf10ce079c3228e0d0e6a0654324865d02ee421c2018b1b13260f1c50440e7810a0b3c43380df0c2e074c2f280fd09a2039c1c484c709e61c64387864d1c1a044403e85f082231f64826880081cf074c07e8e2504a6037c30b859901ce1f643fa8197092e06dc33d87131d25039e0e980fd059e219c0bb807d013e03f406f864d0e321c0a05fc5290e323b4a042cf5700060b3c43380df010a3e2405f861701ce0444467838911b2133c03f8ee682230b3c43380851f12037c00180bf0c2e05dc08840e781be0b3c4338003010a02fc30b8f8902ee032407389530223142c0f540e781be0e244ad8d13099e1f82072c38912a502fe47280c912d90216712806300060b3c43380df04a6021407480bf100e1de40e9865901fa38342689028817f034c07480bf0ef21964706869b046e07aa05fc7b1056a1f3a042c2811162264c0b0892a8007061c16788670c5a037c54f888900c603941408df703a603f409180e701a602fc00188b100ea1f62001c0e908061ec43e78171024e0aa400187df010a16e453881111001039e7c48403113102fe06980bf0fb2065c5ce40bf817e398c20188b112fa0aa449540e5830e0b8a06fc15301ce18b40d4817d12d2037c40180e511c205cc4429087079a014c1408183131e28446c780e90b6e0ffc09e8d0f0cbe192c1ae40e7835205f449f80e6835305f44b482c3141e09c40a981a90c4e03944708a0b021a037c4018173110a207c03183cd00a60a2c2e282a9135a16e453881d30d7a1a341ad80fd058a01f417380eb140e33645338de1044e2b2c189858713dd0b0e07288e1141604340a9817d12d2037c4018173110a207c84383cd00a60a044c780e905860b9c03e81eb83a603f20c1c17d12d203940c188e083530394470817d12d228440c1c2b50b8a22120bec88501ca238406f880300ea037c0f589cf030605f4507880303a603f403e81970351060e06f898f110a07ac197417d81be22140f58f57139d039e072854704b6018c40f863681cb22140728a9f142205f430a8a0f2042039c4b4417d910a05f44f780df1006039c4b490212082283c4c7874b0abd039e0be89ef110a080406f88031c4a074c12980fd00fa079c32486450d3a1cb470681830bca039c4c74183953e05f450785470e9615e20bec88501be05f406f880302ee38940e9805304a603f403e809f0c921974082818301d241044c7418381be200c0bb863100a6074c07e807d013e192432e8e2504a606040818ec9018e281c0a283dd0712336405e90da82fb07ac4e74153939e037c1bb40e781d208da072c9cf03d6037e1c9806580ca28440ec89cf0c3222140bc80df13de14dc16e80590d6a1ac432e872d0d422c6c503817d141e1d2c07281051ea615ec4c780e702a606542aa89b3156e26b40f086a482fb27bc0328a1101be07644e78185110a05e430c82dd0d6a197458d8a070d62383429b862b071e0f7c5018fad209a0f3c4c740df84a6221418389cf04f6060c507406586ae27bc0ec89cf153e238444281790a6e0b14312838f1406021403290c101be281c075844f125e1b944c7832d02f9037e29b808509a61894793888502f20b141e98a0b0b6e089c1e5856f01be29e44c781091be90f4e29b808509a622140bc82c5082e04341a58f8b11e626b40748ff1131d019629b838f1406021426982c5037e221420684230866282c086834b1f1623cc4d680e901d6263c0328a0686af07644e78a9f11c225a4031881f06ad0f36031881f09a90dde44281eb83d62384401805304ea05ec54f8a110c320b7435c864d06ee026a0f5c80300ea07aa1bbc803079a0ddc501827502f6238454f8a110c320b7435a865d0302014c3708a0b07a60a9c15889ad12d239ec08a8aab018e0364045851d0ef10f4e0bd861905ba1ae435784150b5a3a741b28f0908a90f3603a880286ef014c0bd885483d709d4401817b06ee192c35b8ec705aa07ac50882a5055e283c4d689690a862c521bbc68510050d7640188551405025e03e8096865f41044e7432d8212042c7b389ac860f09d444241e9879a028c29b80ed09fe12440f48873110a21f420280850e321b8c7558377110107a629b80ed09fe124418381e913dd0c1e1e680a30a6e13fc248832d14060ddc503830700b20cba196c0ed0a6e12440f4c4d10f0d03b627f835d0fce) (ReplayFast.packedGroup 6 0x33c0928237043621dc68a823f80a62ca211bc955045e0ad44ff82a91cc6269a117c0df12aa033c092859a82eb05d420c84d905660d9454a421d91a605e430c85c7059e1dc416d86b9006a183c3fd4219883e3df2106c035072d07de150829b0442148a0f5cd210c7221320f4cd3b0866350457e8d2906d22fa2013c035004d079e7a0884b1c7240ca0eac34304c5073e1ca90aa8383412435f41978d7a1442099c0750a61041604b81cf0265025e0ec87fb13f204144ff8a9f11a6074c0e0841700ea242443b8a9f11a6025c32386670c26037a082c9fd13f207643fd85c70c2a074c71288771a2a2424129817700a604144c5827d12aa14b46c989f501be096c74d841108662e52082c05302ee03a40cb8ecf0d3e198408241cf83b201d43fd41c1821604344d38a9913f104ce099810b1532269a099c1330381070e12d86c4826707643fd807d01be070c0b981cf12aa033c09941cf83b21fec0b9904110ee262c06580530619070e712893f13fe0ad400089548383074c48441b782ea1bf20c2c0752001053e03e807f1209053600a80091e0504ee3f182750f3104be01a81de81df04bc0c48c3101dd04be39d80d281f341545b640dd89fe053205dc5dd01a502ce1a8835308961072052c323063a2dda039c4c713c501b642b82a71091019605990d4806b06141c9838f072a0374256816d0c5604bc01a858507be03e4056403581760764097884b072a0e4c06e80a5071e0194256816d00da00d40398857029e131c26d412f872a0e4c06e84ad00ca04bc03c8433036e0e541c980dd00ca05b4056812f80de12b206ec393187202ec01a8065072607641c780a501ba1cbc599863f16ed037601a806507260e3c052862b0cee037431f80a5071e0e4c03280350c5619dc06e813b015903765bb8e39059502ee0328afd0175028e690826280df285c2b380051e0d00d60e0812f086610e4032803500de112422885631dc200142d3406f88660e4c03281d9072a3fb450b884c806b028c0e0812f086610e41c98c3903b201940c2838f072a33e445a8087006a0fc47f680dd0b4a01bc28741c18726019461c80bb0726076469041b7830a13141ef862b01460e3c1c98c3900ca07540ec83950ace070c22d845d0b42086414f8fed08d607a4290821d17ad04be0ec839318720e3c06080a500ca2f640c2812f0c5613141ef884d20e6159c7fe845b08ba1b8414f83550d9621845f390591af6349a097cc391a422f6207cc45b08ba0d5469882c680cb073c032818503ce1314315839303b20f3c02e4065872a0e3c0ea81cf0c560194106818503d503760c2839513de037429b4087916a0fe41a98261131205bc007801501f101960c281cf03ce13143158253072607641c780a5072a021c29b806501ba04bc338816d038208e2097c12f18722dda097c2cb025e42241fd83190855037643989e5136e05e42ec8e070d7227cc3718f231d9a27b2043c185039e079c1c981d903ee00240078015010e373c06e8af3036d03761ca81271dba0b94286827f01b907de0f38393071e0e540fb908102da0d5400941f7839e079c31581d5072607641c780a5072a30e40008cff18a62ddc22984471c3640b454f83d5174d079e1c98c3903cd07ae051847483cf10cc0e785950bd216742c483df0c5607540c2839303b20e3c05280ad08f204ec22d83551aa21b8414f82c710c208fc5f39056839f076434741c1916a004a0ddcbd9182606e60d88674836f0004629411f898e19a2036c11f00da0252071c5d104160a4c28482bb0e4a0494071406780ce18f40dd40a18142092a0dac26d10fd06a62608c2c817702ec131418d946e2bec0fb418399462ed41b58ca482fb0334245415ba10e4252054ce2503b2056c1c480a882cb16740028ce48153140c005815b015205b4140859d0506074c00284a31ac2094c248816503f633940be40efa1960624077417d831a06a433c867b1c1a1c4c0c1817d126223d42018846830723c44b081831d2106a60da81b900a620d40cb8824831b1f5c3e987c70f6a1f340be81970d0e3a420c1c8f1032e24b20bec6171b9237ec26788ea82cb18b4106816185ca000a0adc1d905060a042ce80a9000a05b40ad814b05ca076c001415b83b23a54141859d015200140b68571059e076c0018fcd0ede339432a8b49171e11842e885090a6a1c8c35682b905262cf2077c681042a30ba054ca7d1c49001603c812704c603bc0028f4101de088405440ef824e3892054c4ff000a049c23380a8800b13fc00240c580c619ca019c87b10ea0e744314005824e389400281df0726056c00281df014a03bc2c5807908ce12a419b8483018a16dc0d4884d1bb634bc019818c818b162c09380790b22150c062415b8b16119c0ad84a9066e16e4441846702b612a400281df014a05840c7849e82c3119c0ad858b1eb203bc0c1415b81de40646b68e8b044236f2077c0050afe162c0938161093a3e6c28c8b5502ca056c0ef838b01de1f540b18bcb0ea503be23288f701de093a0adc57f024e162c185857f0b16049c47b8e0302b61f520b2c57f024e0584002849d04423e6a0b0c12708ce39041798221024e119c72084a905e6162c19b84810b72220a002c57f024e119c002816502c239040ea824f03a605a431d416589c607348614161800a12740b2816108ce))) (q (ReplayFast.packedGroup 6 0x43c5af8b0f08660da45b0407989fe048409d80a916be01e41a0859d0b2e2d9c7f78b4f024a056a09dced716bd049661c8b59077e0ee41d980d316c20af45ae412180022d3c2358035000a13fc5b38b0f16ca11840908b5f068235f423f8fed1eb242040548b5b08e6077c31d82e9037e05343618b37031e05a43a390771902149c42b412189fe11ac720834116bd043e57e8b58820b18a45468e3903ae0e82080c4af0ab60302074c4330bd102de1938cdb19aa0ca45a2403383b600ca030cb7901f900ce01a8033071a26d43f1886300a601fc02f809f0c92191403082530c8e199c36d865d0c5e13ec05b89bf03ae240476689b91fa6265c3ae88bf0206031c0a240b790c62a7c0744061806a00cc3f1838d136a01fc02f886300a6027c324867b00c2040483980b7187206b2080c03500661f8c1c689b500fe017c4318053013e191c33386450de2040454f89bf0dc226e420a810f0ca6265a080c7e3117e03a44df839f0eba26e4090899681d322fc4db80cb0cca24fc4dc40b7832a06ca019c2cf006a00cc01d810104a60e3405b80e9020a192c35b82d5144a409413f817c820b00d4092813110aa2332074c0b7071a0b3c01a80330076040412980e90ace09fc082813b05aa1ae43268125824a365209dc297126904161678035007604c4466889f10aa192c35b82d5052e22da074c0b7071a00cc0808253006a03a446a8131200d03a60808253071a02dc49f80e9082e21d44f383c313f503a608082cf051e24fc05b8035006600ec12980751fe2054c152885b1346014c4d2865a816f0e341678035006600ec08082530f5e1fcc05b80e90ffa289435c86e3127e1fe4766856881d31e6412982cf0ace09fc3e582af05aa1ae433684fb0a2e16a42db87dd0ff2105c29f40b78f321ebc31787ff1d8e108435c81750cda1fe405b856704fe1f2c29f87dd09f637ba05bc7af0ffe1e6405b87fc80670404167868f0202094c09d856704fe05ec54f82cf01d221ec41d8873056214cc20d86e1006503a60bd8a9f071a03a430c89eb12b227cc02980cd1dda2152074c38d020a03a401a86550f122542082c035020903a601a8a9f01d20ac41c6841b0a6611f42d581e5029e1dea09dca9f071a040412980350f321ffc0bc861905ba1ad434c813b02fa09fc3e587f5056214cc20d80cd0b5e11f410b87dd0b5607847a4413b8ae20404167868e82030b3c01a81010ae234841c6819f0f321fcc0bc8a2509fe15a43588e0d0d6a197401a8e91027606547648f5d0fed067e1c6819f0c3a0b3c2b88d2102f6289427f81d71de61dec438813b104d067e16785711a4205ec51286b50cba0e340ab807f0ebe21c209dc6b11c1a1ae43718e911d4e06bc1a484011a390496099805310e1040609282cf006a04043fe813b033d04060808125059e18bc1c68a9f02fa067c27f81eb00de376c05686e108b5067e31784ff00de16842198ddb17b105f61678d2102f904060bd8125059e067c69088d5071a04040be84fb0c9616a435b89a9054a0b520cfc125033e13fc31485a1006a01842198ddb0375067e314904682fb00d43fe8a011cba38f44f44125859e159c690856f07ca098a082c9e50b321e22074c0e90ffd040646a813313d103a60bd82cf10f6141c02980bb8ef60b740ab8ee2816f04043fa405f82ee218a020c063017500be43b802f00be01044aa80b7137610b408240b7824a27fc06f804112aa14cc43b802f00be09ac1588c0713ea33dc04bc0050ced010609289ff00be38944dd8877005e037c20d821d03020104292853d0a8a02dc2d789a7022a1f5422c8097131607747dc819f20ba39ea04bc87701d2025a05bc87700be389405b404190ee017c71289bb024a27fc30c802f01be02544fa80eb04ea0104063812918720ea4598412590ee00bc02f80df153e234c0658125137605f42a1809513ea03ac61d89f9081e04341e28275008105f609289bb153e21dc02f895504d60f32092c877153e00bc02f8f5712aa041613783cc816f09d44dd402f93fa04144dd861d016e234c02f80df10ee34840658577079a010426a89f501d2262c7bc8de5134e3f6411182a505b200bc67683b919ed041602f8e24816f27f443b827b13fa037c02f8877153e27fc295826307ca38944dd8179145202dc2ac82a70562262c4d38f7912a902de06f852b10ee0b5c0bc8a290d6617d4386841b1cd1025e54f89ff012e21da02fc00100bd025e0bc861905ba1ad432e80350ebe1fea02fc87700be26ec08288d3016e255202fc05f020a234c4aa825301be07643fd8877019a2a7c51680970bca02a44c580e90ef21964370842f0dd627e42ab89f4812f041446986e1012d017e08288d312aa21dc02f89bb016f2a7c4ff817901be14cc158812480bf02dc06f895510ee041446981d902fa3cec02f842913fe14cc0ec87fb00a62e3a0bec0df02fa08ba05bc877043626ec0ec80610ff6037c4aa80cd047e04144698877043626ec0bf80af046e0b8417f84a7016e109c12240b792aa041446989ff04b60aac2f280b7134d08de43b821b1376076403087fb00a62d7a10dc955020a234c10d82b1045f2a7c4ff421b82f2149408288d3024b037c3708a9f13f227fc208839c820b255411782af13760aa44d382b513fe29c40928595020904964aa822f055e26ec0ec87fb01be) (q (ReplayFast.packedGroup 6 0x16ac44e80cf129216dc2e1894f02d63c544a240cf882e3b92035c07f00d5031603f81508143253c020c00d0d860004020800d1ac243641f18e18808300342f48fb50b6a3a542d985b91e8a2a7c0318041040641fc24d80a914f604bc1428c83203a05341e98a4f06ee2c02020c0e9001b00142a0854303261884006853b001600c401680410b2a0c3c05085e70b6e0eac09181b9075901066c6800d8a7615042a185df001a135c07383ff069a3c6c08286aa801b01041f18041019e00341a28aef1c45003602085df0c4203140068afd06f1031629d8541019e138c30580c50c4211740808127025e290c7fa9045004a2f8a080c0051c45033e06786210a82177c1ff82271ab208b4211843b010e20da067c3890083177c1068d0f045a376c062834d0a862a7c0208e951f61031629d8541018a135c26e820d018a150c54f80630202028406780cd0a8214ec26e84231f2a182c0028db7004a2e9a072c1dd033d033e080853b0a82031426e8a9f019e07ac15782a903be0b5c1628543153e0ca403184231c4a42ec0d485950a71033e0808543153e018c29d8541018a1374050842302120abc067807501ca38942ca8ba8821314ec2a084e309ba182c20680a10a862a7c4058817103a3e2c766834b10221b747fc835b0de606540e28d810212058c1f5824f073616546f0881a820314ec2a080c509c613742a18a9f02022034412883d05c6108c42081331d2e3b32080c53b0a82031427184dd0a862a7c080822f112222840bb8423114a0d2c00f84f88203150c54f80630a76150406284dd0142032c080826108463e540d9834b08663182080c1710142032c29d8541018a138c26e840d0a86108c080807d02ba257c08680751d1a04d20aec5430142032c21185df081a199409986470cce04d4084810b054224ea080c8ef0cca23aa072c86503be199443440c58bbe0ffc71285430bbe1884116834d07fe079c13140a18336150c050815d069a18841ff903301ca2a7c0808255072a40ec5e6802b00ea031440c410182020a8a0cdc0a10c4205741ff90330006150c54f82570a2905760508621193e066c0ae80030a76150427184d701be03f426e81b704fe27040b9807d03c202742b586450216043436d899b139a3abc211858083c3000c0db827f00ea066a0dbc15d0a862a7c0db80630652034a0dbc19b02ba14ec2a084d701be41ec75c419b82ba000c29d854109ae037c26e8a9f0526230c46c833d02f6187c16d868b0d721b8c1b28eae82bb14ec2a084d701be13740728003153e057414988c311b206f4135881882bb000c29d854109ae037c26e80e5055e270413f893f02ba2732072c0a1000614ec2a08543153e18844518307128a039415289390202137426b895b01be24fc4b3815da12e04ca080d0331a8903962a18a9f1146000c080894501be3ae435c864d107e0c1c03a8d95056e015407241018a8620fc54f8063060e228c050853b0a82135c1ff834d039e2f4a050c0030a862a7c2dc85b70142228c1838939128a040406f861f036e1ae43368f5f054a042c78840a181421a8435885b90006150c54f810100760ee406f82a31d6d02862a08c930b6a16dc2dc85df0b5618140018543153e188403183b90546034c17d838f052a078408083db02ba049c050415d81be0f342ca844302ba066c80d43db9f46213a1e6c1e90c0a36dc24b83cc8203150431081008007076c00143b980c60ee217dc85d019222e2080c6070c0a0e441c682fb02010a8e15182af11710e3e2ff896b11bd06de45181b71271057e0af838e824300b40904175882e05d2099c1730265017e0bd805e8023182c00843d58d2a2e6a0f8c1f108c50f4e34180aa879f08941c584b686cf14041b341dd873607721e6c87304d617aa1e5c31907290f1e44382628337066c09743c58aca370a1e1cc6d07b50efe02982b88287050c21543bda04a01021dccead1932034a1daca13050e2afc50443b1880236aa01ac0351e59058601a8160874300d432a4397806a0ef2001c03500050e5601a86c0817b00d405e4393806a19fa1c7c03509950e2e01a8f7a863700d418d4117806a045a1c2c03507090ade01a82b686ef00d42cc41f3806a07ca049c035012500ee01a803a86d300d431d401d806a007200fc035003d04c601a813086bb00d472140db806a036a1abc0351ee90d4601a87aa867b00d43be4337806a3b12197c0351cb90cb601a8f34865300d47c44327806a3f0a18cc0351f890c4e01a8804861b00d43ce430b806a1e8a183c0350f9d0bfe01a87d685e700d43e442e7806a1f2a171c0350f210b7601a87da85b300d43ee42d7806a1e5216ac0350f6d0b2e01a87c4858f00d43dd42c5806a1e6a161c0350fc90af601a87a6857700d43f142b9806a1ffa14fc0350f310a5e01a87b8852700d43d84287806a201a13fc0350fcd09c601a87ec84c300d43e6424d806a1f4a125c0350f7d08fe01a878e846f00d43e1422f806a1ea2115c0350f3d088e01a8792843b00d43d2421b806a202210bc0350f5907ae01a878c83cb00d43e041df806a1e5a0eec0350fd1076601a87ee837700d43f841b3806a1f420d4c0350f41067e01a87ea82fb06bc6464153985a09ac0d4414f83d206c4087413b850e069c5a940978c223faa04ac097012904961b0836d1a11048611580e0821f) (ReplayFast.packedGroup 6 0x28c2f486250bce16d401f8159007a38940208afd04422f6431a872e807f010431290d6807b0104312800121ad00ae76d81c680532a644cf81c503b21b84464854f127e278a00ec029003a2bbc09c4029803a2bbc712801d068600a457783971e3211bc57880a3000a0b3426f81f10c1100761a18029003a0e5c0288af10056000c2d182cc805700a46028343003a2bc40158191072e00f47128688807b41dc26f82ea805718cc6028af102a200a400e839700a23ac4226802b03f635343058e25059900ae06f820502d620fc183892b03e6100c85980fc803b01440a8802b00520d0c06a800108961134578906f008630146f38693003a072434b82df000600fc01e828b0276405c305818d03c605220c6c00303920d0c0c681e39c760e1c67281f2831b30cc624413b896613a411d8a9914e210ac055c359018101460a8802b00520d0c05582e500a20354226863307ea0072028c151068600ac172851f005201445788c051c5605aa028c02b0ede01440a6820f05ca334c0948ea5212231c40e3813b04b105466e9802906862bc43198ad11bce00040c8906d1c4a0aa415b8e230d1104ee2b98696820702bc24c830a819b06fc05140af90f602bc2839043015f0efc0a880cd13560efc18c810312fe04ec0c38ee91a9e40140578b01149e37c209dc3bf0632040c4ac82b9005e235c84686591c1a074c486807d1bf226341408dc5038627ca066c3bf02760c64081897f0199040e017828318be09f2066c9f312b204ec18c83bf005e033408186590d360634140852f140106364ac8291077e26340f1893d046a27dc50083df031a2d2213ec2b902ee00bc141827d1402263424a8f4c86330efc15c802f137e187c05d413b877e054205dc179017503ee23380fa8023004409d402f802200ba01ac01100690c3e00883d682c300440b040df8022037a185c0110d2102f600880bc85f700441c942f38022190203bc01100ed0bae008831a85b7004440f42d380222da208bc011022d02060088080834f00440d341f3802207ca049c01101250b360088368856f004427042a980220d72151c01111cd0a56008874a8513004450e408f8022023a138c0110cad09ae008909c84ab004476e425180223eaa127c0111db109360088fee849300447e74247802222ea11cc011165508ce00884e6845f0044185422d8022229a106c011136107fe008882e83fb00444b041e7802227120f2c01112210786008888a83bb004413841db802209320ebc011118d07560088842839f00444b741c58022277a0dcc011133906de00889d8836b004449041b3802207920d8c01112ed06b6008886a834700444ea41a1802208320c9c0111119061600889e0825f0044491404b809610cc000818480973894008873d0096108c4c4836881470044097404b802200340c9873d095e29a472f843300960e246ed80011d2a389405280a280970044219843b084600340c9873d095e29a472f85e10bbe391c0ac820d06a6172400482470096371c724834683271784006873d032d06162f0843b1fa202b20c1c01101be281404081bd050d05f60088fef09d505ae6048248824b0044169410986f60a22082cf61095d02b61668197008240b2008c109020a004401280ac821304140088025002504160088105090a06140928d1a820b04140d88109002205ac0b6833b076104260088c39021205ae27f8d90821306c4082c1cf00222c0461c8011039e2c0419d810880230e34008403380ae01640ef40118022000401981d701660d54004800f1ce902ce228844b1cb500ce0ed8011000202cc019800906aa16fc7d4828f050a18a411c844708f2167a019c011000200cc059802515e638140c9844b089a0d5400a81db1532188c147828503fa159c1288c6718da05ac058c10f03d205f40d78bb106d63222019c1b301a900460088353180a00440eb90710d55004657e81cf035a42dc27f81db03ae02c40088105072218fc0194105835a2ddc1a381051a4102c60d18a650341004657e81cf09fe075c54c81ad20763edc5ec8183216e140445a83f106ce0c940088007001e0d54258844b032608040588d03179e330c5668cfa8163117c0da836b17a22f540588bbe836b341c6888cc5016311dc05841b3889630141aa419b83fe09f41754185881a04941b083631a15054e0a98c2d036a21920b8c18506310576190855282a33a54091414d824604e60ea8e948247048c57e8b5082472d5c1b58b0c806311c40188bcd06ca0c0c678410d8cea06c45ec410996fa2c5c1b28b8c8203225c5bb40e9801a1692067cac10c91028625a8f0680ab20e402a80cf12960bcc85781c701420bcc067894b00aa20e403f8fe480ab250c07483891282033c4a5849710720bcc4a08055019e252c020894f098e13c438986d31ed62512074cf4112860e240e380cf12960bcc4a0883901cf124c30d80e70e361ccc8138fde81cf193c331848c819f0bcc41c81770c5e0e444a08055071a13ec27f8943095621544a386450c8e1bc433380cf008210bc04a856507be253c16683ff01ce227403a8d65084204e42e1893281cf18bc6c58f970aa1033e17988390722250402a8177071a250c42a86470e1a191437886490cba12ac4a384fb0c5e071c11989290ade089c0678a9f129e251412d82f71f06106c61c8738819f)))) (q (q (ReplayFast.packedGroup 6 0x3e0c30a80a1086610940e98e2501920a2c74d80531b26073a050c0a5010a07540bb807b00aa004c00681b11f06071c30a825b0c623bd45658d7d1126014c6c98b99039e0f74135408580f60154009800d0141020e03d80550026071c052895301be09ec073407b80f602f418480ba80f71ae432680a500f6020c0068085115604cc1c48964810b020c35b8715017a01ec06a900f0109035605e85b1014902f605d807b014a00340d8822d056602f435c866d00ea086406f40bd801a06c403d822d0566186480580a48177003442381d500f602942d8880c810b0e24450407b81060e24006807b108e03ec4b2407b80f602940bd808503fa19ac4ad4085810a071c052817b01aa133c3c140858c3201ec04180a507c63c14206808500fe02ec052817b023d0216052817b023e07f203dc18101060b3c052800d01b607f44b2883d0c3e0a9c49b8115098e03f41f180bd010a23ac6f8829b0c0e0a14264807b0ef503f605281fd02f60b3c0e3815307f9036e00680db108e03ee00681b1010602947a881bd038e094c12f83e300de24c206dc619014a01fc167800d01b61dec13340db8c32029403f808301b60f8c042825301f602ea042c0851be103ee0de80a481b7029406a81bd038e3e747c28c030dc2210206ac619014a01fc05dc77b03a9020e052800d010606c4017861900ae075413a80ba81070294006817b0106071c135905f1ac60b4c7dd830e81070354052861f07423bcc0ab800d01b60c3c04182d281b703541d080a50f0a1adc38a861f1fe602ec41d40d584ea094c00682cf10960e8474a883b061e125c5cb806f086605b433a40a5814a004c02a82e303b60c2435b871504ea05e400682ff098e381c7f9826107120b9a052c0d5038e076c00682ff01f60154052805520be071c0ed849501aa003417f80db0b9e358a07dc495081a3954712878104a607a42ea85d31e8e3aa2052c1790149036e02a81db001a0bfc30b85f881ab076c00682ff060e096c7c184c714dd034e71c8005040503462ac8265092a3e1a064c1d50ae2224a050c063014103062ae8300817b06fc00980a2814b05ec171401f80c615c41088e2503a6094c300849509a2131c2b88f8307aa13b400f8713083e1cb42ba8ac481430b6c10881b08027004c7124069839a08ca028c3a1056a04c201bc1d300d1004e01b83e300260cfc0284013806e3d941f182830026036c0284013806e3d941f18389030e18c4009808707e205842238c0500a1004e01b83e3002501460288583050600dc1c48afd001a220c11881870c62110c01181d30465008e011801280a300dc1c481870c62110c054800305063dfc21787730ada15840288afd17ae0d1c1f98e13079d01462b68f3b15fa375201bc283000618c401b8e5507be1624028900518ce018c0608243090d01460068e55145a06840c38631007e0df41bf822515fa2f5a01fcafd018100de01b8afd007d00de21986bb050602a40c390051e76319c0318243027e01442178037062101461219005001a08c4122403f8866068435d8283015218c4006803f0462160c009837d1c76089c1fb8142807f000c74a8283030e18c45eb80f9085e1dcc0a5822507420dfc54d403d971610cc5c8400d95fa00f4219800d007e004a006c00d1c3600f400690050c4a108c54f86cb08664364243801280572bf4009400d801a000401540379312004a015c03d087610cc0068e2500562bf4211803700a22f5c0208feb04c501467e38de505f23d2c1d24037807a00340158afd084600dc3068bd6806f00f42198e2500822644131402b95fa00f402584330025003601e862500a200ac05280370a4a00342ef80fb01aa034a01bc0bd0056028401e805102da18945eb8037174d02f6050802b007a01440b6842308761894302860b01a22f5c21b8989174d0296050803d00a205b42118625024e2f5c052860b19b212fa052c03d084601440b680a1024e2f5c219843b0c4a05b42f18f450b6614140b388d1066a0e0c2a540a1805600f4028816d014a049c02080a11e8a225c0118ba68143049c86c402b80560284052c0a51c4a00f421983c704c63c1c2b38256814b001402840a180a205b4050800517ad028601e843300a200ac13180a51c4a02847a040a5801a2a0a015c0a507122a7c01e805102da1244211843b0c4a094c09380fd0056074c05e8bd680570ca416d8117000600ac85780c912b503f6028812704a6029419a8389153e0ca416d803d02da124421984230876189401d8ead0ed206f426684d10c0203f45eb895b10fa032606488d881fb3f1c25f8437063e07e4044800b078903a60548896814b2a7c01e80511ca205b42198013063a1774020810080a32bf40288a9f01fa177401e843301d2004c01e843312fe029207ec03d0866014461c857c81d3014407e84d5007a10cc0748e25007a10cc54f8171175103f601e843301d22a7c07e8e251d5903f616d802b0bba124c167826302e2303206aca9f1c4a0f2c1c4803d084603540e3802b09aa40040a982af0cca276a06aca9f1c4a0f2c1c4803d0846035426a900102a6199407e805504e621a207ec26d04f2210206aca9f1c4a00ec16d8c871d59014657e8041153e00fc5d38d9105b61254015401d803a3a52021c3811f6500fe01e804b0e7a4364011403d8082189486b80011c4a) (q (ReplayFast.packedGroup 6 0xae0148023001e40145b64029801e3a52011c00f1d2a00540118029092e0cc436a86d30c9e1c4c8538015001a06ec04d836d1fe500a6007800d015e106c4db4023801e10cc61c8b6e802b003c00681dd030a00bc02b8015036e037c17b841b1d2a06b4011843303ba2dbc17e8145163201d40eb40239e16376c4bd401581be0774007802f00ae00340c284111d2a005444b828900790056007802f035a3a540068185082216b41f381dd00ae18ac00a81a30472104c0eb8181070a1aa200ac00f005e3a5400681850822077402b83df1712028c04a80150c560f9c21d8aad034100561ef8e951bc24344142843d045219f2007c38900460054007800d005207740f381b705e606b40928053029a0a34147818503ba215432286f10ca61dfc0dc4029802a003c006802900560354437402b801a003c00a8029098e3aa438c802b058614a40cf402b801a003c00a80290056434c434402b801a003c00a8029098e3aa4388870d1c1216b420a8ed50a562702014c9e300e6276c4e38617017d008e00a800f064600344ee83890052008c01589e313b6076403589c68057125404c84c71d521c64388866d0c9a1abc36c870d08d200ac03a80bd02e6180c04e83731386014c0aa85ad1faa04d4261898680570b0c1cf819e805307740eb818503ce06dc1cf86f50c9604ca011c1d71196230403d88c4802b0034007802b00460f8c315842b071200a401d801515fa0eba00ac3a707d212fc00a80aa807710ac4ee8525201200ec01f8075181500fe0ee81bb01ca131c6d0403b83ae232c4608c03118900a613f88c300ea00a2015c3e30c56003c0c08f050712021c015402981be09fc4e989c1010a219a011c02907c63c1457e8565014602540008285216a073401140298aca003c315838908b60034215803e801f003437080c100fe0e240078009005218ac2b28afd02260bc2014c03b005203246f0839900d209ec02e4069818a012202ec06901aa02ec065805c81ab06140dd90af139101a610b81d71a7e230202ec41b0a561b9c1e084950dd207740eb864f0cc6014c03a858c801f003c03f80c10712035401480c91bc20e8c2b780f700ba0c5408d8de715fa1a3c738904b198205bc195844100d20ce206ac07f012a00042818af31c01017603f80c11eda0324014805d012903262b88688801f01fc0608007001e0c5c1e28f6d0d1103160d68813017a219204cc1bb017a272203fc6e1001a01fc0ee81ad03ae061402980750842037c06580991532091a03fc6e10076003406480c50376232c4eb805301d6365432486450c96193432e86db0e3201fc04080eb019603fa03fc00d03760e244e4807f1da63abc2f983490356042c4d087430752102a062c0c90dc200ec06280d507120b0a06ac2170842131c30b84cf09e61c4438685db15320b72062c4c70c2e014c062909907122302062c0750a9e03141c48a9913310326370803b001a0124437881300ea03141c4886481830f8c014800d0dc20f7406084951afa0cec2198c12818300ec06f8125035a075c0c28f3d034502ee06f827f215e2702035c5ad00d501ee03d900e814b057c27e40a191c6206414980df157e2372045c2050252007a034c4b9091201a2042c1770189020e006825a80f714a438c4055801a223a024c00d057a020c02481eb00aa0ad400f81d300f608fa02ac00d057a020c009821d045e131c02a81a9009207ac75e85bd058a1cfc1c487151e1e0a7a041c055035201240f5817503bd01ee1178013043a41043218abb0445015602a800d0579015603d8055053e01240f58421045e131c1568c3f0e7e1c547f9822e80ab08bc263804903d60e2418682c5099e2a6416b82ad1d42015439f821d0e2a1254276407b95320b5a02ac04903d60ab4186822f0026077c01d866a809301ec0248013001a015412d830d003e0af410e852d045e131c20d8db3084a06a46018389058901ee0248013001a015400f82bd043a14b4117829f1c4a074c1298d39047d0126186800d00920af202ac22f001a0af42638055045e408482081d3043a088c11f849509a21d1438784ec80ab0c34024c22f098e012420d8d428093077c15382d70562007c1178181098e012411f80551cf61b8455580d90352022c3ab82c480ab0ac400f82a705ae012411f8181054e0b5c6ff822f09a2131c158801f057e185c37081a90b5a015407a80f3045603041114055830239ec82e821f14c501260c0811515320a6c15086531f8e18143038d571bfe07440248553094a087c1e1401f81060e2403d80550026007c0f9883e8107007c03d808310cd007e03d80550026071c052800d010a028405d8389003e22ac4b280bd8266193438c8e98803f0284042807b00aa004c006825b003e071a05dc0bb107602f403d80550026071c04284931f06003412d80a500ae225c74a8b98817b028403d80550026071c042861b014a003405788ab02e6142c0e988f481770284042807b00aa004c00681c7014a018c0e1904301cd0286042807b00aa004c006825b038e02947128253014234541d0826b112e2e642958f8d01ce211a050c07b00aa090c71280130516074c04281c7014a0e2405090af157e25741ee8e9a81430e2403d80550486021400981c7001a211c7c2883d18062102042c07b00aa004c0e3808503aa02940bb800d0362) (ReplayFast.packedGroup 6 0x323a02cc1d300b101c672a8063801e016c00a820104a60a3c0208025006a0d1c1828c8b05620abc128832706ea236a02dc05b0866018a037c5950105018e00a820100c600941a38f5503a601ae01283471c2204b400a82010d1e33942c780ac80b70054100806f05c2016c140806b1e32001c0e98b6b032d01ae03780150402016c140824105c20b7c096802500d6008c10481d30166080401183dd071219d40478607079e03bc06f8495062501be0358027804e028a035c025068e3d540e98025068e3844247812d0d1e01040078025002a080470083891eb611bc1ff86fb117a34ca034ce6b02b9019606f84c7030501861a8805f821e31d4091405d849e00ac12a404983da2b840b1829a808b028c0098049008a06d4418805302ee00344928617098e426448983890002242a024c0450146004c11b404580ba00a40248053104e01141c48828808b0174022804900a6028c05e8e091016090c416404980ba011430d84950052012414b827b001a0b2c263805f09de1c4c396901f01a2092c16a83dd1eda0cd46d5405f899e0e24163405d80ba007c02f81b303fe05dc032838903ca2154324865d00c101962b88001005d017e02e801f00be14b4006857104b6131c1ea405f801a20cc006812f059615c4857891507120004486405d8ca2028a02cc025014a0a6427e4057804a0b92022c1b300a607fa015c0a901460d0402b80d3053a074c00285a301a612843158ee1097a3c1c2b0816d071201bc015802d0082003c02c806d217210ec1fc8a53010e011469a834f012d016678385610c5601040b68bd90876294c0438d19084a26bc6794057805612842c9402b800a12840b6849100ae02a4020808b001e063c1a080d30b460cd402c90510c5601bc1c48ee1097a0d241ab80df005641f42638d6280b317bc1f090a301ea030a02bc341000a05b4045833501e24144054815b04c5015676386b90d5e19b4159841f0b5a0e7409b83b70dd9013e12688b303a1013624a832e804710fc01182fb00c900fe01382ea807b42b42169072804710cc70d85e9007a38c470e801d003e00fc85c8d51015e0ac415580231c6e003a011c2d90046216a01fc01d1c3a38c470d803d0bd200b43a68aa11bda00fc61190b8807f2c4c1038b3b016e1d540718766807b007470a8449005a3cec0318027014606940bf8433009d00ee15a814e806707a40a78c848057037c4e98287140a187c088400180520004328803280030c8c74a803b001e00ac13a8123000200ca015c00f064609c4024805503c205ec01584c71042005c6b1403b86463a54006803b04a63894087800f002e295c15981c0807700cc1918e950002048a019c3231d2a003444b801f005200cc24c803f021e08541058b2d1ba62d2a019c03b00520c8c74a803302460a3c006803d0206086c0e9892500fa033c2f8403d86463a54087828f003e0ad4155803d092e0a8c1068e3701060a5429982c0807b0c8c0068e95112e2e5c2e8803e807700a41918e95021e225c1388b97007a01542e8803a807b0c8c13880291d2a007c0068897009a00f40c9404d8646225c74a80290066048c1478271001a01340e9883315a64032026c03d003d00fe12d8b98807b14b401dc083173100ce1298e251e8100a602b80590091009e1a183e3068210cc19d81d318261a3c0864017802e009c092832d1a42125c74a889715b9009e013800f04d2007c00b82530e5e0f940c081451eba325c2368845031e0132013c017001e09a400f825301ae0364397802707ca0604370856f1eba03dc23683c9091e0dbc25d4027802e40143978253002e225c74a8d2116ee2ccc1bd8fa5024a125c6b740178066003c134801f00523fac397801704a6009c6dd8f931c362bf405c40278066003c134801f00521cbc00b8253004e028c06c80d7011a05040798c0900e2374c0c886350eee0c0c3a44033801e09a400f80290e5e10cc06c80a30302051c1a181990666013a014c763001e09a400f872f04a631b47c98feb153e005c0c8854902522bf4828401784a61cbc1ee8de503de37844a683171ba6063c0a48017154a22ba011c0530ce90056000801e801f005400780330576014c4314015802a00ec24b800f001a02bc26382bb0c2e008c02f9099136a12444db841b005222fc03a8d9508f6191c32689010dae1c3438c837109e60d242fb823d07da175a014c00d001e005401d8497015e26dc20d84c70576185c011805f213226d4248802905ea18ac0c08e95007a1c643a0870309e624042fb84cd0122175c29283b3085e0894353867c807b0aec02f800d015e0bd432686af013600f404f403b801e005401482f5001a00ec15d80af00be131c01584f1117e1c6432686af1d2a26dc04d809f083600f61af81551d7e26e42128674807700a417b80ed001e3a5401482f7001a02045cb4023801e008c4de802905ee2742011c00f1d2a008a015c4c70c05008e00a861b001e0a2401180c70056003405788631a42041c29589b6805700a400a82f710ce3fac073827e8047008c13d868f0245008e0078289112e2cb40158023001e0a2444b843317220eec433402b801e0a2444b8b8a8053003c00a8023005200ac006816d007602bc2638b8c805700a400a800f001a00ac5b88497015e131c5b9402b805200ac011800501f203b201dc4971715))) (q (ReplayFast.packedGroup 5 0x1bc01a805700c9000e0018e25002e0f8c0118017000e1694711862b010d008e0668021006e001c00b802300e22bf401f801d000e16947118043004e0b32011c007004600fc066800f004200dc00e80170082001c06985a500860144013805f00c200ca011c0cd001e008401b8007002e0074020801f00c201a4042807b00fa0474154802d00ea010c19d85a4803f00740a78022802f005c0068007007e009200bc017003d011602780448093012400f403d840200f2043c201015902160fb801e810708042f540818d46011203fc1bf05d501f62718044808f011c022407b8232007a03ac0b5003d01ce02281f1003d01c60228d57003d01be100874e80d70804856406983ea007a031c08d0089016e555801e80b333f400f4051853a0112026ce270089010e110801e806f064400f403181120112016c19d008900860c7801e802f0074003803f000e008400b82628043003c01281c10e5e09d413b8021029d009e1a38e6b1d0a04240344025800e098a011c007006233d2010c2a510da3fc442f400d84d2003a003c00312fe001c00680130001003600680070026001c00a8003004a080401180af005e00847c684c71b5d009600680070026000c057802f002a00940f4804d021d0096017820118460bb4028852d092a38d45cc4007802a0094003820100450096001801504021a3c051862b0342314c27280ac800f005410082530d1e010400780070052043c19b82af05620944411876109ee236c0ca8034800f1a3c0208003002a08041de4003803a000c00a8201000e008e0118762800f001c1708003002a08040128347004e0b2401b80ac804f080416f8025005a0d1c0138058805b00b4070851303a6010a02cc34705c20b7c1008ee91522356c03984b30336115c01b402783a63d52010c0130255001e013868f000e00941a38003002a080400681810c560e247828d8b00423cec2228f7f11063ca47868dd48043060400a8201152231b473d80a3050a314c0108f00800f00941a38003002a08042a98f55051e01ac0e58f048007001c00a820100de009402c80150402001c011805b00e6018c14080030296084a031c01500b601641008007004601cc012800d07ba0ea410981c901be028405882b5076901660138006809708043b5404385320e2a003c06305be001c00a820100b1001e0318013004a0d1c03182e100e2016c00a8201051601d478c8007009642d4021404b88de10d4025810480eb005402d807100c6009410082e105be01cc03a807b1e8a29c411d8299012501ee6aa82010712024a03ac1d300c501ce104807303121a0410a8b21183901ce08781af183e) (q (ReplayFast.packedGroup 4 0x3c158903a801300740918029005e225c19784951a3a2f6c1b58c391a01001e010801d000a000409180290006010400880af001e033404a8047000e2f3467a8ca119de006c0c582e90072019c053836b00c633b4022801e800f00a415982a70262002c0044001803a00140018001000e392c137806b007a01040748815007602ba003c0030002001400380af008242f2003c0210002007400280031c4a01fc0078d21109a09d42b3804910b602041538059029e00c402240018002001c009800c800f0074014810f0002010400280030022003c0668095008e001c038800b030230e4022806d00b62ddc31c843302420522003c001002200740148007021d00460028e24801706041778dd31cf5002642d805305b1001e00782d104ea09740208a971532012442888571922015483340058006001c0b680dd01d2225c00280cd20de29f400a817d113601140208f31090601340b48a9107b24144025837700f1000e00180091c49000e00b80030b96000c0028017001200ac045846b034e01741e8824900160b347bb81690021005e0018009005600dc0d3813d019a01cc397803f04c5002600b80030152000c1a08003002e00541e8800905c201dc53e812702da1d445278d8c802f000c53e8003024e094c00a868f0b3a358400c8165025a) (ReplayFast.packedGroup 0 0xe80050002048c00180290012010400380af001610b4041400b9d06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22595 : (runProg 6 (evenMask 217) (s22595,get4 s22595 0) p22595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s22595 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4876 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1288,Z5788,Z1288,Z1288⟩,⟨Z2340,(R (R Z7011 u44 44) u70 70),Z2340,Z2340⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z315 15),(R (R Z5036 u76 76) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1427,(R Z6250 u94 94),Z1427,Z1427⟩,⟨(R u113 Z2622 113),(R Z7172 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3522⟩,⟨⟨(R Z588 u44 44),Z5454,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1762 u106 106),Z6698,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7649,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3767⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5598,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u104 Z2009 104),(R Z6869 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3100,(R Z7788 u44 44),Z3100,Z3100⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4919 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1323 82),Z5982,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u38 Z2368 38),Z7058,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5107,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1497 u85 85) u94 94),Z6418,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2687,(R (R Z7423 u85 85) u94 94),Z2687,Z2687⟩,Z3589⟩,⟨⟨(R u79 Z660 79),Z5506,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,Z6735,Z1817,Z1817⟩,⟨(R u113 Z2956 113),(R Z7689 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5662,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2099,(R Z6889 u70 70),Z2099,Z2099⟩,⟨Z3119,(R Z7838 u118 118),Z3119,Z3119⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4974 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1376,(R (R Z6059 u70 70) u94 94),Z1376,Z1376⟩,⟨(R u112 (R u104 Z2500 104) 112),Z7114,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,Z3352⟩,⟨⟨(R u65 Z450 65),Z5140,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6494 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2761 38),(R Z7567 u94 94),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3633⟩,⟨⟨Z710,Z5532,Z710,Z710⟩,⟨(R u104 Z1861 104),(R (R Z6791 u85 85) u118 118),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z3002,(R Z7727 u94 94),Z3002,Z3002⟩,Z3878⟩,⟨⟨Z1141,(R Z5725 u106 106),Z1141,Z1141⟩,⟨(R Z2159 u44 44),(R (R Z6960 u70 70) u94 94),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3165 127),Z4810⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5001 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1401,(R Z6099 u70 70),Z1401,Z1401⟩,⟨(R u49 Z2546 49),(R Z7147 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3437⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5175 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u88 Z1650 88),Z6566,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2849 127),Z7622,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3684⟩,⟨⟨(R u79 Z745 79),Z5563,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1932 38),(R Z6835 u94 94),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z3045 127),Z7747,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4092 u76 76)⟩,⟨⟨Z1235,Z5751,Z1235,Z1235⟩,⟨Z2276,(R (R Z6983 u70 70) u94 94),Z2276,Z2276⟩,Z3215,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4903,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1294,(R Z5842 u106 106),Z1294,Z1294⟩,⟨(R Z2345 u111 111),(R Z7015 u70 70),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5041 u76 76) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1443 u76 76),Z6290,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2633 113),(R Z7343 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3540⟩,⟨⟨Z618,Z5470,Z618,Z618⟩,⟨Z1771,(R Z6713 u70 70),Z1771,Z1771⟩,⟨(R u49 Z2921 49),Z7663,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5607,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z6874 u44 44),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨Z3107,Z7795,Z3107,Z3107⟩,Z4580⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4958 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1330,Z5994,Z1330,Z1330⟩,⟨(R u112 Z2390 112),(R (R Z7080 u85 85) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z414 1),Z5113,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1506,Z6446,Z1506,Z1506⟩,⟨(R Z2696 u84 84),(R Z7444 u85 85),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3598⟩,⟨⟨Z683,Z5510,Z683,Z683⟩,⟨Z1828,(R Z6743 u44 44),Z1828,Z1828⟩,⟨Z2976,(R Z7694 u94 94),Z2976,Z2976⟩,Z3858⟩,⟨⟨(R Z969 u81 81),Z5670,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2133 u106 106),(R (R Z6896 u44 44) u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3123,(R Z7845 u44 44),Z3123,Z3123⟩,Z4754⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4979 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1388,(R Z6071 u70 70),Z1388,Z1388⟩,⟨(R u113 Z2525 113),(R (R Z7123 u44 44) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3394⟩,⟨⟨Z471,Z5146,Z471,Z471⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6519 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2770 38),(R Z7578 u94 94),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3642⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5537,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1871,(R Z6813 u44 44),Z1871,Z1871⟩,⟨(R Z3012 u106 106),(R Z7731 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3882⟩,⟨⟨(R Z1154 u24 24),Z5731,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2217,(R (R Z6969 u70 70) u118 118),Z2217,Z2217⟩,Z3182,Z4815⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5007 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 Z1405 20),Z6122,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2570 113),Z7160,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3454⟩,⟨⟨(R u15 Z518 15),Z5191,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6595 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2859,(R Z7630 u118 118),Z2859,Z2859⟩,Z3715⟩,⟨⟨(R u79 Z751 79),(R Z5569 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1942 38),Z6840,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3056 127),(R Z7757 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4328⟩,⟨⟨Z1259,Z5766,Z1259,Z1259⟩,⟨Z2316,(R (R Z6989 u70 70) u94 94),Z2316,Z2316⟩,(R (R Z3228 u94 94) u118 118),Z4853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4909 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1301,(R Z5851 u106 106),Z1301,Z1301⟩,⟨Z2354,(R (R Z7030 u44 44) u70 70),Z2354,Z2354⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u79 Z346 79),Z5088,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,(R Z6310 u85 85),Z1447,Z1447⟩,⟨Z2647,Z7356,Z2647,Z2647⟩,Z3557⟩,⟨⟨(R u79 Z645 79),Z5485,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1789,(R Z6721 u70 70),Z1789,Z1789⟩,⟨(R u49 Z2932 49),(R Z7676 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3827⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z5636 u106 106),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6878,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨Z3111,Z7812,Z3111,Z3111⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4964 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1343,Z6026,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7101,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u1 Z426 1),(R Z5120 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1513,Z6458,Z1513,Z1513⟩,⟨Z2700,(R Z7449 u85 85),Z2700,Z2700⟩,Z3614⟩,⟨⟨Z691,Z5520,Z691,Z691⟩,⟨(R (R Z1844 u40 40) u44 44),Z6747,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2982,(R Z7702 u94 94),Z2982,Z2982⟩,Z3863⟩,⟨⟨(R u20 Z990 20),Z5705,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2143,(R (R Z6921 u70 70) u94 94),Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R Z7849 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4761 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4986 u76 76),Z141,Z141⟩,⟨Z1393,(R (R Z6083 u44 44) u70 70),Z1393,Z1393⟩,⟨(R u113 Z2530 113),Z7128,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3412⟩,⟨⟨Z480,Z5152,Z480,Z480⟩,⟨Z1618,Z6538,Z1618,Z1618⟩,⟨(R u63 Z2815 63),(R (R Z7586 u94 94) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3652⟩,⟨⟨(R u15 Z728 15),Z5543,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1918 u102 102),Z6819,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z3016 u106 106),Z7737,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3930⟩,⟨⟨(R Z1181 u85 85),(R Z5736 u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2235,(R Z6973 u70 70),Z2235,Z2235⟩,Z3195,Z4821⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5013 u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u20 Z1409 20),Z6146,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7164 u44 44),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3463⟩,⟨⟨(R u79 Z551 79),Z5428,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6662,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7635 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3733⟩,⟨⟨(R u15 Z759 15),Z5575,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6845,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z3071,(R (R Z7761 u44 44) u118 118),Z3071,Z3071⟩,Z4428⟩,⟨⟨Z1265,(R Z5772 u106 106),Z1265,Z1265⟩,⟨Z2326,(R Z6993 u70 70),Z2326,Z2326⟩,(R u63 Z3234 63),Z4858⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4914 u76 76) u106 106),Z35,Z35⟩,⟨(R u82 Z1316 82),(R Z5954 u70 70),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2358,(R (R Z7034 u70 70) u118 118),Z2358,Z2358⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z375 u40 40),Z5102,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1492,Z6402,Z1492,Z1492⟩,⟨(R u20 Z2667 20),Z7387,(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3566⟩,⟨⟨(R u79 Z656 79),(R Z5489 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1812,(R Z6727 u70 70),Z1812,Z1812⟩,⟨(R u113 Z2947 113),(R Z7681 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3831⟩,⟨⟨Z960,Z5655,Z960,Z960⟩,⟨Z2083,Z6882,Z2083,Z2083⟩,⟨Z3115,(R Z7833 u44 44),Z3115,Z3115⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4968 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1369,(R (R Z6042 u70 70) u85 85),Z1369,Z1369⟩,⟨(R u112 (R u104 Z2494 104) 112),Z7106,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,Z3320⟩,⟨⟨(R u65 Z441 65),(R Z5131 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1522 u22 22),(R Z6475 u44 44),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2738 113),(R Z7458 u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3618⟩,⟨⟨Z695,(R Z5525 u106 106),Z695,Z695⟩,⟨Z1852,(R Z6783 u85 85),Z1852,Z1852⟩,⟨Z2990,(R (R Z7723 u44 44) u94 94),Z2990,Z2990⟩,Z3873⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z5712,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z2153,(R (R Z6936 u70 70) u85 85),Z2153,Z2153⟩,(R u127 Z3154 127),Z4803⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4991 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1397,(R Z6091 u70 70),Z1397,Z1397⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7133,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3432⟩,⟨⟨Z502,(R Z5165 u106 106),Z502,Z502⟩,⟨Z1629,Z6558,Z1629,Z1629⟩,⟨(R u127 Z2837 127),Z7593,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3677⟩,⟨⟨(R u15 Z741 15),Z5550,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R Z6829 u94 94),Z1923,Z1923⟩,⟨(R u63 Z3025 63),(R Z7743 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4020⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5744,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2240 u111 111),(R Z6978 u70 70),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3200,(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5019 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1413,Z6166,Z1413,Z1413⟩,⟨(R u49 Z2607 49),(R Z7168 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3508⟩,⟨⟨(R Z562 u76 76),(R Z5436 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1736,(R (R Z6683 u44 44) u118 118),Z1736,Z1736⟩,⟨(R u88 Z2892 88),Z7644,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3741⟩,⟨⟨(R u15 Z764 15),Z5586,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2002 u40 40),(R Z6854 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3095 u44 44),Z7765,(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4524⟩,⟨⟨(R Z1283 u81 81),Z5780,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2330,(R (R Z6999 u70 70) u118 118),Z2330,Z2330⟩,(R u63 Z3241 63),Z4863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4886 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1289,(R Z5820 u106 106),Z1289,Z1289⟩,⟨(R Z2342 u111 111),(R Z7012 u70 70),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z5037 u76 76) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1433,Z6254,Z1433,Z1433⟩,⟨(R u113 Z2623 113),(R Z7321 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3524⟩,⟨⟨(R Z589 u44 44),(R Z5457 u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6702 u118 118),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2912,(R Z7650 u118 118),Z2912,Z2912⟩,Z3771⟩,⟨⟨(R u79 Z792 79),(R Z5601 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2010 104),Z6870,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3101,(R (R Z7789 u44 44) u118 118),Z3101,Z3101⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4920 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1324,(R Z5987 u94 94),Z1324,Z1324⟩,⟨(R u112 Z2377 112),Z7062,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5108 u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1501,Z6426,Z1501,Z1501⟩,⟨Z2690,(R Z7424 u85 85),Z2690,Z2690⟩,Z3591⟩,⟨⟨Z669,Z5507,Z669,Z669⟩,⟨Z1818,(R Z6737 u94 94),Z1818,Z1818⟩,⟨(R u113 Z2958 113),(R Z7691 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3849⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5665 u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2122,(R (R Z6890 u70 70) u94 94),Z2122,Z2122⟩,⟨Z3120,Z7839,Z3120,Z3120⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4976 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1381,(R Z6062 u70 70),Z1381,Z1381⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7116 u118 118),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3373⟩,⟨⟨(R u65 Z452 65),(R Z5141 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6495 u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2764,Z7568,Z2764,Z2764⟩,Z3637⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5534,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u104 Z1862 104),(R Z6807 u94 94),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3004,(R (R Z7728 u94 94) u118 118),Z3004,Z3004⟩,Z3879⟩,⟨⟨Z1142,Z5727,Z1142,Z1142⟩,⟨Z2189,(R Z6961 u70 70),Z2189,Z2189⟩,(R u127 Z3166 127),Z4811⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5002 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z1402 20),Z6106,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2547 49),(R Z7150 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3439⟩,⟨⟨(R Z510 u106 106),(R Z5176 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1655 u94 94),Z6567,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2850 127),(R (R Z7625 u44 44) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3686⟩,⟨⟨(R u79 Z747 79),Z5564,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1933 38),(R Z6836 u94 94),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z3049 127),(R Z7754 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4112 u76 76)⟩,⟨⟨Z1236,Z5752,Z1236,Z1236⟩,⟨(R u112 Z2285 112),(R (R Z6984 u70 70) u94 94),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R (R Z3225 u94 94) u118 118),Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4906 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1295,(R Z5844 u106 106),Z1295,Z1295⟩,⟨(R Z2347 u111 111),(R (R Z7027 u44 44) u70 70),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z341 79),(R Z5054 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6298 u85 85),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2634 113),(R (R Z7348 u44 44) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3542⟩,⟨⟨(R u15 Z621 15),Z5471,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1772,(R (R Z6716 u70 70) u85 85),Z1772,Z1772⟩,⟨(R u49 Z2926 49),(R Z7665 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3820⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5614,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2063 104),(R Z6875 u44 44),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3108,(R Z7796 u118 118),Z3108,Z3108⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4959 u76 76) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1334 82),(R Z6011 u44 44),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7095,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u1 Z415 1),Z5114,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1507,(R Z6450 u94 94),Z1507,Z1507⟩,⟨(R Z2697 u84 84),(R Z7445 u85 85),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3602⟩,⟨⟨Z688,(R Z5514 u106 106),Z688,Z688⟩,⟨Z1834,Z6744,Z1834,Z1834⟩,⟨Z2977,(R (R Z7695 u94 94) u118 118),Z2977,Z2977⟩,Z3859⟩,⟨⟨(R u20 Z978 20),Z5671,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2134 u106 106),(R Z6897 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3124,(R (R Z7846 u44 44) u118 118),Z3124,Z3124⟩,Z4756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4980 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1389,(R Z6078 u70 70),Z1389,Z1389⟩,⟨(R u113 Z2526 113),(R Z7124 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩,⟨⟨Z472,Z5147,Z472,Z472⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6530 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2775 u22 22),(R (R Z7583 u44 44) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3644⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5539,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u38 Z1873 38),Z6815,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3013,(R (R Z7732 u94 94) u118 118),Z3013,Z3013⟩,Z3883⟩,⟨⟨(R u88 Z1161 88),(R Z5732 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2218,(R Z6970 u70 70),Z2218,Z2218⟩,Z3188,Z4816⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5009 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1406,(R Z6126 u94 94),Z1406,Z1406⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7161 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3455⟩,⟨⟨(R u15 Z519 15),Z5423,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6598,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2860,(R Z7632 u118 118),Z2860,Z2860⟩,Z3716⟩,⟨⟨(R u79 Z752 79),(R Z5570 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1943 38),Z6842,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3057 127),Z7758,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4332⟩,⟨⟨Z1260,Z5767,Z1260,Z1260⟩,⟨Z2317,(R (R (R Z6990 u70 70) u94 94) u118 118),Z2317,Z2317⟩,(R (R Z3229 u94 94) u118 118),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4910 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1304,(R Z5852 u106 106),Z1304,Z1304⟩,⟨Z2355,(R Z7031 u70 70),Z2355,Z2355⟩,Z3264⟩,⟨⟨Z349,Z5090,Z349,Z349⟩,⟨Z1452,(R Z6311 u85 85),Z1452,Z1452⟩,⟨Z2664,(R Z7357 u44 44),Z2664,Z2664⟩,Z3559⟩,⟨⟨(R u79 Z646 79),Z5486,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1796,(R Z6722 u70 70),Z1796,Z1796⟩,⟨(R u113 Z2940 113),Z7677,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3828⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5637 u106 106),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z6879 u118 118),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z3112,(R Z7813 u118 118),Z3112,Z3112⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4965 u76 76),Z88,Z88⟩,⟨Z1350,(R Z6030 u70 70),Z1350,Z1350⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7102 u44 44),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3317⟩,⟨⟨(R u65 Z434 65),Z5126,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,Z6462,Z1516,Z1516⟩,⟨(R u49 Z2701 49),(R Z7450 u85 85),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3615⟩,⟨⟨Z692,Z5521,Z692,Z692⟩,⟨(R u104 Z1849 104),(R Z6774 u44 44),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2984,(R (R Z7710 u94 94) u118 118),Z2984,Z2984⟩,Z3864⟩,⟨⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z5706,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨Z2144,(R (R Z6933 u70 70) u85 85),Z2144,Z2144⟩,⟨(R u127 Z3151 127),(R Z7851 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4767⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4988 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1394,(R Z6086 u70 70),Z1394,Z1394⟩,⟨(R u113 Z2531 113),Z7129,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3417⟩,⟨⟨Z483,Z5154,Z483,Z483⟩,⟨Z1619,Z6546,Z1619,Z1619⟩,⟨(R u63 Z2826 63),(R Z7587 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3654⟩,⟨⟨(R u15 Z731 15),(R Z5544 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),(R Z6824 u44 44),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z3017 u106 106),(R Z7739 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z5737 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2236 u111 111),(R Z6974 u70 70),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3196,Z4823⟩⟩,⟨⟨⟨(R u38 Z256 38),(R (R Z5014 u76 76) u106 106),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1410,(R Z6150 u44 44),Z1410,Z1410⟩,⟨Z2594,(R (R Z7165 u44 44) u118 118),Z2594,Z2594⟩,Z3464⟩,⟨⟨(R u79 Z555 79),Z5429,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6670,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7638 u44 44) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3735⟩,⟨⟨(R u15 Z760 15),Z5579,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6846 u118 118),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z3086,(R Z7762 u44 44),Z3086,Z3086⟩,Z4432⟩,⟨⟨Z1267,(R Z5773 u106 106),Z1267,Z1267⟩,⟨Z2327,(R (R Z6996 u44 44) u70 70),Z2327,Z2327⟩,(R u63 Z3236 63),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4915 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1317,(R Z5955 u70 70),Z1317,Z1317⟩,⟨(R u38 Z2365 38),(R (R Z7036 u70 70) u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5103,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6410,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2678,(R Z7389 u44 44),Z2678,Z2678⟩,Z3572⟩,⟨⟨(R u79 Z657 79),(R Z5491 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1813,(R Z6728 u70 70),Z1813,Z1813⟩,⟨(R u113 Z2952 113),(R Z7683 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3832⟩,⟨⟨Z961,(R Z5656 u106 106),Z961,Z961⟩,⟨Z2084,(R Z6883 u118 118),Z2084,Z2084⟩,⟨Z3116,(R (R Z7835 u44 44) u118 118),Z3116,Z3116⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4969 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1370,(R Z6050 u70 70),Z1370,Z1370⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7107 u94 94),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3324⟩,⟨⟨(R u65 Z446 65),Z5135,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1525 u22 22),Z6478,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2743 113),(R (R (R Z7481 u44 44) u85 85) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3619⟩,⟨⟨Z696,Z5527,Z696,Z696⟩,⟨(R u104 Z1855 104),(R Z6784 u85 85),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2992,(R (R Z7724 u44 44) u94 94),Z2992,Z2992⟩,Z3874⟩,⟨⟨(R Z1046 u22 22),Z5714,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2154,(R (R (R Z6941 u44 44) u70 70) u85 85),Z2154,Z2154⟩,(R u127 Z3162 127),Z4805⟩⟩,⟨⟨⟨Z163,(R Z4992 u76 76),Z163,Z163⟩,⟨Z1398,(R (R Z6094 u70 70) u118 118),Z1398,Z1398⟩,⟨(R u49 Z2542 49),Z7134,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3433⟩,⟨⟨(R Z506 u76 76),Z5171,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1630 u24 24),Z6559,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2841 127),Z7594,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3680⟩,⟨⟨(R u79 Z742 79),(R Z5559 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1929 38),(R Z6830 u94 94),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z3036 63),Z7744,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4040⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5745,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2241 u111 111),(R Z6979 u70 70),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3201,Z4838⟩⟩,⟨⟨⟨Z300,(R Z5020 u76 76),Z300,Z300⟩,⟨(R u20 Z1414 20),(R Z6234 u85 85),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2609 49),Z7169,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3510⟩,⟨⟨Z579,Z5443,Z579,Z579⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6686 u44 44),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7646,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3756⟩,⟨⟨(R u15 Z766 15),Z5587,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2004 104),Z6855,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3096 u44 44),(R Z7766 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4528 u106 106)⟩,⟨⟨(R Z1285 u81 81),Z5781,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2331,(R Z7000 u70 70),Z2331,Z2331⟩,(R u63 Z3247 63),Z4865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4887 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1291,(R Z5822 u106 106),Z1291,Z1291⟩,⟨(R Z2343 u111 111),(R Z7013 u70 70),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5039 u76 76) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6282,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2624 113),(R Z7332 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3525⟩,⟨⟨(R Z590 u44 44),Z5465,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1765,(R Z6703 u118 118),Z1765,Z1765⟩,⟨(R u49 Z2914 49),Z7651,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3773⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5605,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u104 Z2013 104),(R Z6872 u118 118),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3105,(R Z7792 u118 118),Z3105,Z3105⟩,Z4552⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4952 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1328 82),Z5990,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u112 Z2378 112),Z7067,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5110,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1503,(R Z6430 u44 44),Z1503,Z1503⟩,⟨Z2694,(R (R Z7432 u85 85) u118 118),Z2694,Z2694⟩,Z3593⟩,⟨⟨Z671,Z5508,Z671,Z671⟩,⟨Z1821,Z6738,Z1821,Z1821⟩,⟨Z2965,(R (R Z7692 u44 44) u94 94),Z2965,Z2965⟩,Z3854⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5667,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2130 u106 106),(R Z6891 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3121,Z7841,Z3121,Z3121⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4977 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,(R Z6063 u70 70),Z1382,Z1382⟩,⟨(R u49 Z2518 49),Z7117,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3392⟩,⟨⟨Z455,Z5143,Z455,Z455⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6514 u44 44) u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2765 38),(R Z7576 u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3639⟩,⟨⟨(R Z720 u94 94),(R Z5535 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 Z1863 104),Z6808,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z3006,(R Z7729 u94 94),Z3006,Z3006⟩,Z3880⟩,⟨⟨Z1148,Z5729,Z1148,Z1148⟩,⟨(R Z2212 u44 44),(R (R Z6966 u44 44) u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3175,Z4812⟩⟩,⟨⟨⟨Z194,(R Z5004 u76 76),Z194,Z194⟩,⟨(R u20 Z1403 20),(R Z6110 u85 85),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2549 49),(R Z7158 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3451⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5177 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1659,Z6590,Z1659,Z1659⟩,⟨(R u127 Z2852 127),(R Z7626 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3688⟩,⟨⟨(R u79 Z748 79),Z5565,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1934 38),(R (R Z6837 u94 94) u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z3050 127),Z7755,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4135⟩,⟨⟨Z1256,(R Z5761 u106 106),Z1256,Z1256⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R (R Z6987 u44 44) u70 70) u94 94),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R Z3226 u94 94),Z4851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4907 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1298,(R Z5846 u106 106),Z1298,Z1298⟩,⟨Z2348,(R (R Z7028 u44 44) u70 70),Z2348,Z2348⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z343 79),(R Z5055 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6302 u85 85),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2635 113),(R (R Z7351 u94 94) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3543⟩,⟨⟨(R u15 Z622 15),Z5472,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1786,(R Z6719 u70 70),Z1786,Z1786⟩,⟨(R u49 Z2927 49),(R Z7673 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5616,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R Z6876 u44 44) u118 118),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨Z3109,(R Z7809 u44 44),Z3109,Z3109⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4961 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1337 u94 94),Z6018,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7096 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u1 Z420 1),Z5115,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1510,Z6454,Z1510,Z1510⟩,⟨(R Z2698 u84 84),(R Z7447 u85 85),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3604⟩,⟨⟨Z689,Z5518,Z689,Z689⟩,⟨(R (R Z1839 u40 40) u44 44),Z6745,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2978,(R Z7696 u94 94),Z2978,Z2978⟩,Z3860⟩,⟨⟨(R u20 Z979 20),(R Z5690 u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2141,(R (R Z6899 u70 70) u118 118),Z2141,Z2141⟩,⟨(R u63 Z3127 63),(R Z7847 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4757⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4981 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R Z6079 u70 70),Z1390,Z1390⟩,⟨(R u113 Z2527 113),(R (R Z7126 u94 94) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨Z475,Z5149,Z475,Z475⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6534,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,(R Z7584 u94 94),Z2806,Z2806⟩,Z3649⟩,⟨⟨(R u15 Z726 15),Z5540,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1879 38),(R Z6816 u118 118),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z3014 u106 106),Z7733,(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3884⟩,⟨⟨(R u88 Z1162 88),(R Z5733 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2224,(R (R Z6971 u70 70) u94 94),Z2224,Z2224⟩,Z3190,Z4818⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5010 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1407,Z6130,Z1407,Z1407⟩,⟨(R u113 Z2575 113),Z7162,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3456⟩,⟨⟨(R u15 Z531 15),(R Z5424 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6618,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2880 u40 40),(R Z7633 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3718⟩,⟨⟨(R u79 Z754 79),(R Z5571 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1944 38),(R Z6843 u44 44),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3062 127),(R Z7759 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4413⟩,⟨⟨Z1262,(R Z5769 u106 106),Z1262,Z1262⟩,⟨Z2318,(R (R Z6991 u70 70) u94 94),Z2318,Z2318⟩,(R u63 Z3232 63),Z4856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4911 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z5872,Z1307,Z1307⟩,⟨(R u38 Z2356 38),(R (R Z7032 u70 70) u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3265 63)⟩,⟨⟨Z353,(R Z5095 u106 106),Z353,Z353⟩,⟨Z1470,(R Z6338 u85 85),Z1470,Z1470⟩,⟨(R u20 Z2665 20),(R Z7360 u118 118),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3560⟩,⟨⟨(R u79 Z647 79),Z5487,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1799,(R Z6723 u70 70),Z1799,Z1799⟩,⟨(R u113 Z2943 113),(R Z7679 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3829⟩,⟨⟨Z917,Z5652,Z917,Z917⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6880,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3113,(R Z7815 u118 118),Z3113,Z3113⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4966 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1364,(R Z6031 u70 70),Z1364,Z1364⟩,⟨(R u112 Z2492 112),Z7104,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3318⟩,⟨⟨(R u65 Z437 65),Z5127,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1519,Z6470,Z1519,Z1519⟩,⟨(R u49 Z2707 49),(R (R Z7451 u85 85) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩,⟨⟨Z693,Z5522,Z693,Z693⟩,⟨(R u104 Z1850 104),(R Z6777 u118 118),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2987,(R (R Z7718 u44 44) u94 94),Z2987,Z2987⟩,Z3866⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z5709,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2145,(R (R Z6934 u70 70) u85 85),Z2145,Z2145⟩,⟨(R u127 Z3152 127),(R Z7852 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4799⟩⟩,⟨⟨⟨Z159,(R Z4989 u76 76),Z159,Z159⟩,⟨Z1395,(R Z6087 u70 70),Z1395,Z1395⟩,⟨(R u113 Z2532 113),Z7131,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3418⟩,⟨⟨Z484,Z5155,Z484,Z484⟩,⟨(R Z1627 u24 24),(R Z6551 u44 44),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2829,Z7588,Z2829,Z2829⟩,Z3660⟩,⟨⟨(R u15 Z732 15),Z5548,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),Z6825,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3018,Z7740,Z3018,Z3018⟩,Z4008⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5740,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2237 u111 111),(R Z6976 u70 70),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3197,Z4824⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z5016 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u20 Z1411 20),Z6154,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2595 49),(R Z7166 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3465⟩,⟨⟨(R u79 Z556 79),Z5430,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,(R Z6679 u44 44),Z1712,Z1712⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7641 u94 94) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3738⟩,⟨⟨(R u15 Z761 15),Z5584,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,Z6847,Z1977,Z1977⟩,⟨Z3093,Z7763,Z3093,Z3093⟩,Z4472⟩,⟨⟨Z1268,Z5776,Z1268,Z1268⟩,⟨Z2328,(R Z6997 u70 70),Z2328,Z2328⟩,(R u63 Z3237 63),(R Z4861 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4916 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1318,Z5958,Z1318,Z1318⟩,⟨(R u38 Z2366 38),Z7055,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5104,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6411,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2681,(R (R Z7390 u44 44) u118 118),Z2681,Z2681⟩,Z3575⟩,⟨⟨(R u79 Z658 79),(R Z5492 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1814,(R (R Z6729 u70 70) u118 118),Z1814,Z1814⟩,⟨(R u113 Z2953 113),(R Z7685 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3842⟩,⟨⟨Z962,Z5660,Z962,Z962⟩,⟨Z2089,(R Z6885 u70 70),Z2089,Z2089⟩,⟨Z3117,(R Z7836 u44 44),Z3117,Z3117⟩,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4971 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1371,(R Z6054 u70 70),Z1371,Z1371⟩,⟨(R u112 (R u104 Z2497 104) 112),Z7108,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3325⟩,⟨⟨(R u65 Z447 65),Z5137,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1553,(R Z6486 u118 118),Z1553,Z1553⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7486 u85 85) u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3620⟩,⟨⟨Z697,Z5530,Z697,Z697⟩,⟨(R u104 Z1856 104),(R (R Z6788 u44 44) u85 85),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2995,(R (R (R Z7725 u44 44) u94 94) u118 118),Z2995,Z2995⟩,Z3875⟩,⟨⟨(R Z1048 u22 22),Z5715,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2155,(R (R Z6945 u70 70) u85 85),Z2155,Z2155⟩,(R u127 Z3163 127),(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4995 u76 76) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1399 20),(R (R Z6095 u70 70) u118 118),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2543 49),(R Z7135 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3434⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5172 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1631 u24 24),(R Z6562 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2846 127),(R Z7595 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3682⟩,⟨⟨(R u79 Z743 79),Z5560,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1930 38),(R Z6833 u94 94),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z3037 63),Z7745,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5746,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u112 Z2273 112),(R (R Z6980 u70 70) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3203,Z4839⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5029 u76 76) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1421,Z6242,Z1421,Z1421⟩,⟨(R u49 Z2610 49),(R Z7170 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3517⟩,⟨⟨Z586,(R Z5447 u106 106),Z586,Z586⟩,⟨(R (R Z1760 u102 102) u106 106),Z6690,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u88 Z2903 88),(R Z7647 u44 44),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3763⟩,⟨⟨(R u79 Z786 79),(R Z5591 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2006 104),(R Z6858 u44 44),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3097 u44 44),Z7767,(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4532⟩,⟨⟨(R Z1286 u81 81),Z5786,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2338,(R Z7001 u70 70),Z2338,Z2338⟩,(R u127 Z3248 127),Z4866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4888 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1292,(R Z5840 u106 106),Z1292,Z1292⟩,⟨(R Z2344 u111 111),(R (R Z7014 u70 70) u118 118),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5040 u76 76) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1442 u84 84),(R Z6286 u118 118),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2632 113),(R Z7338 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3536⟩,⟨⟨(R Z591 u44 44),(R Z5466 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1770,(R Z6711 u118 118),Z1770,Z1770⟩,⟨(R u49 Z2920 49),(R Z7658 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3774⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5606,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2029 u111 111),Z6873,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3106,(R Z7794 u118 118),Z3106,Z3106⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4956 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1329 82),Z5991,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2384,(R Z7072 u85 85),Z2384,Z2384⟩,(R u127 Z3294 127)⟩,⟨⟨Z406,Z5112,Z406,Z406⟩,⟨Z1504,Z6438,Z1504,Z1504⟩,⟨(R Z2695 u84 84),(R (R (R Z7439 u44 44) u85 85) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3595⟩,⟨⟨Z679,Z5509,Z679,Z679⟩,⟨Z1822,Z6742,Z1822,Z1822⟩,⟨Z2971,(R Z7693 u94 94),Z2971,Z2971⟩,Z3855⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5669,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2131 u106 106),(R Z6893 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3122,(R (R Z7844 u44 44) u118 118),Z3122,Z3122⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4978 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1387,(R Z6067 u70 70),Z1387,Z1387⟩,⟨(R u49 Z2524 49),(R Z7118 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3393⟩,⟨⟨Z459,Z5145,Z459,Z459⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6515 u44 44) u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u38 Z2767 38),Z7577,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3641⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5536,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1868,Z6809,Z1868,Z1868⟩,⟨Z3009,(R (R Z7730 u94 94) u118 118),Z3009,Z3009⟩,Z3881⟩,⟨⟨(R Z1153 u24 24),Z5730,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2214 u44 44),(R Z6967 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3177,Z4813⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5005 u76 76) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1404,Z6118,Z1404,Z1404⟩,⟨(R u113 Z2569 113),Z7159,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3452⟩,⟨⟨Z512,Z5190,Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6594 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2855,(R Z7628 u118 118),Z2855,Z2855⟩,Z3708⟩,⟨⟨(R u79 Z749 79),(R Z5567 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1941 38),(R Z6838 u94 94),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3051 127),Z7756,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4148⟩,⟨⟨Z1257,Z5763,Z1257,Z1257⟩,⟨Z2295,(R (R Z6988 u70 70) u94 94),Z2295,Z2295⟩,(R (R Z3227 u94 94) u118 118),(R Z4852 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4908 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1300,(R Z5850 u106 106),Z1300,Z1300⟩,⟨(R u38 Z2353 38),(R (R (R Z7029 u44 44) u70 70) u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z344 79),(R Z5056 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z6307 u85 85) u94 94),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2636 113),(R Z7352 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3553⟩,⟨⟨(R u15 Z634 15),(R Z5481 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1788,(R (R Z6720 u70 70) u94 94),Z1788,Z1788⟩,⟨(R u49 Z2930 49),Z7674,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3826⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z5635 u106 106),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6877 u44 44),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨Z3110,(R (R Z7810 u44 44) u118 118),Z3110,Z3110⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4963 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R Z6022 u118 118),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7097,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u1 Z423 1),Z5116,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1512,Z6455,Z1512,Z1512⟩,⟨(R Z2699 u84 84),(R (R Z7448 u44 44) u85 85),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3613⟩,⟨⟨Z690,Z5519,Z690,Z690⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6746 u118 118),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2981,(R (R Z7700 u44 44) u94 94),Z2981,Z2981⟩,Z3861⟩,⟨⟨(R u20 Z980 20),(R Z5692 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2142,(R Z6900 u70 70),Z2142,Z2142⟩,⟨(R u63 Z3128 63),(R (R Z7848 u44 44) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4758⟩⟩,⟨⟨⟨Z139,(R (R Z4984 u76 76) u106 106),Z139,Z139⟩,⟨Z1392,(R (R Z6082 u44 44) u70 70),Z1392,Z1392⟩,⟨(R u113 Z2528 113),(R Z7127 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3399⟩,⟨⟨Z478,(R Z5150 u106 106),Z478,Z478⟩,⟨Z1606,Z6535,Z1606,Z1606⟩,⟨(R u63 Z2814 63),(R Z7585 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3651⟩,⟨⟨(R u15 Z727 15),Z5541,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1917,(R Z6818 u94 94),Z1917,Z1917⟩,⟨(R Z3015 u106 106),(R Z7736 u44 44),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3885⟩,⟨⟨(R u88 Z1165 88),(R Z5735 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2229,(R Z6972 u70 70),Z2229,Z2229⟩,Z3194,(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5011 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u20 Z1408 20),Z6138,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7163 u44 44),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3458⟩,⟨⟨(R u79 Z550 79),Z5426,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6626,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2881 u24 24),(R Z7634 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3719⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5574,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R u38 Z1945 38) u40 40),Z6844,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u127 Z3063 127),(R Z7760 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4415⟩,⟨⟨Z1264,(R Z5771 u106 106),Z1264,Z1264⟩,⟨Z2319,(R Z6992 u70 70),Z2319,Z2319⟩,(R u63 Z3233 63),Z4857⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4913 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1311,Z5915,Z1311,Z1311⟩,⟨(R u38 Z2357 38),(R Z7033 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z374 u24 24),Z5101,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1471,(R Z6346 u85 85),Z1471,Z1471⟩,⟨(R u20 Z2666 20),Z7361,(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3561⟩,⟨⟨(R u79 Z648 79),(R Z5488 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1800,(R (R Z6726 u44 44) u70 70),Z1800,Z1800⟩,⟨(R u113 Z2946 113),(R (R Z7680 u44 44) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3830⟩,⟨⟨(R u20 Z922 20),Z5653,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6881 u118 118),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3114,(R Z7817 u118 118),Z3114,Z3114⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4967 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1366,(R Z6038 u70 70),Z1366,Z1366⟩,⟨(R u112 Z2493 112),(R Z7105 u118 118),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3319⟩,⟨⟨(R u65 Z440 65),Z5128,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1521 u22 22),(R Z6474 u44 44),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2719 49),(R Z7452 u85 85),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3617⟩,⟨⟨Z694,Z5524,Z694,Z694⟩,⟨(R u104 Z1851 104),(R (R Z6782 u85 85) u94 94),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2989,(R Z7722 u94 94),Z2989,Z2989⟩,Z3868⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z5710 u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2146,(R (R (R Z6935 u70 70) u85 85) u94 94),Z2146,Z2146⟩,(R u127 Z3153 127),Z4800⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4990 u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1396 20),(R Z6090 u70 70),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2534 113),(R Z7132 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3420⟩,⟨⟨Z491,Z5156,Z491,Z491⟩,⟨(R Z1628 u24 24),Z6555,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2834 127),(R Z7592 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3672⟩,⟨⟨(R u15 Z735 15),Z5549,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),(R Z6827 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3024 63),Z7742,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4012⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5742,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2238 u111 111),(R (R Z6977 u44 44) u70 70),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3198,Z4825⟩⟩,⟨⟨⟨(R u38 Z265 38),(R Z5018 u76 76),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u20 Z1412 20),(R Z6162 u118 118),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2597 49),Z7167,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3467⟩,⟨⟨(R u79 Z557 79),Z5431,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z1723 38),(R (R Z6682 u44 44) u118 118),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7642 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3739⟩,⟨⟨(R u15 Z763 15),Z5585,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2001 u40 40),(R Z6851 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3094 u44 44),(R Z7764 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4516⟩,⟨⟨(R Z1282 u81 81),Z5778,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2329,(R Z6998 u70 70),Z2329,Z2329⟩,(R u63 Z3238 63),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4918 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1322 82),Z5978,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2367,(R Z7057 u94 94),Z2367,Z2367⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5105,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1496 u94 94),Z6414,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2684,(R Z7395 u118 118),Z2684,Z2684⟩,Z3578⟩,⟨⟨(R u79 Z659 79),(R Z5493 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1815,(R Z6730 u70 70),Z1815,Z1815⟩,⟨(R u113 Z2955 113),(R Z7688 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩,⟨⟨Z963,Z5661,Z963,Z963⟩,⟨Z2090,(R Z6888 u70 70),Z2090,Z2090⟩,⟨Z3118,Z7837,Z3118,Z3118⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4972 u76 76) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1375,(R (R Z6058 u70 70) u94 94),Z1375,Z1375⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z7113 u44 44),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3327⟩,⟨⟨(R u65 Z449 65),Z5138,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6490,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2756 38),(R (R Z7488 u85 85) u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3632⟩,⟨⟨Z704,Z5531,Z704,Z704⟩,⟨(R u104 Z1857 104),(R Z6790 u85 85),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2998,(R (R Z7726 u44 44) u94 94),Z2998,Z2998⟩,Z3877⟩,⟨⟨Z1129,Z5716,Z1129,Z1129⟩,⟨Z2156,(R Z6959 u70 70),Z2156,Z2156⟩,(R u127 Z3164 127),Z4807⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5000 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1400,(R Z6098 u70 70),Z1400,Z1400⟩,⟨(R u49 Z2544 49),Z7136,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3436⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5173 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u88 Z1649 88),(R Z6563 u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2847 127),Z7602,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3683⟩,⟨⟨(R u79 Z744 79),Z5561,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1931 38),(R (R Z6834 u44 44) u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3042,(R Z7746 u118 118),Z3042,Z3042⟩,(R Z4084 u76 76)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5750,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u112 Z2274 112),(R (R Z6982 u70 70) u94 94),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3209,(R Z4842 u106 106)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5034 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1424,Z6246,Z1424,Z1424⟩,⟨(R u113 Z2621 113),Z7171,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3521⟩,⟨⟨(R Z587 u44 44),Z5453,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1761 u102 102),(R Z6695 u118 118),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7648,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3765⟩,⟨⟨(R u79 Z787 79),Z5597,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2007 104),(R Z6861 u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3099,(R Z7768 u118 118),Z3099,Z3099⟩,Z4536⟩,⟨⟨(R Z1287 u81 81),Z5787,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2339,(R Z7006 u70 70),Z2339,Z2339⟩,(R u127 Z3249 127),Z4867⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22595 ok22595)
