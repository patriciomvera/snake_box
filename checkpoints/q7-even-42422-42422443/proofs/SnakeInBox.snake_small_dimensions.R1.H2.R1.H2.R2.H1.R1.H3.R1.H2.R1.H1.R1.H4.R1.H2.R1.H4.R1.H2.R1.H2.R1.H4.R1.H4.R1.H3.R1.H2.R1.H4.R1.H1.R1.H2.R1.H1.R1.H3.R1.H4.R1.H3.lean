import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s10508 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12470512451469747699730) (lf 837748699420786704) (lf 891816085010481172)) (node (lf 1269787) (lf 15503777959) (lf 1116992771199664182) (lf 111057654333508)) (node (lf 1433745) (lf 66528305946681) (lf 122609640030276) (lf 1433745)) (node (lf 47834057990151) (lf 3457325) (lf 101162049536008) (lf 47834057990151))) (node (node (lf 42333143965709) (lf 1108007568553951382) (lf 702645109585575960) (lf 846767994779959334)) (node (lf 120958896832669) (lf 1917132) (lf 119855089664072) (lf 120958896832669)) (node (lf 93696104730989123407855638) (lf 1130536563082215610) (lf 1004423677276291154) (lf 93696104730989123407855638)) (node (lf 57729796874309) (lf 3162439) (lf 108858631045128) (lf 57729796874309))) (node (node (lf 44531361882121) (lf 1810525) (lf 9150548914451132366872) (lf 828760193877082162)) (node (lf 2214830105) (lf 13577380161132323209296) (lf 14965997576) (lf 2214830105)) (node (lf 16711622809) (lf 8658067577) (lf 120952453169160) (lf 16711622809)) (node (lf 128657491853515) (lf 3490145) (lf 846767993437601804) (lf 128657491853515))) (node (node (lf 1253401) (lf 843877) (lf 1080949679992668188) (lf 101162049798200)) (node (lf 15436464295) (lf 1675405039932162148) (lf 14965932052) (lf 15436464295)) (node (lf 516143) (lf 3375377) (lf 846770192460890120) (lf 516143)) (node (lf 8781650092016033906830) (lf 3187075) (lf 6979977228) (lf 8781650092016033906830)))) (node (node (node (lf 1677860873) (lf 16376365266) (lf 918813493921644560) (lf 1098981670956531732)) (node (lf 12550643867) (lf 7584161865) (lf 102262903472186) (lf 6980042820)) (node (lf 11289920813158002606098) (lf 1153058410315284664) (lf 1004418178912763974) (lf 11289920813158002606098)) (node (lf 14362984647) (lf 3162419) (lf 103359462211592) (lf 14362984647))) (node (node (lf 9887797121270329483274) (lf 5973401625) (lf 1116976278525018136) (lf 91264834371622)) (node (lf 10551816850932691550222) (lf 7584211023) (lf 8855401038958056620110) (lf 10551816850932691550222)) (node (lf 1107986675685179542) (lf 1056879) (lf 122610311299164) (lf 1107986675685179542)) (node (lf 57729259970569) (lf 3359055) (lf 6980042760) (lf 57729259970569))) (node (node (lf 10738606222) (lf 8389369933) (lf 85766739165212) (lf 1098976173398458418)) (node (lf 270361) (lf 7852679219) (lf 122607492284428) (lf 270361)) (node (lf 1126003273486450858) (lf 1056889) (lf 93461307097096) (lf 1126003273486450858)) (node (lf 44535388921869) (lf 3211625) (lf 846774590507466764) (lf 44535388921869))) (node (node (lf 31337759285257) (lf 1990887) (lf 95662343831596) (lf 103359462277180)) (node (lf 7046750217) (lf 2023543) (lf 1004418176765280294) (lf 7046750217)) (node (lf 140750106329248) (lf 3178773) (lf 93464394285064) (lf 140750106329248)) (node (lf 7583965263) (lf 3506557) (lf 1098969576328445972) (lf 7583965263)))) (node (node (node (lf 9740205143287027277830) (lf 48934106587207) (lf 1080943082922901520) (lf 1098989367538040852)) (node (lf 33537050976269) (lf 1958123) (lf 963883575726948424) (lf 111057654382666)) (node (lf 1515699) (lf 140754200461496) (lf 1099000917913403462) (lf 1515699)) (node (lf 44535120453701) (lf 3473723) (lf 1098981670956531720) (lf 44535120453701))) (node (node (lf 5301739535) (lf 8120901657) (lf 9150422813661565763608) (lf 828755795830571050)) (node (lf 1826977) (lf 16175194343) (lf 14965997631) (lf 1826977)) (node (lf 66524279136281) (lf 2105595) (lf 93461307031560) (lf 66524279136281)) (node (lf 57730333745161) (lf 3359067) (lf 93461307097100) (lf 57730333745161))) (node (node (lf 151734215417874) (lf 14832738461) (lf 981870486713892892) (lf 846777890921480248)) (node (lf 10805780625) (lf 16846332147) (lf 122610311200780) (lf 10805780625)) (node (lf 68723570860077) (lf 2105585) (lf 5905743880) (lf 68723570860077)) (node (lf 14832738507) (lf 3482023) (lf 103358656905228) (lf 14832738507))) (node (node (lf 84626873552489231146975240) (lf 7047258181) (lf 113254932742188) (lf 1098981670956695612)) (node (lf 15704899755) (lf 16712130775) (lf 1004423674591936554) (lf 15704899755)) (node (lf 680003) (lf 3424537) (lf 97861098684424) (lf 680003)) (node (lf 44535388905489) (lf 79169669324816) (lf 93465468026900) (lf 44535388905489)))) (node (node (node (lf 15944059559947) (lf 12618104419557713690646) (lf 7896134284241535614992) (lf 134148204068884)) (node (lf 85837127663781805736280076) (lf 15772246187) (lf 113258019799112) (lf 85837127663781805736280076)) (node (lf 2007225) (lf 16846315707) (lf 14965997648) (lf 2007225)) (node (lf 44535120453641) (lf 3195205) (lf 6979878920) (lf 44535120453641))) (node (node (lf 11745239183) (lf 121510733439179) (lf 981868287690866712) (lf 93465468239914)) (node (lf 1237135) (lf 16040714415) (lf 122607894986760) (lf 1237135)) (node (lf 136901614297241) (lf 2056439) (lf 4563501064) (lf 136901614297241)) (node (lf 120410416455883) (lf 3375457) (lf 5905743884) (lf 120410416455883))) (node (node (lf 5838921751) (lf 1827023) (lf 837755297430192156) (lf 101160439021624)) (node (lf 417827) (lf 16309182643) (lf 122606955347988) (lf 417827)) (node (lf 12685107357) (lf 3285391) (lf 846767993437601800) (lf 12685107357)) (node (lf 12322920481182758518798) (lf 3277173) (lf 108856349327372) (lf 12322920481182758518798))) (node (node (lf 10738671766) (lf 6912794663) (lf 119855089664044) (lf 1098981670956892220)) (node (lf 11142328850567594852366) (lf 16577781943) (lf 122607895248952) (lf 11142328850567594852366)) (node (lf 1459221259950268482) (lf 3473695) (lf 1098976173398310920) (lf 1459221259950268482)) (node (lf 5436416017) (lf 684626313029550096) (lf 101160975794196) (lf 5436416017))))) (node (node (node (node (lf 2617319431) (lf 14698602707) (lf 79169669398544) (lf 909830483788398612)) (node (lf 3959660571) (lf 1108016365720617126) (lf 918836583665827898) (lf 5906235460)) (node (lf 1974447) (lf 66527500640313) (lf 14965997636) (lf 1974447)) (node (lf 98531217821735768226848834) (lf 3506477) (lf 103358656905224) (lf 98531217821735768226848834))) (node (node (lf 42334217707533) (lf 1108007568553853078) (lf 9150287705672744402968) (lf 846767995316830246)) (node (lf 221207) (lf 1966284) (lf 1117024657037197384) (lf 221207)) (node (lf 93696104730989123407757334) (lf 14020102025499227619420) (lf 122609640210514) (lf 93696104730989123407757334)) (node (lf 44535120437257) (lf 3211591) (lf 5906235400) (lf 44535120437257))) (node (node (lf 10035389081661512728588) (lf 8389369947) (lf 783712100156801052) (lf 828760194950823986)) (node (lf 2214830097) (lf 1657395039200673872) (lf 122610311200776) (lf 2214830097)) (node (lf 33539064487979) (lf 8658067569) (lf 6979420168) (lf 33539064487979)) (node (lf 128657491869899) (lf 3514795) (lf 91264028819468) (lf 128657491869899))) (node (node (lf 13745439023113) (lf 942183) (lf 1116978477548503068) (lf 1098979471933505592)) (node (lf 15436529831) (lf 1675407238955417700) (lf 14966128660) (lf 15436529831)) (node (lf 1548473) (lf 3457297) (lf 93463052107784) (lf 1548473)) (node (lf 5436465229) (lf 3375485) (lf 6980042764) (lf 5436465229)))) (node (node (node (lf 40133852274697) (lf 1802450) (lf 927820693310603280) (lf 5369266196)) (node (lf 14698373275) (lf 8121032777) (lf 927853678659469384) (lf 134148204068932)) (node (lf 11289920815357025861650) (lf 1153058410315284664) (lf 122608834773062) (lf 11289920815357025861650)) (node (lf 15436726471) (lf 3309875) (lf 103359999082504) (lf 15436726471))) (node (node (lf 9887797121271134789642) (lf 66526426882121) (lf 783709902878392344) (lf 909818389563260966)) (node (lf 1319067) (lf 7584210991) (lf 9150666037728258162766) (lf 1319067)) (node (lf 1515577) (lf 1007727) (lf 134155384815720) (lf 1515577)) (node (lf 57730333810761) (lf 3490127) (lf 134148203937800) (lf 57730333810761))) (node (node (lf 3422724115) (lf 8389369885) (lf 918820090991181852) (lf 1098976173398556722)) (node (lf 270353) (lf 7986896979) (lf 122607894986764) (lf 270353)) (node (lf 1126003273486385306) (lf 1056881) (lf 103358119706632) (lf 1126003273486385306)) (node (lf 42336231399437) (lf 3285391) (lf 1098976173398310924) (lf 42336231399437))) (node (node (lf 48929945329673) (lf 1990891) (lf 100060390408236) (lf 103361072889916)) (node (lf 7046897673) (lf 8121147479) (lf 122606687289382) (lf 7046897673)) (node (lf 565315) (lf 3277077) (lf 93465468026888) (lf 565315)) (node (lf 5436465169) (lf 3539325) (lf 828755793682972692) (lf 5436465169)))) (node (node (node (lf 2885787659) (lf 48934106488855) (lf 1116971880478736400) (lf 6979977236)) (node (lf 51129237020685) (lf 2056427) (lf 981897974504865864) (lf 6980042832)) (node (lf 1548467) (lf 2056315) (lf 122609103208522) (lf 1548467)) (node (lf 57729259987013) (lf 3350935) (lf 108856349327368) (lf 57729259987013))) (node (node (lf 5301723147) (lf 12765561280206010400794) (lf 918817891968155672) (lf 828755796904312874)) (node (lf 1269911) (lf 16175194319) (lf 14965374984) (lf 1269911)) (node (lf 8120639513) (lf 2105591) (lf 97859890413576) (lf 8120639513)) (node (lf 1663051) (lf 3391835) (lf 97859890479116) (lf 1663051))) (node (node (lf 151734483853330) (lf 121510666272924) (lf 1080949679992438812) (lf 846777891995222072)) (node (lf 1319065) (lf 16443662547) (lf 14966128652) (lf 1319065)) (node (lf 68723570860061) (lf 3162371) (lf 120952453234696) (lf 68723570860061)) (node (lf 14765629642) (lf 3506545) (lf 103359462211596) (lf 14765629642))) (node (node (lf 84628054252200188107210760) (lf 7852564549) (lf 131948912115756) (lf 103361073053756)) (node (lf 33538124898317) (lf 16712130743) (lf 1004411580500721714) (lf 33538124898317)) (node (lf 11953940561512800755778) (lf 3522845) (lf 97861903990792) (lf 11953940561512800755778)) (node (lf 7583965261) (lf 83567715835928) (lf 1098971775351734292) (lf 7583965261)))) (node (node (node (lf 42332338626571) (lf 135804116164807) (lf 8043708236831480463376) (lf 6789167522324991524902)) (node (lf 103364831715482) (lf 16175161549) (lf 1080981565829988424) (lf 103364831715482)) (node (lf 2007229) (lf 16846250203) (lf 122610311200848) (lf 2007229)) (node (lf 57730333745223) (lf 3260741) (lf 134148203773960) (lf 57730333745223))) (node (node (lf 13892722831) (lf 138003542139091) (lf 1080947480969412632) (lf 891806191687614506)) (node (lf 1826967) (lf 1657395039200723048) (lf 14965833736) (lf 1826967)) (node (lf 1515673) (lf 2023663) (lf 108856348868616) (lf 1515673)) (node (lf 129207314784459) (lf 3408225) (lf 6979485708) (lf 129207314784459))) (node (node (lf 12282175639) (lf 6241853521) (lf 918820090991411228) (lf 101160975892536)) (node (lf 3691372583) (lf 2007157) (lf 14965833748) (lf 3691372583)) (node (lf 1548445) (lf 3326217) (lf 91265370996744) (lf 1548445)) (node (lf 1071978770998051014) (lf 3309941) (lf 6979878924) (lf 1071978770998051014))) (node (node (lf 101165808427158) (lf 16040911015) (lf 1117024657037197356) (lf 108857020432452)) (node (lf 11745452199) (lf 16577650871) (lf 122608163520572) (lf 11745452199)) (node (lf 1630279) (lf 3490079) (lf 846777889042399240) (lf 1630279)) (node (lf 62127843385361) (lf 9150269686876188377104) (lf 101162049536020) (lf 62127843385361))))) (node (node (node (node (lf 4764803079) (lf 133055538446547) (lf 819734301850910736) (lf 103359462211604)) (node (lf 6107144219) (lf 66528037642313) (lf 927843783054786618) (lf 6979977284)) (node (lf 1974417) (lf 113643749955258445145505848) (lf 122610311200836) (lf 1974417)) (node (lf 98531217785703672605851654) (lf 3457327) (lf 891816085010481160) (lf 98531217785703672605851654))) (node (node (lf 42334217805837) (lf 5973401673) (lf 83567715909656) (lf 8117414160427787976742)) (node (lf 188431) (lf 1957999) (lf 131949717749832) (lf 188431)) (node (lf 135802102669479) (lf 114852675792889672658288700) (lf 122610311200856) (lf 135802102669479)) (node (lf 57730333745221) (lf 3162443) (lf 6979977224) (lf 57730333745221))) (node (node (lf 10035389081661512728584) (lf 6241869853) (lf 819740897712635932) (lf 9002857882564526833714)) (node (lf 270365) (lf 1974511) (lf 14966128648) (lf 270365)) (node (lf 94905178124558541550600218) (lf 1056893) (lf 134148203315208) (lf 94905178124558541550600218)) (node (lf 1679437) (lf 3162467) (lf 91264834125836) (lf 1679437))) (node (node (lf 48929945346069) (lf 106994141370981130044981282) (lf 85770229055516) (lf 1098979471933636664)) (node (lf 3825524745) (lf 16712114419) (lf 1004400584578973734) (lf 3825524745)) (node (lf 2105533) (lf 3490065) (lf 891806189405683720) (lf 2105533)) (node (lf 5436465225) (lf 3391869) (lf 765703198936973332) (lf 5436465225)))) (node (node (node (lf 4899086345) (lf 1999058) (lf 963849490866438160) (lf 6979878932)) (node (lf 1286173) (lf 108807751488355205487820872) (lf 1117004865827602504) (lf 108858631127110)) (node (lf 16308986035) (lf 136905708437688) (lf 1004423676470984774) (lf 16308986035)) (node (lf 15436792007) (lf 3424567) (lf 990895278289027080) (lf 15436792007))) (node (node (lf 1171471) (lf 8120901705) (lf 819738699897421848) (lf 91266445148198)) (node (lf 1319063) (lf 7449731119) (lf 14965792776) (lf 1319063)) (node (lf 3825655833) (lf 974959) (lf 1342275592) (lf 3825655833)) (node (lf 48933703852041) (lf 3162451) (lf 134148204068872) (lf 48933703852041))) (node (node (lf 5570207763) (lf 68725718491165) (lf 927827290380140572) (lf 97863514914866)) (node (lf 10805813393) (lf 8255332435) (lf 14965833740) (lf 10805813393)) (node (lf 1548349) (lf 17249018097) (lf 4563566600) (lf 1548349)) (node (lf 51132458688525) (lf 3441009) (lf 101160975794188) (lf 51132458688525))) (node (node (lf 48932092846101) (lf 16242262246) (lf 102259413696556) (lf 891816087292264508)) (node (lf 162734700691464) (lf 8121147447) (lf 1004423674323501094) (lf 162734700691464)) (node (lf 581699) (lf 3293461) (lf 1098971775351734280) (lf 581699)) (node (lf 62127843434513) (lf 3359103) (lf 846770192460890132) (lf 62127843434513)))) (node (node (node (lf 5033271307) (lf 47834326425623) (lf 79173159288848) (lf 134148203872276)) (node (lf 51131384569877) (lf 1925323) (lf 1080977167783411784) (lf 134148204068944)) (node (lf 2007219) (lf 8389615707) (lf 1004423676739420234) (lf 2007219)) (node (lf 40136939708425) (lf 3547567) (lf 5369266184) (lf 40136939708425))) (node (node (lf 5301723143) (lf 12765696388745191374874) (lf 927825091357114392) (lf 891806189405896746)) (node (lf 1269903) (lf 16040943823) (lf 14965440520) (lf 1269903)) (node (lf 1515703) (lf 2105583) (lf 101158827950088) (lf 1515703)) (node (lf 50033081278475) (lf 3490139) (lf 101158828015628) (lf 50033081278475))) (node (node (lf 151734483877909) (lf 1827035) (lf 1116978477548273692) (lf 9002857885863061717048)) (node (lf 1319057) (lf 16577880275) (lf 134155384815628) (lf 1319057)) (node (lf 68723570745373) (lf 3187075) (lf 6979485704) (lf 68723570745373)) (node (lf 44535523139655) (lf 3539313) (lf 103361072824332) (lf 44535523139655))) (node (node (lf 84628054252200188107194376) (lf 7047274567) (lf 136347495497772) (lf 1098981670956761148)) (node (lf 1351112876580225036) (lf 16577880247) (lf 1004423675128807474) (lf 1351112876580225036)) (node (lf 1459208065542299714) (lf 3359007) (lf 97862440861704) (lf 1459208065542299714)) (node (lf 5436448785) (lf 85766403620892) (lf 97861903990804) (lf 5436448785)))) (node (node (node (lf 24740957888523) (lf 118211661586583) (lf 8855364976076177129488) (lf 6936804525309719674918)) (node (lf 120957017759898) (lf 1966314) (lf 1117010363385823304) (lf 120957017759898)) (node (lf 134153036562610) (lf 16846250171) (lf 14966128720) (lf 134153036562610)) (node (lf 57729259986953) (lf 3293509) (lf 108857020432392) (lf 57729259986953))) (node (node (lf 13892968591) (lf 9224371956933029675210) (lf 1116976278525247512) (lf 93465468338218)) (node (lf 1826959) (lf 1657386792662138960) (lf 122608834625544) (lf 1826959)) (node (lf 2039993) (lf 2023647) (lf 5368807432) (lf 2039993)) (node (lf 129207314800843) (lf 3440993) (lf 134148203380748) (lf 129207314800843))) (node (node (lf 14429659287) (lf 1585337443753263136) (lf 927827290380369948) (lf 101162049634360)) (node (lf 56628540137479) (lf 68727597867123) (lf 122608834625556) (lf 56628540137479)) (node (lf 516155) (lf 3293453) (lf 801734195516096520) (lf 516155)) (node (lf 1071978770998050958) (lf 3424633) (lf 108858631045132) (lf 1071978770998050958))) (node (node (lf 12349284502) (lf 16577781959) (lf 819750794525327406) (lf 108857557303364)) (node (lf 11745419407) (lf 66528306077785) (lf 122608163684412) (lf 11745419407)) (node (lf 47834058006599) (lf 3522847) (lf 101159633616904) (lf 47834058006599)) (node (lf 7583965201) (lf 702640709660016656) (lf 1098979471933243412) (lf 7583965201))))) (node (node (node (node (lf 4765048839) (lf 16443482323) (lf 837748700360425488) (lf 103361072824340)) (node (lf 6107389979) (lf 8121098345) (lf 1080966172667084858) (lf 134148203872324)) (node (lf 16107552912) (lf 140754200477940) (lf 14966128708) (lf 16107552912)) (node (lf 127008023109831) (lf 3506479) (lf 909830483788398600) (lf 127008023109831))) (node (node (lf 9887797112474236461066) (lf 8120901719) (lf 1080947480969183256) (lf 909818389160558630)) (node (lf 516119) (lf 7584211051) (lf 136347764326472) (lf 516119)) (node (lf 1107986675685277846) (lf 14020102025499227422780) (lf 14966128728) (lf 1107986675685277846)) (node (lf 48933166948361) (lf 3195211) (lf 134148203872264) (lf 48933166948361))) (node (node (lf 10035389081661512712200) (lf 68725718605853) (lf 837755296490553372) (lf 97863514751026)) (node (lf 2214797329) (lf 2105585) (lf 14965440524) (lf 2214797329)) (node (lf 846779546229620890) (lf 8658034801) (lf 91262015406088) (lf 846779546229620890)) (node (lf 44535388921925) (lf 3309923) (lf 91266444738572) (lf 44535388921925))) (node (node (lf 18143619751945) (lf 1925351) (lf 8855364982673246896156) (lf 891816085010546748)) (node (lf 7046897703) (lf 2040053) (lf 122606687125542) (lf 7046897703)) (node (lf 1515681) (lf 3522833) (lf 93463857414152) (lf 1515681)) (node (lf 62127843434569) (lf 3416479) (lf 846767993437601812) (lf 62127843434569)))) (node (node (node (lf 4899151881) (lf 1999068) (lf 981863889644355600) (lf 134148203773972)) (node (lf 15944730714125) (lf 7181262891) (lf 112158508154952) (lf 108858631192646)) (node (lf 133053390700723) (lf 140754200477880) (lf 122608834904134) (lf 133053390700723)) (node (lf 126458200178887) (lf 3359035) (lf 103361072824328) (lf 126458200178887))) (node (node (lf 3154255887) (lf 5973286937) (lf 837753098406936600) (lf 9002812842170206535722)) (node (lf 1319055) (lf 16175194347) (lf 122609640030271) (lf 1319055)) (node (lf 8120639543) (lf 14093889000144529899582) (lf 91262015340552) (lf 8120639543)) (node (lf 57729796874249) (lf 3424599) (lf 91262015406092) (lf 57729796874249))) (node (node (lf 1243008891927830546) (lf 14832853197) (lf 963856087935975452) (lf 1098976173398753330)) (node (lf 1319069) (lf 16577896691) (lf 14965997580) (lf 1319069)) (node (lf 33539064438813) (lf 2105593) (lf 5368872968) (lf 33539064438813)) (node (lf 44535388872717) (lf 3457393) (lf 101162049536012) (lf 44535388872717))) (node (node (lf 48932092846089) (lf 7852597349) (lf 112155286896684) (lf 103361072988220)) (node (lf 32438747504683) (lf 7986667575) (lf 1099000915765919782) (lf 32438747504683)) (node (lf 614467) (lf 3326229) (lf 846774590507466760) (lf 614467)) (node (lf 5436448841) (lf 3383707) (lf 93463857414164) (lf 5436448841)))) (node (node (node (lf 5033517067) (lf 12618104419557713788950) (lf 7600977371862391160848) (lf 6980042772)) (node (lf 51131384569869) (lf 1925291) (lf 1117005965339246664) (lf 134148204068952)) (node (lf 1548473) (lf 8389615675) (lf 122609103339594) (lf 1548473)) (node (lf 57729796874311) (lf 3178821) (lf 5906137096) (lf 57729796874311))) (node (node (lf 5301985295) (lf 12765696388745191309338) (lf 963853888912949272) (lf 93463857627178)) (node (lf 1826971) (lf 16040911055) (lf 122606686879752) (lf 1826971)) (node (lf 16711622839) (lf 2105567) (lf 103358119641096) (lf 16711622839)) (node (lf 99740291179273090748661770) (lf 3318163) (lf 103358119706636) (lf 99740291179273090748661770))) (node (node (lf 3691192343) (lf 1827031) (lf 85770228826140) (lf 909828284765208632)) (node (lf 319523) (lf 16846315731) (lf 122606686879764) (lf 319523)) (node (lf 1548475) (lf 3219847) (lf 134148203380744) (lf 1548475)) (node (lf 12322920481182758551566) (lf 3178869) (lf 1098981670956531724) (lf 12322920481182758551566))) (node (node (lf 101165808427158) (lf 7047274535) (lf 8322089004) (lf 990895279094595644)) (node (lf 164930771066892) (lf 16577781975) (lf 122607492726834) (lf 164930771066892)) (node (lf 1459221259681833026) (lf 3408159) (lf 97863514603528) (lf 1459221259681833026)) (node (lf 7583965257) (lf 684626311150501904) (lf 846777889042399252) (lf 7583965257)))) (node (node (node (lf 24740957921293) (lf 1108007568553951430) (lf 702645107706527768) (lf 828753596807315494)) (node (lf 120958896808090) (lf 16108044492) (lf 1117012562409111624) (lf 120958896808090)) (node (lf 1499191) (lf 16846119099) (lf 122609640079442) (lf 1499191)) (node (lf 48933703852101) (lf 3342661) (lf 108857557303304) (lf 48933703852101))) (node (node (lf 44531361898505) (lf 9224371956382669815962) (lf 83571205799960) (lf 93465468403754)) (node (lf 999887088542466190) (lf 1657395039200723024) (lf 122609640030216) (lf 999887088542466190)) (node (lf 16711622809) (lf 1153058960071049438) (lf 5905678344) (lf 16711622809)) (node (lf 1053962173398221003) (lf 3473761) (lf 828753594659684364) (lf 1053962173398221003))) (node (node (lf 14429905047) (lf 1585337443484827680) (lf 981870486714122268) (lf 909828285167910968)) (node (lf 12215238823) (lf 68727597867109) (lf 122609103093780) (lf 12215238823)) (node (lf 516151) (lf 3326221) (lf 828755793682972680) (lf 516151)) (node (lf 1071978770998018190) (lf 3449251) (lf 111057654333452) (lf 1071978770998018190))) (node (node (lf 12349341849) (lf 16577781927) (lf 918829986596061230) (lf 108858631045188)) (node (lf 1071952929991475342) (lf 66528306077753) (lf 122608834625604) (lf 1071952929991475342)) (node (lf 47833655336967) (lf 3424553) (lf 101160975794184) (lf 47833655336967)) (node (lf 1728595) (lf 702640711539064848) (lf 103358656905236) (lf 1728595))))))
set_option maxRecDepth 524288 in
private def p10508 : Prog := (q (q (ReplayFast.packedGroup 6 0x6dc14a81c2800f075400343a187be00aa1b5c1a902e50da60d281a10a310d661ef8172836f00d426f801506b2136c13881cb032605cc1cb8355074213840ea8007036e135c14784d901f703ec1564359806a137412c8257031e135c07484b4863f095c12c827704ea135c0c784dc85a707ac01880cb063e011213cc25704b209dc13a825b89ce063c27f41cd808214620c2c25704b213ac0c7850a82ff095c12c84ef031e14420bac4ed031e14320b7c297053900d6293803509c601ac26240d985a60812003c00704f2061201ac03509a5024e1ac839a806b1174283825b0a2e103429481cd002a05bc1f4825704aa0f6429186a709ee138c06c804b0126013c1b4836b00020e6c0ba803502fe143a1ecc3d9081b0fa41038523081a149a22ec52b04ae0954271845d09221a9c27b850700960142248c52b09c61174291804d0a0e0146028817888bb096c28b81c90a390a6612a82590532070a12dc45d03a2096a206c2110a1e00d612b8259031100ce01980350001096e12d851c87df095c12a86a680a301441cf40f9817602c403d4037806e03e212dc25b0a510fa61f4851d04b2095c1f7840d03d612421f4c10507d10c4618882c087d3095c12c851d07d212a40f2849a87d3095c12c81e903ee124212dc25b0a4d0eb626784d307d209c40bb839b075a12ac26a849d09960b8408884c88957134c24e81190995127607584b288bb095412c81bf852a06fa1f4c1a90965089e1f4822708b9125e1a6830e872702ac1c9405186de014224ac29505410e8e1d181b688f3099c1504467802600a2230c14308d90b8613782c905c10d761ae802a85c30bf4170410f85b2043a1b6c2c900961184084838b00fe0db41eb85fd00a11186096812f00a215041704441875a0b8220cc41903fa07a42054419882207ac24a43ef83f2079420c40758192002c0fc807487ab0d14121825c849b055407783d4813309340a9809887cb0f940fb81e9092d0fa60fb81e508cd089e0f48460843f08b41188227043e10da112c22507d10fb61f68479048a115a1f6c24304961142112c22f044901ce064807287d30f9c24e8231086d0f9e113822908790896116822508810f9625181e509550d8615c8353807a077a156c29701e1078e0f181f503de102a021c2ad00850196065804506c20d8c1a983bf00ca097a110c2030441088e02f8222872b01741114327868a0e5203bc0a50089016e02d80768133020c18b832701310f8601483df86be0e7a1ecc1ff04150de60218363077e0f620a2c08302a60512156c36306f101d612f86a300e903e615680f887b3092c1a2825c87ab020c0a2c31702890f2e1e582be87a3032c005822f00e7097c3518072863f1a6412f423f863e08fa1b9c2ef00b208620ebc2a903ad0c9e193837307d50e4e05a8048846f0c5411b432987260fa2161c289057b0b0c19482bc83af00c40eb43cf85820f2e188825e872b0e5412e43c3862e0c9a1dbc25d06230c441e9436786ce011211ac31504690ed61e283ba873b0c54193437b873a0dea1cac3bb078a0c9a1b3c36707a90806139869e82c300c402240f982c203e20c1c16d0305048e0af8122836f05bc0db410b81b2042a0b8c171040106160b6818486eb0e541ba4367872a0d9a054c3c301510eae1e183aa87270f0c1da436587860d921afc39306bd0d6e1c9835a86bb0edc1ae43c787a20f3a1c2c3d107090e061e88380875f0f7c1d743c587ce0f92197c3ef065d0d4e1f7835287630fbc1d843a987de0ea21d6c3cb07b109961f0826480030f84000437d87c20eb2197c3ed065d09961e2826486f70f1c13240a986f602a21bcc37901510dd61be80a886a70dd4054400186a600020a2c15d02891a9e16c820482f305ac0bc423d84aa08f20edc25903b5077e12c81de8447095c111422184ae088210fc257043d08fe12a823e8d4b0ee412e46a3877a0dc61ef83708d430f240bb437f87be0dfa1c6c3df07191a7e170817707b70e741ed455380961a6a2a0c36d07b5063e140818e82ef05ac0bb4373872a0dca218c2b1055e09b21eec3df07b9025e2c785430122155204ac4310a82025404b852c8a83154c04885408863152c29b80930b19108e2118431029e10a234ec07f072d1a6e0b58051079205da347c43d0012104a2acc5590a8e0244297427b84fe09ec19f410981b2042233ec40908b6007c23745b98b721a240ce867c8b7306a40ca868e87f7108c1fd801f085116d62dc806f00d616d22dcc5cd00d216e2304c1a904e205da2f5c55f0bd601ac31840b3815602cc03c439d876e0e721b6c3b706d917f609982e087930e7c1b7c39306dd09a6133826906410f0614080e287130da403fc3e1071100ee01d804880fb01f4056807e8243057c09041dd84b200f40ee4333852a0a7a188c3c30781028612a831f067d027e04f80ab0141014e0258052861b0c44199830c82e705ac0b9435986b20f6417143b385f6017c093417984e605e21b5c3cb06d50dde05483b307ce0dda1d3c3a70c1204642fb43a78236045c2fe431d863a05220eec2b903b9078612c82b903c10e9612c81dc87430f841d2435586aa0e821d1c3a3074d0d5e1ab83c887470d5c1d14047819207d4004825d008e1a661df836387a20d8a1f1c02f00890e3e1c783ef07c5167e0c981a9034a167a0bac16b02e9) (q (ReplayFast.packedGroup 6 0x1ac2104003800602ec0588079066e0cf418382570449000e01a8271022e070c12c825502f2000c0df81b709fa130428980910352072c00a8173073e0d7c0e68026860f0464183420b834a0da20bcc24104ae095410540bf844a02fa098c225098101460758034809705e41cb807f00960b240cb827302f201441cd813108810da628181b109750d9e07f8106800b01040024191868a064202cc2ef00b1093e163824e86730a6c13642d7803e0de215dc2ab010d0a0607782bb0499077618f81dd0501021e12480868477031c0058367051906fe0e881be840b0b5c11d820483c70bc424b409d81920272084c10903c508f611e820e81eb03d41c08390866309cc1b642df85be160c0ce866a85bf06540c9858e82ef09cc0bb42dd835218ea0dac2df05ba06d2055c147029202ac198816884b7096c1dd43338112051a187c33906620c2a092c12501c50afe06582be85cb054c1e142378566076a0f0c03d03c1021e0f982be80bb021c11b404380ba010a0a2c15302890a461488293067d06060c081d1041d0b0619d8335061d0a660e7817284cb07441994239847e0b0202ac6a100a908ce119800d001e0fda119c4030012109206ec119022a0eca010c021080500ce1a78238800301fc06b82c90096099400080dd006506061078181041903f607e80e082eb057c02b8374813b08bc12f404d809a19640e48656809b073c1194029839e05cc1ef8026803b05fc18f805e8007130c28d84d1008202c405e8049016e02740db8003009a00d40ba850502d60a640c18397073e0d7c01483f107fe007400042998a36073c268417585ca1412014c02908ce005427882990a2900161f081728007095c12c8003000a05d2172c36900690136026804b09ea0fbc290423f85ca09b211cc14101a605a20ddc1bb0471070614a81c08117022c11f434d85660e92127c2c5067d07ae1a682c083c7093c0f181eb09150dbe31a8639033a158a010c02300410a06140818a86d71054004843e86b700242104357801210ba16ac2d705aa0cfa168c43300121022167c2d1059e0cfa05fc4f9017d0d561a7813d04550b0617883068457056c034417d845605f2105c20b041d0a361a3828c82fb0aa41a3828505820f341e983af075605f2191c29305390bee0ad813b00d1017e17d805e863f0a0407040db88d6036c23442bf86960edc15f4019803211ca184c54301ce14ba175c57b0c3a03a432942d98a76064c2a142cd8c3e1984074857e84d718340d18554842f085c2b1856b0342159a10bc217035e09aa165c2cb0b1e160c0d0858885970b2c0d781a90cd10b2e33581a30cdd0aee1c88385006d0a3614282c084f306542ee426b834618e2131c34b0795066e0cd82ba84c301ac2fb4253885208bc23a40b9815a02e402441e584620792110c22104a508ce0e5865e828b08cc0a2425b878a0c8a127c1e30212102211ec24f04c1086610c81a50362160a10cc66b034e163a0ecc5a30d0606a4349417d85d605f40ec82188473093c11e4233871e0f0a111c2910539027e128809e818b0adc062421f85b20832039c34500e500860108448842f18f40d4863680b3016410b4215866a0cec1834137826e0c22094c1f70251084e02b807284230d2c12f4129850a04a20ecc0a503b108262dc8208825308b41a583ce80bf017c09442098b52167c2cb4207845e08c425141ef849e080c10441e5845a10920dac37b02f1066e1ee83cc83330b24100410b8592012c0854197809600ca03ac22f00e906460fc83d0830b05ac304418384e20daa0c0c239038105fe17d822282e305c420781eb092505b60b6841882e307e40f2841a82db07e40fb81e5083904260f781f903ca105a06cc17101b205b40ce810881b305c406c8595032e16620b8c17f02da05c4084417f81b2164a0b8c16d035e19ea084c1090d0905b60d181a9032a1a32084c1af033219fa06cc0d90b4a064c2ce40d9834206442d040c5856a09b203dc03103da0aa40ec4069819e05a2027c2e70619010e09f807a80670b240844011802206da00cc1e908e1004613180110032081c292806b0985006600880b1017601e40c2825b033609c40bb839906ae0e5c1be8355006601ac25f804d003100ce2608069023213e200cc0c902f605fc19e821f00d608a414684bf095a060c0b882a903d20d2c16582cd065e1a92008c0b1017601e40c2825b033609c40bb839f06b60dbc1cb825704aa096421b8439086a0fcc13180d90022013428f82e707cd00460c0816d009e00cc00080c5010a06d410884b10982147c008821503d6006402142118426084425783770465036612a825701b1098e12b82550482082e06c820a84b706140cd80bb04ae02c412a8503036e12ec03c806b086e10e41088501040e10fc1218504831f09ac14e4185830a09c412d418584b60eb40d481b7031e0614035869a84b7095c12c825a831f0134025826307b20b640c7427584ce0a72131c25704aa013410283d884c30814106418f84ae09640c7417f84ea09dc0c2827504ee0c7c0bf827905fa098413181a50d3d0c7e13a827704ae095418f80d907b10c7e130826304f2069418f804d0d3605dc1cb837d045205c20c7c4f3031e13921ecc25704b213a40c78508875b095c12c84bd031e12da0e1c3ad0999066e0cd81930a0506de263825504b2) (ReplayFast.packedGroup 6 0xcac15381cd05b609bc03e8455006602dc20f8445008e00240968057003601c41098123024200041eb82e0821f092408d810f07fa032c0a6832706560afa087c079083e032408284530202043a08dc1f303ea114c08ac10507f9044e18a834500f200cc1fe814d01960c941da83d4821f0aec221402b86b200aa086c1c103b503fe209801f08c503c6081816e819b11240fb8452813703341c9809a81cf19bc31080e90b110096098802501e60672072c31d01c901be0378577034215c2037c1af0346191a027c04f00de11940a88458809f013c23b403d83ca0a2c01e409384e6024a072c10d04d9038e339858b01d2188a070c34504bd03762ea853701d2170203fc07f03bd034614c81cf074101fe0df807e819f05ac0da40c583f608ea05fc58d0c4a03a433b4085850e021205cc0cf0bad02b605680b90342068c2d640af8c16184c0d4854e815702d4057809a80bf017c05580bf034a06c42ca40bf81561a140d385a48173166c0d7868a816312940f4849880db06e4062806d04d102b634a86870352169a03cc0b901a201e2055c1ad033e06ac2cc4085868e066c0dd407f8d0207242ed407d850e0af2013c3610782009a037c14f02aa1222036c0b5028d015606582d6804703cc23340218cfa008c010404f8892054c236404b841a0874036403d851211ea01ac0d306a205a200ec07d009e00d4025801d00aa01fc03780850b5208cc080803c810b0a240f2407f8afe198432d81a903c901be213813308f5012e0278035020a007408182330afe015401ec31f041210940998474806b013c0e3801d80de007401a804b0546071403f811b022600f407585970aa216ac198857480ff0a8c0e2857f0cc2196c0c1811b0226038c1cb86630bf2190408f807e809701bc07d8035032e070c07585e30ce603cc31f403d8d12185c34b804b0c99009e15c803c803b01bc1638103003a038406f8267004e021409380ad02d2046c0ca4085822a0652037c03500a9017e0ec805f0b5206842cb405f835e068c3444055859a01542d480e70ab5015616680eb01ca18b201ec03d01fd00d60278055006a0894081801c809b08c421f4035809e0154082822500de017c01a83510456056404283fa806b013c037822500aa03c416282c7006a02ac0c780f305d6046c0c0820d009a080c16381050456055c33e820505ee0ce2055c103055901be09b830901d603942e3406d841a07b4107405580de0b9c06e806f02360a8c04f806f0236045402a82e702de02ac03680850846086421e4085825e08b4216406f80de021408e80b100be075c15140b1841e0214058817f04ca0772058c30d0449021603780e3023a0834087816f0646088c0a580b507260d9a037c30d00de02fc02a830d02ca08941068085043602c2042c30d010905661178231025a1202042c225053a0364042842d025e10f2042c231010902fe02f822480df0c340898157017e083418682250406059403740e384ea038a05fc3b3044901be0718269036d01b6037806d0416064a02ac055040e02fc07882e7042a194c10f85ce80ab081c05f80f1061a10f410a81590bf6199432e85cf012209cc02a4207817e046c08980f1061a081c10ac43b050e10f2103c5fb0cba19940088642831f18cc2af80e90c3504de2e7853501d216fa05fc193026e064c10a8231045e046c0c782a3053a08f4042c2a3017e083c106825103fe118c10384a7010a127a10ac2150619037606e8224843f05bc0798632842b046c09bc16f026d082e2a480f30a9504de2f580f3026d007600e80de81e303c40d881a70cb903c62c081a50af900e601c80f080d30d4403441978a7e162c079856880ff01fc0cb40078bda179c30080070c0506fe0e781be840b0a6c190800283db086c11041e7820a0a8a0f2c475050e11ca0efc6850d22072c2f04149829217140e5862a83af087c11e40c5818a077a002c1a3000905f60f3817c821b0c6408640bf863602fa0eac1ed03ad060614a8180829318a431381c90b8504360868148832b065410741cd868a096c12e413f827e013a0e3c1e504a505ce158817281f303e423282450941070e32885cd01e618c20dfc1c70bbd066617b8282802f16442c181990add001e147801703aa0e8c0034195840a08320bcc2950749049e0bc8126832706540c941bb868e0c1201ac03500a301441064173855e05ca05bc34f016d06760ce82d9035209e20dbc02701c506762ec85db033a14e20cac5b50a5a01b429f41938b6a14d20bcc2f905ea09b20b9c23f042902c6058829c82b305640b98679060219ca0b9c2ff060619d2012c36f004a0b742b24025832606542b54023804a008c1ff413185be04c433341598caa194c17e8650824b09fc09241378af6098432841318cda06a42c240f98496090c22f40cf8b22010433840bf840606ea042c0850686055412380bd873a0ca411a4005839e001205dc053079205da05bc2f3026d0226067808902b2026a001c003049d02c6001829080a3000c16a403580060b3a013c00304f50056001833e802309cc2a94003800600440138015017a02ec19b8257016202dc19e830b017d009e0288011002a000c19b8257067a0c2c0984015800603e2008c0350006004407480e70971000e0db8035017602c405b8079022e070c04d800309f6140c25d80910416))) (q (ReplayFast.packedGroup 6 0x2ac00782a3054211e41a6829303160424001812501b2005403f80e90291004608b809f0019003e00681170135003602f800f022e002400c800b02220464082802f0042013c2e885d70b9217541388011059202ec100806100ce006c1a0800d01320b4200cc019001e046416282c700a1006602f8019001e045c0048111023200940278147016a083c0e8834c804b003c00c8339022e00240888119004a061c11e4025867208dc03681d10372000c07c827f017d006602f800f020a009409d8233003205541b54025804a003c19c81050536045c0048111023200a413e818903d6083c10681ef048207fc0018321028e0204059868f01ce038c0268171068202f2014c025001e0ce42188119033208f2012c00f004704d408180de803f024c0bb400f800e044408b80090066002c08c8107027a04d409d80270466007c0078024803f04ac006815d0032053c041801f07f210442098405081601ac17682a90109007e00f80c3017217442e480f70ba600441c1803f00c602a200cc35b07fd002e09e800a801b0d5c203400b822e008c04d8023011a045c004800d0232002c00c854b0aaa14b42a6854f0a9209bc01540198046023408b8009001a04640058029003216ec30686130be209cc015c1cf002603cc0154019822e0024088800d004602340148333005a00642fa85ef01e6118200cc11700120034011808d00520104074841308060a1c079841102060062014c5b70bda17fc3038605002609c402080288047044408b8009001a001c09a813b0062008c1198033009e16dc303860501fe01041438410806709d407240238a96155429680230a9100c608180df0062152c2a3852d0a9203cc06d4031846600c401985bb01e617c2019c03301d216ba019c0f301d21792018c60701d2179a003c1670076001a016c5b30b62050c016402f88f20392016c40702760d5a006c0af04d602bc0d7800c804703cc01e401b85c60f6c0c240198bca04d406f400783ce0354024810504ea062c06c80fd005a058c04d8393038a006c0808079022204f409a8147053a013c017829501ce03740e98007048202c4113801907ca0d0404780310046121a018c0c105ca05141f580ef02ea11f2017c425085610d421f8421050210ba011c1e90909006e14b803901aa012200ac2a303ce006c081847f002a122c20480cb06a2008c0178037070e0d941f182fb05a100be23780ef0112120a011c409006211bc22d8055091d0056159801b08de079c2048015020611fc017848f00aa116c15080ab02f1006e247801b03ce005401982d106aa11bc22d802102aa14da00dc1e7002a123400d803500d210cc1688021026614d200dc1e702120acc00d84950749006e0f3810908f20acc00a801b031a0464055804a803704340ed81bd054100560f3815709060a8c247846f029a040c23f80ef02b6116c01080f50499003e13a818a801b15540d0854c801716f430c85570c2a0104005860f03060e7c1af800f074e0024006400f81d6155a006c0230be5002e307800b038a072c14f82950c21002e2ab81050c32185407580e9035e17a407d85bd074e17cc02080f30805001600e864f022e19142bc85cb0c9209c4004862f01e6004c002864a801303c415640018012107c000813f08a90006224801b045a002420f807907fa032c22b80e1077e0d8c0008009083e01e41fe8443005e011400684488003000408184528003000422a8009083e01e41fe80cb04220efc1e3807c8003002420f807907fa032c10883b9001e11140af83bd075e115c00a82e905e2113c02c837303fe05ec0008447062e010a000c009083e01e4000844b07520ff4005831508a2022c0d981b903aa1132005c34b00160cbc15582a908860d4c226401588ae002420f834f028201e41fe80cb04220ee40078445077a0ebc00580150626010c050845107da044c16d830e8087002420f807908ae000422580d302be0ec41a584470086113c1778373065e05ec15582a9088611340f081b3037211441f6805c801f002420f813901a6016a004c44908ae0d14004845303ee02741df83c70585002608283fd0012003c00d845708920d140c8804700e9003e02b8455001e113c09581e2801f006c08283fd08ae0d14064822904be0efc1b180090206003a02bc01b020a0ff422b83450462032412f83bf06c60024099807700e5011e05280a3014e0192007c3e30885002e0238455089208b400584530566113408283fd008e11542248349001a0b4a005c01b008e115422482a506760a341e983ab001e0ff4005841f021e05f4038807a8017003c1fe801b008e11541528449051a0f4c1b2800b018e03140b0802f00ad003e00d804708aa0a94224828d079a0a1403c841f06fe003c09980ec808f0b040238141083d01c6227817b0729011e02380cd08a6021c1fe80b7056a0adc22a833500e208e422740b7810e02da066c04702e61152023c231019a114c15980470899033606482a5019901c61148070821f11341598453054a032c066c129089102de1fe844d089208bc00582d3068a115a043c10508a60d2c1528449019a0274144831080e3032415281fd04c5015e22182b90899011e08283fd06920024169401b889203340fc81148003043c1fe8249068a046c065825d077e0f1c1de838d06e20fd404382bd065a) (q (ReplayFast.packedGroup 3 0x2b40378143021610041c581f106b90016079801308da050c00285770ae209bc06840178a7214cc2a18545034202ea00ac563042e15b405d855c801f0b2c00740118232044408b800b00060024003813d026a00440838027012e00f400a816d0b11005604881550a7214f4299854503420b2400f40118232044408b800b000600240038023012e156406b82770022024429c853d0a6614c42a281a1028605dc34e810a8023025404685910b06162429b856f0596073c01082c903a216442c185610596005c2c3801f051e033a007c5910b0602ec2b7400d8ae6169c2c485670286014c1c4810a8007045c0068011092a) (ReplayFast.packedGroup 1 0x1d0006002c08b8111023200240038011001a003c00a8017002603cc0008333000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10508 : (runProg 5 (evenMask 217) (s10508,get4 s10508 0) p10508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h20 h48 h82 h84 h86 h88 h96 h104 h106 h108 h116 h118 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u100 := (R (R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108) u116 116)
  have good : Claims4 f s10508 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z2107 u42 42),(R Z4787 u86 86),(R Z7119 u74 74)⟩,⟨Z618,(R u113 Z2636 113),(R Z5615 u100 100),(R (R Z7745 u98 98) u116 116)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z3087,(R Z6548 u98 98),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z1783,Z3531,(R (R Z6826 u68 68) u116 116),Z1783⟩⟩,⟨⟨Z262,(R Z2238 u108 108),(R Z4911 u100 100),(R Z7346 u104 104)⟩,⟨(R (R Z723 u70 70) u74 74),(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126),(R (R Z5782 u100 100) u126 126),(R (R Z723 u70 70) u74 74)⟩,⟨Z1364,(R Z3175 u126 126),Z6660,Z1364⟩,⟨Z1830,Z3642,(R (R Z6853 u68 68) u116 116),Z1830⟩⟩,⟨⟨Z366,Z2348,Z5045,(R Z7573 u108 108)⟩,⟨(R u15 Z759 15),(R Z2884 u24 24),(R (R Z6012 u68 68) u108 108),(R u15 Z759 15)⟩,⟨(R u96 Z1439 96),(R u63 Z3265 63),(R (R Z6727 u68 68) u70 70),(R u96 Z1439 96)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3762,(R Z6921 u70 70),(R (R Z1922 u69 69) u97 97)⟩⟩,⟨⟨Z565,(R u49 Z2509 49),(R Z5154 u100 100),(R (R Z7679 u108 108) u116 116)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z2989 u26 26) u42 42),(R (R Z6144 u74 74) u104 104),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3392,(R Z6782 u68 68),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2029,Z3866,(R (R (R Z7019 u70 70) u104 104) u116 116),Z2029⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z4859 u100 100),(R Z7127 u74 74)⟩,⟨(R u79 Z647 79),(R u20 Z2666 20),(R (R Z5671 u100 100) u126 126),(R (R (R Z7760 u98 98) u108 108) u116 116)⟩,⟨(R Z1259 u26 26),(R Z3119 u116 116),Z6580,(R Z1259 u26 26)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3553,(R (R Z6832 u68 68) u104 104),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R Z270 u2 2),(R u48 Z2249 48),(R Z4950 u86 86),(R (R Z7355 u98 98) u104 104)⟩,⟨(R (R u15 Z741 15) u47 47),(R u63 Z2814 63),Z5825,(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1392 u95 95),(R u63 Z3234 63),(R Z6692 u116 116),(R Z1392 u95 95)⟩,⟨Z1834,Z3680,(R (R (R Z6875 u68 68) u108 108) u116 116),Z1834⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R u48 Z2362 48),(R (R Z5078 u86 86) u100 100),(R Z7596 u98 98)⟩,⟨(R u48 (R u15 Z765 15) 48),(R u49 Z2921 49),(R Z6052 u70 70),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1495 u95 95),(R u63 (R u48 Z3270 48) 63),(R (R Z6733 u68 68) u74 74),(R Z1495 u95 95)⟩,⟨Z1928,Z3794,(R Z6960 u70 70),Z1928⟩⟩,⟨⟨Z579,(R u113 Z2531 113),(R (R Z5317 u86 86) u100 100),(R (R Z7690 u98 98) u104 104)⟩,⟨(R u20 Z980 20),Z3018,Z6272,(R u20 Z980 20)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z3412,(R (R Z6788 u68 68) u108 108),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u48 Z2038 48),Z3878,(R Z7067 u74 74),(R u48 Z2038 48)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z2191,(R Z4865 u100 100),(R Z7151 u74 74)⟩,⟨Z688,(R u118 (R u113 Z2727 113) 118),(R Z5762 u100 100),(R (R Z7800 u104 104) u116 116)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z3123 u108 108) u116 116),Z6600,(R u90 (R u82 Z1316 82) 90)⟩,⟨Z1819,Z3594,(R Z6838 u68 68),Z1819⟩⟩,⟨⟨(R u15 Z309 15),(R u48 Z2261 48),Z5000,(R Z7429 u108 108)⟩,⟨(R u79 Z746 79),(R u127 Z2837 127),(R Z5934 u108 108),(R u79 Z746 79)⟩,⟨Z1404,(R u127 Z3248 127),(R (R Z6716 u68 68) u70 70),Z1404⟩,⟨Z1838,Z3733,(R (R Z6886 u70 70) u74 74),Z1838⟩⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),(R u106 Z2392 106),(R Z5083 u86 86),(R Z7638 u108 108)⟩,⟨(R u79 Z789 79),(R u113 Z2943 113),(R Z6088 u70 70),(R u79 Z789 79)⟩,⟨Z1509,(R u127 (R u96 Z3299 96) 127),(R (R (R Z6743 u68 68) u74 74) u108 108),Z1509⟩,⟨(R u118 Z1958 118),Z3830,(R (R Z6982 u70 70) u98 98),(R u118 Z1958 118)⟩⟩,⟨⟨Z586,(R u49 Z2544 49),(R (R Z5374 u86 86) u100 100),(R Z7717 u104 104)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u127 Z3050 127),Z6336,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3434,(R (R Z6808 u68 68) u98 98),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2043,(R Z4009 u100 100),(R (R Z7079 u74 74) u116 116),Z2043⟩⟩⟩,⟨⟨⟨Z249,(R Z2214 u47 47),Z4877,(R (R Z7171 u74 74) u116 116)⟩,⟨Z695,(R u113 Z2745 113),(R (R Z5767 u100 100) u126 126),Z695⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u127 Z3163 127),(R (R Z6636 u104 104) u108 108),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z1825,Z3633,(R (R (R Z6845 u68 68) u98 98) u116 116),Z1825⟩⟩,⟨⟨(R u79 Z334 79),Z2326,(R Z5016 u100 100),(R (R Z7450 u98 98) u116 116)⟩,⟨(R u79 Z751 79),(R u127 Z2852 127),(R Z5984 u68 68),(R u79 Z751 79)⟩,⟨Z1430,(R u127 Z3253 127),(R (R (R Z6721 u68 68) u70 70) u98 98),Z1430⟩,⟨Z1899,Z3758,(R (R (R Z6896 u70 70) u74 74) u108 108),Z1899⟩⟩,⟨⟨(R u15 Z531 15),(R u127 (R u79 Z2447 79) 127),(R Z5128 u100 100),(R (R Z7645 u98 98) u104 104)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2958 113),(R Z6112 u74 74),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u96 Z1529 96),Z3324,(R Z6768 u68 68),(R u96 Z1529 96)⟩,⟨(R Z2002 u47 47),Z3847,(R (R Z6992 u70 70) u98 98),(R Z2002 u47 47)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R u49 Z2610 49),(R (R Z5411 u86 86) u126 126),(R Z7731 u116 116)⟩,⟨(R Z1153 u24 24),(R u127 Z3062 127),(R Z6476 u108 108),(R Z1153 u24 24)⟩,⟨(R (R Z1737 u2 2) u42 42),Z3464,(R Z6817 u68 68),(R (R Z1737 u2 2) u42 42)⟩,⟨(R u48 Z2048 48),(R Z4741 u100 100),(R (R Z7113 u74 74) u108 108),(R u48 Z2048 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u106 Z2110 106),(R (R Z4789 u86 86) u100 100),(R Z7120 u74 74)⟩,⟨(R u15 Z621 15),(R Z2645 u116 116),(R Z5663 u100 100),(R (R (R Z7749 u98 98) u104 104) u108 108)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z3091,(R (R Z6552 u98 98) u108 108),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z1786,Z3533,(R (R Z6829 u68 68) u98 98),Z1786⟩⟩,⟨⟨Z263,(R Z2240 u108 108),Z4919,(R Z7348 u108 108)⟩,⟨(R u15 Z731 15),(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126),(R Z5786 u100 100),(R u15 Z731 15)⟩,⟨Z1366,(R Z3198 u54 54),(R Z6664 u116 116),Z1366⟩,⟨Z1831,Z3644,(R (R (R Z6864 u68 68) u104 104) u108 108),Z1831⟩⟩,⟨⟨(R Z377 u24 24),(R u48 Z2351 48),(R Z5073 u86 86),(R Z7575 u116 116)⟩,⟨(R u15 Z760 15),(R (R Z2885 u24 24) u54 54),(R Z6016 u68 68),(R u15 Z760 15)⟩,⟨Z1452,(R u63 Z3266 63),(R (R (R Z6728 u68 68) u70 70) u116 116),Z1452⟩,⟨(R (R Z1923 u69 69) u97 97),Z3763,(R (R Z6922 u70 70) u98 98),(R (R Z1923 u69 69) u97 97)⟩⟩,⟨⟨Z567,(R u49 Z2515 49),(R Z5155 u100 100),(R Z7681 u108 108)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z2990 u26 26) u42 42),(R (R Z6160 u74 74) u116 116),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z3395,(R (R Z6783 u68 68) u98 98),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u48 Z2032 48),Z3873,(R (R (R Z7028 u70 70) u108 108) u116 116),(R u48 Z2032 48)⟩⟩⟩,⟨⟨⟨Z159,(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R Z4860 u100 100),(R (R (R Z7130 u74 74) u98 98) u104 104)⟩,⟨(R u79 Z660 79),(R u20 Z2667 20),(R Z5753 u100 100),(R (R Z7767 u98 98) u116 116)⟩,⟨(R Z1260 u26 26),(R Z3120 u108 108),(R Z6584 u108 108),(R Z1260 u26 26)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z3560,(R (R Z6834 u68 68) u108 108),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R Z272 u2 2),Z2250,(R Z4956 u100 100),(R Z7370 u104 104)⟩,⟨(R u79 Z742 79),(R u63 Z2815 63),Z5835,(R u79 Z742 79)⟩,⟨Z1394,(R u63 Z3238 63),(R Z6708 u116 116),Z1394⟩,⟨Z1835,Z3686,(R (R Z6877 u68 68) u108 108),Z1835⟩⟩,⟨⟨(R u1 Z414 1),(R u48 Z2364 48),(R Z5079 u86 86),(R Z7617 u104 104)⟩,⟨(R u48 (R u15 Z767 15) 48),(R u49 Z2926 49),(R Z6056 u70 70),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1497 u95 95),(R u63 (R u48 Z3272 48) 63),(R (R Z6737 u68 68) u74 74),(R Z1497 u95 95)⟩,⟨Z1931,Z3823,(R Z6970 u70 70),Z1931⟩⟩,⟨⟨Z580,(R u113 Z2534 113),(R (R Z5342 u86 86) u100 100),(R (R Z7694 u98 98) u116 116)⟩,⟨(R u20 Z990 20),(R u63 Z3024 63),(R Z6276 u108 108),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3417,(R (R Z6790 u68 68) u116 116),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2039 48),Z3879,(R Z7070 u74 74),(R u48 Z2039 48)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z2198,(R Z4866 u100 100),(R (R (R Z7155 u74 74) u104 104) u116 116)⟩,⟨Z689,(R u118 (R u113 Z2731 113) 118),(R Z5763 u100 100),(R (R (R Z7824 u104 104) u108 108) u116 116)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3124,(R Z6612 u108 108),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z1821,Z3613,(R (R Z6839 u68 68) u98 98),Z1821⟩⟩,⟨⟨(R u15 Z315 15),(R Z2317 u47 47),(R Z5012 u100 100),(R Z7431 u116 116)⟩,⟨(R u79 Z747 79),(R u127 Z2840 127),(R (R Z5956 u68 68) u70 70),(R u79 Z747 79)⟩,⟨(R u20 Z1414 20),(R u127 Z3249 127),(R (R Z6718 u68 68) u70 70),(R u20 Z1414 20)⟩,⟨Z1871,Z3735,(R (R Z6888 u70 70) u74 74),Z1871⟩⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),(R (R Z2398 u112 112) u126 126),(R Z5085 u86 86),(R Z7640 u116 116)⟩,⟨(R u96 (R u79 Z790 79) 96),(R u113 Z2946 113),(R (R Z6092 u70 70) u116 116),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1510,Z3317,(R (R Z6744 u68 68) u74 74),Z1510⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z3831,(R (R Z6985 u70 70) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩⟩,⟨⟨Z590,(R u49 Z2549 49),(R (R Z5379 u86 86) u100 100),(R (R Z7724 u108 108) u116 116)⟩,⟨Z1084,(R u127 Z3051 127),Z6416,Z1084⟩,⟨(R Z1733 u42 42),Z3458,(R (R Z6811 u68 68) u104 104),(R Z1733 u42 42)⟩,⟨(R u48 Z2044 48),(R Z4081 u100 100),(R Z7081 u74 74),(R u48 Z2044 48)⟩⟩⟩,⟨⟨⟨Z251,Z2229,Z4878,Z7295⟩,⟨(R (R Z718 u70 70) u74 74),(R u118 Z2782 118),(R Z5776 u100 100),(R (R Z718 u70 70) u74 74)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u127 Z3164 127),(R Z6640 u104 104),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z1826,Z3637,(R (R Z6847 u68 68) u98 98),Z1826⟩⟩,⟨⟨(R u79 Z335 79),Z2327,(R Z5018 u100 100),(R Z7458 u116 116)⟩,⟨(R u79 Z753 79),(R (R Z2881 u24 24) u54 54),(R (R Z5992 u68 68) u98 98),(R u79 Z753 79)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R u127 Z3257 127),(R (R Z6722 u68 68) u70 70),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z1905,Z3759,(R (R (R Z6898 u70 70) u74 74) u116 116),Z1905⟩⟩,⟨⟨(R u79 Z544 79),(R u48 Z2465 48),(R Z5148 u100 100),(R (R Z7647 u98 98) u108 108)⟩,⟨(R u20 Z922 20),Z2965,(R (R Z6132 u74 74) u98 98),(R u20 Z922 20)⟩,⟨(R u96 (R u90 Z1538 90) 96),Z3359,(R (R Z6774 u68 68) u108 108),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R Z2024 u104 104),Z3848,(R (R (R Z6998 u70 70) u98 98) u116 116),(R Z2024 u104 104)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R u113 Z2633 113),(R Z5415 u86 86),(R (R Z7734 u98 98) u104 104)⟩,⟨(R u88 Z1156 88),(R u127 Z3063 127),(R Z6496 u98 98),(R u88 Z1156 88)⟩,⟨Z1765,Z3465,(R Z6818 u68 68),Z1765⟩,⟨Z2049,Z4749,(R (R Z7115 u74 74) u116 116),Z2049⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z2135 u73 73) u97 97),(R Z4828 u100 100),(R (R Z7121 u74 74) u104 104)⟩,⟨(R u15 Z622 15),Z2664,(R Z5664 u100 100),(R (R (R Z7751 u98 98) u104 104) u116 116)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z3096,(R Z6556 u98 98),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z1788,Z3540,(R Z6830 u68 68),Z1788⟩⟩,⟨⟨Z267,(R u48 Z2247 48),(R (R Z4942 u86 86) u100 100),Z7349⟩,⟨(R u15 Z735 15),Z2806,(R (R Z5787 u100 100) u126 126),(R u15 Z735 15)⟩,⟨Z1376,Z3200,(R Z6676 u108 108),Z1376⟩,⟨Z1832,Z3661,(R (R (R Z6866 u68 68) u104 104) u116 116),Z1832⟩⟩,⟨⟨(R Z378 u24 24),(R u48 Z2352 48),(R Z5075 u86 86),Z7587⟩,⟨(R u48 (R u15 Z762 15) 48),(R u118 (R u88 Z2889 88) 118),(R (R Z6020 u68 68) u116 116),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1471,(R u63 (R u48 Z3267 48) 63),(R (R Z6730 u68 68) u70 70),Z1471⟩,⟨Z1924,Z3765,(R (R Z6925 u70 70) u104 104),Z1924⟩⟩,⟨⟨Z569,(R u49 Z2524 49),(R (R Z5156 u100 100) u126 126),(R Z7686 u116 116)⟩,⟨(R u20 Z978 20),(R u106 Z2994 106),Z6244,(R u20 Z978 20)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z3397,(R Z6784 u68 68),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u48 Z2035 48),Z3874,(R Z7053 u74 74),(R u48 Z2035 48)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R Z4862 u100 100),(R (R (R Z7134 u74 74) u98 98) u116 116)⟩,⟨Z671,Z2668,(R Z5759 u100 100),(R (R Z7779 u104 104) u116 116)⟩,⟨(R u90 Z1268 90),(R (R Z3121 u108 108) u116 116),Z6588,(R u90 Z1268 90)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3575,(R Z6835 u68 68),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩⟩,⟨⟨Z300,(R u48 Z2259 48),(R Z4981 u100 100),(R (R Z7389 u108 108) u116 116)⟩,⟨(R u79 Z743 79),(R u63 Z2826 63),(R Z5874 u68 68),(R u79 Z743 79)⟩,⟨(R u20 Z1402 20),(R u63 Z3241 63),(R (R (R Z6713 u68 68) u70 70) u74 74),(R u20 Z1402 20)⟩,⟨Z1836,Z3697,(R (R Z6882 u68 68) u116 116),Z1836⟩⟩,⟨⟨(R u1 Z415 1),Z2368,(R Z5080 u86 86),(R (R Z7624 u108 108) u116 116)⟩,⟨(R u79 Z786 79),(R u49 Z2929 49),(R (R Z6064 u70 70) u98 98),(R u79 Z786 79)⟩,⟨Z1500,(R u127 Z3295 127),(R (R (R Z6738 u68 68) u74 74) u98 98),Z1500⟩,⟨Z1933,Z3828,(R (R Z6977 u70 70) u108 108),Z1933⟩⟩,⟨⟨Z581,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R Z5353 u86 86) u100 100),(R Z7702 u116 116)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R u63 Z3025 63),Z6280,(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3418,(R Z6792 u68 68),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2040,Z3880,(R Z7071 u74 74),Z2040⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z2204,(R (R Z4867 u100 100) u126 126),(R (R Z7157 u74 74) u104 104)⟩,⟨Z690,(R u118 (R u113 Z2732 113) 118),(R Z5765 u100 100),(R (R Z7831 u104 104) u116 116)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u63 Z3127 63),Z6616,(R u90 (R u82 Z1323 82) 90)⟩,⟨Z1822,Z3620,(R (R (R Z6841 u68 68) u98 98) u104 104),Z1822⟩⟩,⟨⟨(R u15 Z318 15),(R Z2318 u47 47),(R Z5013 u100 100),(R Z7444 u98 98)⟩,⟨(R u79 Z748 79),(R u127 Z2846 127),(R (R Z5960 u68 68) u74 74),(R u79 Z748 79)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R u127 Z3250 127),(R (R Z6719 u68 68) u70 70),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z1886,Z3739,(R (R Z6889 u70 70) u74 74),Z1886⟩⟩,⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),(R u127 (R u79 Z2443 79) 127),(R Z5086 u86 86),Z7642⟩,⟨(R u96 (R u79 Z792 79) 96),(R u113 Z2952 113),(R Z6100 u70 70),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1520,Z3318,(R (R (R Z6745 u68 68) u74 74) u116 116),Z1520⟩,⟨Z1978,Z3832,(R (R Z6989 u70 70) u116 116),Z1978⟩⟩,⟨⟨Z591,(R u49 Z2597 49),(R (R Z5380 u86 86) u100 100),(R Z7726 u108 108)⟩,⟨(R (R Z1100 u24 24) u54 54),(R u127 Z3057 127),Z6436,(R (R Z1100 u24 24) u54 54)⟩,⟨(R (R Z1734 u2 2) u42 42),Z3460,(R (R Z6813 u68 68) u108 108),(R (R Z1734 u2 2) u42 42)⟩,⟨(R u48 Z2045 48),(R Z4127 u86 86),(R (R Z7100 u74 74) u104 104),(R u48 Z2045 48)⟩⟩⟩,⟨⟨⟨Z255,Z2230,Z4880,Z7332⟩,⟨(R (R Z719 u70 70) u74 74),(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126),(R Z5777 u100 100),(R (R Z719 u70 70) u74 74)⟩,⟨(R u90 (R Z1337 u74 74) 90),(R u127 Z3165 127),(R (R Z6644 u104 104) u116 116),(R u90 (R Z1337 u74 74) 90)⟩,⟨Z1828,Z3639,(R (R Z6849 u68 68) u104 104),Z1828⟩⟩,⟨⟨(R u79 Z346 79),Z2342,(R Z5019 u100 100),(R (R Z7471 u104 104) u116 116)⟩,⟨(R u79 Z755 79),(R (R Z2882 u24 24) u54 54),(R Z5996 u68 68),(R u79 Z755 79)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R u127 Z3258 127),(R (R (R Z6724 u68 68) u70 70) u104 104),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z1911,Z3760,(R (R Z6900 u70 70) u74 74),Z1911⟩⟩,⟨⟨(R u79 Z545 79),(R u48 (R Z2478 u47 47) 48),(R Z5149 u100 100),(R (R Z7649 u98 98) u116 116)⟩,⟨Z937,Z2966,(R Z6136 u74 74),Z937⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3378,(R Z6780 u68 68),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2027 u104 104),Z3860,(R (R Z7006 u70 70) u116 116),(R Z2027 u104 104)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R u113 Z2634 113),(R Z5433 u100 100),(R (R Z7736 u98 98) u108 108)⟩,⟨(R u88 Z1161 88),Z3085,(R Z6516 u108 108),(R u88 Z1161 88)⟩,⟨Z1770,Z3467,(R (R Z6819 u68 68) u98 98),Z1770⟩,⟨(R u48 Z2050 48),(R Z4752 u86 86),(R Z7117 u74 74),(R u48 Z2050 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R u106 Z2168 106),(R Z4839 u100 100),(R (R Z7125 u74 74) u116 116)⟩,⟨(R u15 Z634 15),(R u20 Z2665 20),(R Z5669 u100 100),(R (R Z7753 u98 98) u104 104)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z3118 u108 108) u116 116),(R (R Z6560 u98 98) u116 116),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1808,Z3542,(R Z6831 u68 68),Z1808⟩⟩,⟨⟨(R Z269 u2 2),(R u48 Z2248 48),(R Z4949 u86 86),(R Z7354 u98 98)⟩,⟨(R u15 Z736 15),(R u63 Z2808 63),(R (R Z5788 u100 100) u126 126),(R u15 Z736 15)⟩,⟨(R Z1390 u95 95),(R Z3201 u54 54),(R (R Z6680 u108 108) u116 116),(R Z1390 u95 95)⟩,⟨Z1833,Z3663,(R (R Z6868 u68 68) u104 104),Z1833⟩⟩,⟨⟨(R Z379 u24 24),Z2358,(R Z5076 u86 86),(R (R Z7594 u98 98) u116 116)⟩,⟨(R u15 Z763 15),(R u118 (R u88 Z2900 88) 118),(R (R Z6032 u70 70) u74 74),(R u15 Z763 15)⟩,⟨(R Z1494 u95 95),(R u63 Z3269 63),(R (R Z6732 u68 68) u74 74),(R Z1494 u95 95)⟩,⟨Z1925,Z3773,(R (R Z6929 u70 70) u116 116),Z1925⟩⟩,⟨⟨Z576,(R u113 Z2530 113),Z5169,(R Z7688 u98 98)⟩,⟨(R u20 Z979 20),(R u106 (R u90 Z3007 90) 106),(R Z6256 u98 98),(R u20 Z979 20)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z3399,(R (R Z6786 u68 68) u104 104),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2036,Z3875,(R Z7057 u74 74),Z2036⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R Z4863 u100 100),(R (R Z7136 u74 74) u98 98)⟩,⟨Z676,(R u49 Z2719 49),(R (R Z5760 u100 100) u126 126),(R (R Z7788 u108 108) u116 116)⟩,⟨(R (R Z1287 u73 73) u81 81),(R (R Z3122 u108 108) u116 116),(R Z6592 u116 116),(R (R Z1287 u73 73) u81 81)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3589,(R (R Z6836 u68 68) u116 116),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R u15 Z308 15),(R u48 Z2260 48),(R Z4992 u100 100),Z7422⟩,⟨(R u79 Z744 79),(R u127 Z2834 127),Z5930,(R u79 Z744 79)⟩,⟨(R u20 Z1403 20),(R u63 (R Z3247 u47 47) 63),(R (R Z6715 u68 68) u70 70),(R u20 Z1403 20)⟩,⟨Z1837,Z3719,(R (R Z6885 u70 70) u74 74),Z1837⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R u106 Z2379 106),(R Z5082 u86 86),(R Z7631 u116 116)⟩,⟨(R u96 (R u79 Z787 79) 96),(R u113 Z2940 113),(R (R Z6084 u70 70) u108 108),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1508,(R u127 (R u96 Z3297 96) 127),(R (R (R Z6741 u68 68) u74 74) u104 104),Z1508⟩,⟨Z1937,Z3829,(R (R Z6979 u70 70) u116 116),Z1937⟩⟩,⟨⟨Z585,(R u49 Z2543 49),(R (R Z5373 u86 86) u100 100),(R (R Z7715 u104 104) u116 116)⟩,⟨Z1025,(R u63 Z3037 63),Z6292,Z1025⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3420,(R Z6807 u68 68),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2041 48),Z3881,(R (R Z7075 u74 74) u104 104),(R u48 Z2041 48)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z2212 u47 47),Z4868,(R (R (R Z7164 u74 74) u108 108) u116 116)⟩,⟨Z691,(R u118 (R u113 Z2733 113) 118),(R Z5766 u100 100),(R (R Z7847 u108 108) u116 116)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u63 Z3128 63),(R Z6620 u116 116),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z1824,Z3632,(R (R (R Z6843 u68 68) u98 98) u108 108),Z1824⟩⟩,⟨⟨(R u15 Z320 15),(R Z2319 u47 47),(R Z5015 u100 100),(R (R Z7446 u98 98) u104 104)⟩,⟨(R u79 Z750 79),(R u127 Z2849 127),(R Z5968 u68 68),(R u79 Z750 79)⟩,⟨(R u96 Z1427 96),(R u127 Z3251 127),(R (R Z6720 u68 68) u70 70),(R u96 Z1427 96)⟩,⟨Z1894,Z3756,(R (R Z6890 u70 70) u74 74),Z1894⟩⟩,⟨⟨(R u15 Z518 15),(R u127 (R u79 Z2446 79) 127),(R (R Z5087 u86 86) u126 126),(R Z7644 u98 98)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2955 113),(R Z6108 u74 74),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z3320,(R (R Z6747 u68 68) u74 74),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R Z2001 u47 47),Z3842,(R Z6991 u70 70),(R Z2001 u47 47)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R u49 Z2598 49),(R (R (R Z5381 u86 86) u100 100) u126 126),(R Z7727 u116 116)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R u127 Z3061 127),(R Z6440 u116 116),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨(R (R Z1736 u2 2) u42 42),Z3462,(R (R Z6815 u68 68) u116 116),(R (R Z1736 u2 2) u42 42)⟩,⟨(R u48 Z2047 48),(R Z4735 u86 86),(R Z7107 u74 74),(R u48 Z2047 48)⟩⟩⟩,⟨⟨⟨Z261,(R Z2236 u108 108),(R Z4905 u86 86),(R Z7338 u108 108)⟩,⟨(R (R Z722 u70 70) u74 74),(R u118 (R (R Z2802 u86 86) u114 114) 118),(R Z5781 u100 100),(R (R Z722 u70 70) u74 74)⟩,⟨Z1341,(R u127 Z3166 127),(R Z6656 u108 108),Z1341⟩,⟨Z1829,Z3641,(R (R Z6851 u68 68) u108 108),Z1829⟩⟩,⟨⟨Z360,Z2347,(R (R Z5020 u100 100) u126 126),(R (R Z7480 u108 108) u116 116)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z2883 u24 24) u54 54),(R Z6008 u68 68),(R (R u79 Z757 79) u95 95)⟩,⟨(R u90 Z1436 90),(R u127 (R Z3263 u95 95) 127),(R (R (R Z6726 u68 68) u70 70) u108 108),(R u90 Z1436 90)⟩,⟨(R Z1918 u97 97),Z3761,(R Z6920 u70 70),(R Z1918 u97 97)⟩⟩,⟨⟨(R u79 Z557 79),(R u48 (R Z2479 u47 47) 48),(R Z5152 u100 100),(R Z7660 u104 104)⟩,⟨(R (R (R Z964 u67 67) u81 81) u84 84),Z2976,(R Z6140 u74 74),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3380,(R Z6781 u68 68),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2028 u104 104),Z3861,(R (R Z7013 u70 70) u116 116),(R Z2028 u104 104)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R u113 Z2635 113),(R Z5464 u100 100),(R (R Z7738 u98 98) u116 116)⟩,⟨(R Z1181 u95 95),Z3086,(R Z6536 u98 98),(R Z1181 u95 95)⟩,⟨Z1774,Z3510,(R (R Z6824 u68 68) u108 108),Z1774⟩,⟨Z2083,(R Z4758 u100 100),(R (R Z7118 u74 74) u98 98),Z2083⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10508 ok10508)
